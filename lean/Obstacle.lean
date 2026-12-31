import Bridge
import Inert

namespace Sun24.R03

private theorem addmod {a b c d m : Nat} (h : a%m = b%m) (e : c%m = d%m) :
    (a+c)%m = (b+d)%m := by rw [Nat.add_mod, Nat.add_mod b d, h,e]

private theorem mulmod {a b c d m : Nat} (h : a%m = b%m) (e : c%m = d%m) :
    (a*c)%m = (b*d)%m := by rw [Nat.mul_mod, Nat.mul_mod b d, h,e]

private theorem down {m d a b : Nat} (h : a%m = b%m) (hd : d ∣ m) :
    a%d = b%d := by rw [← Nat.mod_mod_of_dvd a hd, h,Nat.mod_mod_of_dvd _ hd]

private theorem cancel {a b c d m : Nat} (hm : 0 < m) (h : (a+c)%m = (b+d)%m)
    (e : c%m = d%m) : a%m = b%m := by
  have eq : (a+c)%m = (b+c)%m := h.trans (addmod rfl e.symm)
  have f := addmod eq (show ((m-1)*c)%m = ((m-1)*c)%m from rfl)
  have ec : c+(m-1)*c = m*c := by
    rw [Nat.add_comm,← Nat.succ_mul,show (m-1).succ = m by omega]
  rwa [Nat.add_assoc, Nat.add_assoc b, ec, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left] at f

private theorem formmod {m a b u v : Nat} (hm : 0 < m)
    (ha : a%m = u%m) (hb : b%m = v%m) : F a b%m = F u v%m := by
  have plus := addmod hb (mulmod (a:=6) rfl ha)
  have sq := mulmod plus plus
  rw [← R02.paramEq,← R02.paramEq] at sq
  have prod := mulmod ha hb
  have gap2 := cancel hm sq (mulmod (a:=24) rfl prod)
  exact addmod (mulmod gap2 gap2) (mulmod prod prod)

def value (a b z w : Nat) := F a b + z*z + w*w

private theorem valmod {m a b z w u v x y : Nat} (hm : 0 < m)
    (ha : a%m = u%m) (hb : b%m = v%m) (hz : z%m = x%m) (hw : w%m = y%m) :
    value a b z w%m = value u v x y%m :=
  addmod (addmod (formmod hm ha hb) (mulmod hz hz)) (mulmod hw hw)

private theorem homogeneous (r u v : Nat) :
    F (r*u) (r*v) = r*r*r*r*F u v := by
  have hg : gap (r*u) (r*v) = r*gap u v := by
    unfold gap
    rw [Nat.mul_add r,Nat.mul_sub,Nat.mul_sub,show 6*(r*u) = r*(6*u) by ac_rfl]
  unfold F
  rw [hg]; grind

/-- For any positive chart weight f and old modulus m, split off a fresh
    inert prime. The two interpolation coefficients are (D-1)^2 and
    (D-1)^3+1 where D=4*f*m. -/
private theorem patch (m f : Nat) (hm : 0 < m) (hf : 0 < f) :
    ∃ p : Nat, Inert p ∧ ¬ p ∣ 4*f ∧ ∀ x y : Nat,
      ∃ t : Nat, x ≤ t ∧ t%m = x%m ∧ t%(p*p) = y%(p*p) := by
  let D := 4*f*m
  have four : 4 ≤ D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hf) hm
    unfold D; omega
  have hD : (D-1)%4 = 3 := by
    unfold D
    rw [Nat.mul_assoc]
    have : 4 ≤ 4*(f*m) := by rw [← Nat.mul_assoc]; exact four
    omega
  obtain ⟨p,hp,hdiv⟩ := inert_factor _ hD
  have no : ¬ p ∣ 4*f := by
    intro h
    have dp : p ∣ D := Nat.dvd_trans h (Nat.dvd_mul_right _ _)
    have one := Nat.dvd_sub dp hdiv
    rw [show D-(D-1) = 1 by omega] at one
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    have := hp.1
    omega
  refine ⟨p,hp,no,?_⟩
  intro x y
  let r := D-1
  have hr : 1 ≤ r := by unfold r; omega
  have mD : m ∣ r+1 := by rw [show r+1 = D by unfold r; omega]; exact Nat.dvd_mul_left _ _
  have t1 : r*r%m = 1%m := by
    have eq : r*r = 1+(r+1)*(r-1) := by
      have e : r = r-1+1 := by omega
      generalize r-1 = s at e ⊢
      rw [e]; grind
    rw [eq]
    obtain ⟨s,hs⟩ := mD
    rw [hs,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have t2 : (r*r*r+1)%m = 0%m := by
    have h := addmod (mulmod t1 (show r%m=r%m from rfl)) (show 1%m=1%m from rfl)
    rw [Nat.one_mul,Nat.mod_eq_zero_of_dvd mD] at h
    exact h
  have u1 : r*r%(p*p) = 0%(p*p) := Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul hdiv hdiv)
  have u2 : (r*r*r+1)%(p*p) = 1%(p*p) := by
    have h := addmod (mulmod u1 (show r%(p*p) = r%(p*p) from rfl)) (show 1%(p*p) = 1%(p*p) from rfl)
    simpa only [Nat.zero_mul,Nat.zero_add] using h
  refine ⟨r*r*x+(r*r*r+1)*y,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right x (Nat.mul_le_mul hr hr)
    omega
  · simpa only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] using
      addmod (mulmod t1 (show x%m=x%m from rfl)) (mulmod t2 (show y%m=y%m from rfl))
  · simpa only [Nat.one_mul,Nat.zero_mul,Nat.zero_add] using
      addmod (mulmod u1 (show x%(p*p)=x%(p*p) from rfl)) (mulmod u2 (show y%(p*p)=y%(p*p) from rfl))

private theorem displaced (p u v : Nat) :
    value ((p+1)*u) ((p+1)*v) 0 0 % (p*p) = (F u v+p*(4*F u v)) % (p*p) := by
  unfold value
  rw [homogeneous,Nat.zero_mul,Nat.add_zero,Nat.add_zero,
      show (p+1)*(p+1)*(p+1)*(p+1)*F u v =
        F u v+p*(4*F u v)+p*p*((p*p+4*p+6)*F u v) by grind,
      Nat.add_mul_mod_self_left]

private theorem blocked {p f n : Nat} (hp : Inert p) (hf : ¬ p ∣ 4*f)
    (h : n%(p*p) = (f+p*(4*f))%(p*p)) (a b : Nat) : f+a*a+b*b ≠ n := by
  intro he
  have pos : 0 < p := by have := hp.1; omega
  have h2 : (a*a+b*b)%(p*p) = (p*(4*f))%(p*p) := by
    apply cancel (c:=f) (d:=f) (Nat.mul_pos pos pos) _ rfl
    rw [Nat.add_comm,Nat.add_comm _ f,← Nat.add_assoc,he,h]
  have h1 := down h2 (Nat.dvd_mul_right p p)
  rw [Nat.mul_mod_right] at h1
  have zz := inert_square hp (Nat.dvd_of_mod_eq_zero h1)
  rw [Nat.mod_eq_zero_of_dvd zz] at h2
  exact hf (Nat.dvd_of_mul_dvd_mul_left pos (Nat.dvd_of_mod_eq_zero h2.symm))

def Miss (xs : List (Nat × Nat)) (n : Nat) : Prop :=
  ∀ t ∈ xs, ∀ z w : Nat, F t.1 t.2 + z*z+w*w ≠ n

/-- Preserve both coordinates of the tail modulo 3 when changing charts. -/
private theorem keep {u v z w a b c d : Nat} (hu : 0 < u) (hv : 0 < v)
    (hg : Guard true z w) (ha : u ≤ a) (hb : v ≤ b)
    (hc : c%3 = z%3) (hd : d%3 = w%3) : G (value a b c d) := by
  refine ⟨a,b,c,d,by omega,by omega,rfl,?_⟩
  intro _
  rw [addmod (mulmod hc hc) (mulmod hd hd)]
  exact hg rfl

/-- Simultaneously block all entries. The modulus controlling the obstruction
    can grow; the target G representation is kept in the old input class. -/
theorem shield (xs : List (Nat × Nat)) (pos : ∀ t ∈ xs, 0 < F t.1 t.2)
    (m r : Nat) (hm : 0 < m) (hr : G r) :
    ∃ n d : Nat, G n ∧ n%m = r%m ∧ 0 < d ∧ ∀ l, l%d = n%d → Miss xs l := by
  induction xs with
  | nil => exact ⟨r,1,hr,rfl,by decide,by simp [Miss]⟩
  | cons t xs ih =>
    obtain ⟨n,d,hn,eh,hd,ok⟩ := ih (fun a h => pos a (List.mem_cons_of_mem _ h))
    let M := 3*(m*d)
    have hpM : 0 < M := Nat.mul_pos (by decide) (Nat.mul_pos hm hd)
    have d3 : 3 ∣ M := Nat.dvd_mul_right _ _
    have dm : m ∣ M := Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    have dd : d ∣ M := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    obtain ⟨p,hp,hf,h⟩ := patch M (F t.1 t.2) hpM (pos t (by simp))
    have pp : 0 < p := by have := hp.1; omega
    obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := hn
    obtain ⟨a,ha,ao,an⟩ := h u ((p+1)*t.1)
    obtain ⟨b,hb,bo,bn⟩ := h v ((p+1)*t.2)
    obtain ⟨c,_,co,cn⟩ := h z 0
    obtain ⟨e,_,eo,en⟩ := h w 0
    have old : value a b c e%M = n%M := by
      rw [valmod hpM ao bo co eo]; exact congrArg (·%M) he
    have new := valmod (Nat.mul_pos pp pp) an bn cn en
    rw [displaced] at new
    refine ⟨value a b c e,d*(p*p),keep hu hv hg ha hb (down co d3) (down eo d3),
      (down old dm).trans eh,Nat.mul_pos hd (Nat.mul_pos pp pp),?_⟩
    intro l hl s hs
    rcases List.mem_cons.mp hs with eq|mem
    · subst s
      exact blocked hp hf ((down hl (Nat.dvd_mul_left _ _)).trans new)
    · exact ok l ((down hl (Nat.dvd_mul_right _ _)).trans (down old dd)) s mem

/-- A whole unbounded family of genuine G inputs in the requested class.
    The fixed table fails even P. No upper bound on the allowed new pair. -/
theorem escape (xs : List (Nat × Nat)) (pos : ∀ t ∈ xs, 0 < F t.1 t.2)
    (m r bound : Nat) (hm : 0 < m) (hr : G r) :
    ∃ n, bound < n ∧ n%m = r%m ∧ G n ∧ Miss xs n := by
  obtain ⟨n,d,hn,eh,hd,ok⟩ := shield xs pos m r hm hr
  obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := hn
  let M := 3*(m*d)
  have hpM : 0 < M := Nat.mul_pos (by decide) (Nat.mul_pos hm hd)
  have dm : m ∣ M := Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  have dd : d ∣ M := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  let a := w+M*(bound+1)
  have eq : a%M = w%M := Nat.add_mul_mod_self_left _ _ _
  have same : value u v z a%M = n%M := by
    rw [valmod (u:=u) (v:=v) (x:=z) hpM rfl rfl rfl eq]; exact congrArg (·%M) he
  refine ⟨value u v z a,?_,(down same dm).trans eh,
    keep hu hv hg (Nat.le_refl u) (Nat.le_refl v) rfl (down eq (Nat.dvd_mul_right _ _)),
    ok _ (down same dd)⟩
  have ha : bound < a := by
    have := Nat.mul_le_mul_right (bound+1) hpM
    unfold a; omega
  have hsq := Nat.mul_le_mul_left a (show 1 ≤ a by omega)
  unfold value; omega

end Sun24.R03
