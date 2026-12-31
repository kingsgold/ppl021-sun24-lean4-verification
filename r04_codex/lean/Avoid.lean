import Bridge
import Inert

namespace Sun24.R04
open R03

-- Modular arithmetic, patch interpolation and blocked/keep are adapted
-- from r03_pi/lean/Obstacle.lean. Retain the divisor in patch.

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

private theorem patch (m f : Nat) (hm : 0 < m) (hf : 0 < f) :
    ∃ p : Nat, Inert p ∧ ¬ p ∣ 4*f ∧ p ∣ 4*f*m-1 ∧ ∀ x y : Nat,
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
  refine ⟨p,hp,no,hdiv,?_⟩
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

/-- Preserve both coordinates of the tail modulo 3 when changing charts. -/
private theorem keep {u v z w a b c d : Nat} (hu : 0 < u) (hv : 0 < v)
    (hg : Guard true z w) (ha : u ≤ a) (hb : v ≤ b)
    (hc : c%3 = z%3) (hd : d%3 = w%3) : G (value a b c d) := by
  refine ⟨a,b,c,d,by omega,by omega,rfl,?_⟩
  intro _
  rw [addmod (mulmod hc hc) (mulmod hd hd)]
  exact hg rfl


/-- For arbitrary f > 0, make f a square modulo p².  Write s=f*M².
    The identity in s is integral, so we never have to invert 2. -/
private theorem root {M f p : Nat} (hm : 0 < M) (hf : 0 < f)
    (hd : p ∣ 4*f*(M*M)-1) :
    ∃ t : Nat, (t*t)%(p*p) = f%(p*p) := by
  let s := f*(M*M)
  have hs : 1 ≤ s := Nat.mul_pos hf (Nat.mul_pos hm hm)
  have key : s*((4*s-3)*(4*s-3)) = 1+(4*s-1)*(4*s-1)*(s-1) := by
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le hs
    rw [he, show 4*(1+j)-3 = 1+4*j by omega,
        show 4*(1+j)-1 = 3+4*j by omega, Nat.add_sub_cancel_left]
    grind
  refine ⟨f*M*(4*s-3),?_⟩
  have hx : f*M*(4*s-3)*(f*M*(4*s-3)) = f*(s*((4*s-3)*(4*s-3))) := by
    unfold s
    ac_rfl
  have div : p ∣ 4*s-1 := by unfold s; rwa [← Nat.mul_assoc]
  obtain ⟨b,hb⟩ := div
  rw [hx,key,Nat.mul_add,Nat.mul_one,hb,
      show f*(p*b*(p*b)*(s-1)) = p*p*(f*b*b*(s-1)) by ac_rfl,
      Nat.add_mul_mod_self_left]

private theorem move {M f p : Nat} (hm : 0 < M) (hf : 0 < f)
    (hd : p ∣ 4*f*(M*M)-1) :
    ∃ t, value 0 0 t 0 % (p*p) = (f+p*(4*f))%(p*p) := by
  obtain ⟨t,ht⟩ := root hm hf hd
  refine ⟨(1+2*p)*t,?_⟩
  unfold value
  rw [show F 0 0 = 0 by rfl,Nat.zero_add,Nat.zero_mul,Nat.add_zero,
      show (1+2*p)*t*((1+2*p)*t) = ((1+2*p)*(1+2*p))*(t*t) by ac_rfl,
      mulmod (a:=(1+2*p)*(1+2*p)) rfl ht,
      show (1+2*p)*(1+2*p)*f = f+p*(4*f)+p*p*(4*f) by grind,
      Nat.add_mul_mod_self_left]

def Gap (k n : Nat) : Prop := ∀ f, f ≤ k → ∀ a b : Nat, f+a*a+b*b ≠ n

private theorem seven : Inert 7 := by
  refine ⟨by decide,?_⟩
  intro d h
  have hd := Nat.le_of_dvd (by decide : 0 < 7) h
  have t : ∀ i : Fin 8, i.val ∣ 7 → i.val = 1 ∨ i.val = 7 := by decide
  exact t ⟨d,by omega⟩ h

private theorem zero_gap {n : Nat} (h : n%49 = 42) : Gap 0 n := by
  intro f hf a b e
  have hs : (a*a+b*b)%49 = 42 := by omega
  have d : 7 ∣ a*a+b*b := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.mod_eq_zero_of_dvd (inert_square seven d)
  omega

/-- First reserve a simple zero at 7. The local target is
    F(1,6)+10²+2² = 140. The coefficient 2304 is 48². -/
private theorem reserve {r : Nat} (hr : G r) :
    ∃ n, G n ∧ n%48 = r%48 ∧ n%49 = 42 := by
  obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := hr
  let lift := fun x y : Nat => 49*x+2304*y
  have old (x y) : lift x y % 48 = x%48 := by unfold lift; omega
  have new (x y) : lift x y % 49 = y%49 := by unfold lift; omega
  refine ⟨value (lift u 1) (lift v 6) (lift z 10) (lift w 2), ?_,?_,?_⟩
  · exact keep hu hv hg (by unfold lift; omega) (by unfold lift; omega)
      (by unfold lift; omega) (by unfold lift; omega)
  · rw [valmod (by decide) (old _ _) (old _ _) (old _ _) (old _ _)]
    exact congrArg (·%48) he
  · rw [valmod (by decide) (new _ _) (new _ _) (new _ _) (new _ _)]
    rfl

/-- Each step excludes a new integer offset without assuming it has any
    representation. The exclusions hold throughout one residue class. -/
theorem barrier {r : Nat} (hr : G r) (k : Nat) :
    ∃ n d, G n ∧ n%48 = r%48 ∧ 0 < d ∧ ∀ l, l%d = n%d → Gap k l := by
  induction k with
  | zero =>
    obtain ⟨n,g,h,a⟩ := reserve hr
    exact ⟨n,49,g,h,by decide,fun _ b => zero_gap (b.trans a)⟩
  | succ k ih =>
    obtain ⟨n,d,gn,eq,hd,ok⟩ := ih
    let M := 48*d
    have hM : 0 < M := Nat.mul_pos (by decide) hd
    have hMM := Nat.mul_pos hM hM
    have dm : 48 ∣ M := Nat.dvd_mul_right _ _
    have dd : d ∣ M := Nat.dvd_mul_left _ _
    have d3 : 3 ∣ M*M := Nat.dvd_trans (by decide : 3 ∣ 48)
      (Nat.dvd_trans dm (Nat.dvd_mul_right _ _))
    obtain ⟨p,hp,hf,hdiv,h⟩ := patch (M*M) (k+1) hMM (by omega)
    have pp : 0 < p := by have := hp.1; omega
    have pp2 := Nat.mul_pos pp pp
    obtain ⟨t,ht⟩ := move hM (by omega : 0 < k+1) hdiv
    obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := gn
    obtain ⟨a,ha,ao,an⟩ := h u 0
    obtain ⟨b,hb,bo,bn⟩ := h v 0
    obtain ⟨c,_,co,cn⟩ := h z t
    obtain ⟨e,_,eo,en⟩ := h w 0
    have old : value a b c e%M = n%M := by
      apply down (m:=M*M) _ (Nat.dvd_mul_right _ _)
      rw [valmod hMM ao bo co eo]; exact congrArg (·%(M*M)) he
    have new := (valmod pp2 an bn cn en).trans ht
    refine ⟨value a b c e,d*(p*p),keep hu hv hg ha hb (down co d3) (down eo d3),
      (down old dm).trans eq,Nat.mul_pos hd pp2,?_⟩
    intro l hl f le
    by_cases e' : f = k+1
    · subst f
      exact blocked hp hf ((down hl (Nat.dvd_mul_left _ _)).trans new)
    · exact ok l ((down hl (Nat.dvd_mul_right _ _)).trans (down old dd)) f (by omega)

/-- A fixed positive pair and an arithmetic progression of last coordinates
    give a whole quadratic sequence of genuine G witnesses in the gap class. -/
theorem progression {r : Nat} (hr : G r) (k : Nat) :
    ∃ u v z w D : Nat, 0 < u ∧ 0 < v ∧ 0 < D ∧ ∀ i : Nat,
      let t := w+D*i
      let n := value u v z t
      i ≤ n ∧ n%48 = r%48 ∧ Local (z*z+t*t) ∧ G n ∧
      ∀ l, l%D = n%D → Gap k l := by
  obtain ⟨n,d,gn,eq,hd,ok⟩ := barrier hr k
  obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := gn
  let D := 48*d
  have hD : 0 < D := Nat.mul_pos (by decide) hd
  have dm : 48 ∣ D := Nat.dvd_mul_right _ _
  have dd : d ∣ D := Nat.dvd_mul_left _ _
  refine ⟨u,v,z,w,D,hu,hv,hD,?_⟩
  intro i
  let t := w+D*i
  have ht : t%D = w%D := Nat.add_mul_mod_self_left _ _ _
  have ht3 := down ht (Nat.dvd_trans (by decide : 3 ∣ 48) dm)
  have same : value u v z t%D = n%D := by
    rw [valmod (u:=u) (v:=v) (x:=z) hD rfl rfl rfl ht]; exact congrArg (·%D) he
  have guard : (z*z+t*t)%3 ≠ 0 := by
    rw [addmod (a:=z*z) rfl (mulmod ht3 ht3)]; exact hg rfl
  refine ⟨?_,(down same dm).trans eq,(local_tail _ _).mpr guard,
    ⟨u,v,z,t,hu,hv,rfl,fun _ => guard⟩,?_⟩
  · have hi : i ≤ t := by have := Nat.mul_le_mul_right i hD; unfold t; omega
    have sq : t ≤ t*t := by
      by_cases h : t = 0
      · simp [h]
      · have := Nat.mul_le_mul_left t (show 1 ≤ t by omega); omega
    change i ≤ F u v + z*z + t*t
    omega
  · intro l hl
    exact ok l (down (hl.trans same) dd)

end Sun24.R04
