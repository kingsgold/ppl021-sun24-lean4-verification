import Sun24

namespace Sun24.R02

theorem six (n : Nat) : n%16 = 0 ↔ n%96 = 0 ∨ n%96 = 16 ∨ n%96 = 32 ∨
    n%96 = 48 ∨ n%96 = 64 ∨ n%96 = 80 := by omega

theorem tower (k m : Nat) : Has (16^k*m) ↔ Has m := by
  induction k with
  | zero => simp
  | succ k ih => rwa [Nat.pow_succ', Nat.mul_assoc, scale_iff]

theorem strip (n : Nat) (hn : 0 < n) :
    ∃ k m : Nat, m%16 ≠ 0 ∧ n = 16^k*m ∧ (Has n ↔ Has m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%16 = 0
    · obtain ⟨k,m,hm,eq,_⟩ := ih (n/16) (by omega) (by omega)
      have e : n = 16^(k+1)*m := by rw [Nat.pow_succ', Nat.mul_assoc, ← eq]; omega
      exact ⟨k+1,m,hm,e,e ▸ tower (k+1) m⟩
    · exact ⟨0,n,h,by simp,Iff.rfl⟩

theorem reduce_all : (∀ n, Has n) ↔ (∀ m, m%16 ≠ 0 → Has m) := by
  constructor
  · exact fun h m _ => h m
  · intro h n
    by_cases hn : n = 0
    · subst n; exact ⟨0,0,0,0,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩
    obtain ⟨_,m,hm,_,e⟩ := strip n (by omega)
    exact e.mpr (h m hm)

def Quartic (n : Nat) : Prop := ∃ u v z w : Nat, F u v + z*z + w*w = n

theorem paramEq (u v : Nat) : gap u v * gap u v + 24*(u*v) = (v+6*u)*(v+6*u) := by
  unfold gap
  rcases Nat.le_total v (6*u) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
    generalize he : 6*u-v = t
    have ht : 6*u = t+v := by omega
    grind
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
    generalize he : v-6*u = t
    have ht : v = t+6*u := by omega
    rw [ht]; grind

theorem quartic_rep {n : Nat} (h : Quartic n) : Has n := by
  obtain ⟨u,v,z,w,h⟩ := h
  exact ⟨gap u v*gap u v,u*v,z,w,h,⟨_,rfl⟩,⟨_,paramEq u v⟩⟩

private theorem signs {p q y : Nat} (h : p*p + 24*y = q*q) :
    p ≤ q ∧ ((q-p)%6 = 0 ∨ (q+p)%6 = 0) := by
  have le : p ≤ q := by
    by_cases hh : q+1 ≤ p
    · have h1 := Nat.mul_le_mul hh hh
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h1
      omega
    · omega
  have t : ∀ i j : Fin 6, i.val*i.val%6 = j.val*j.val%6 →
      i.val = j.val ∨ i.val+j.val = 6 := by decide
  have e := t ⟨p%6,by omega⟩ ⟨q%6,by omega⟩
  simp only [← Nat.mul_mod] at e
  omega

/-- The two signs on a square root give a factor divisible by 6. -/
theorem inverse_pair (p q y : Nat) (h : p*p + 24*y = q*q) :
    ∃ u v : Nat, gap u v = 2*p ∧ u*v = 4*y := by
  obtain ⟨le,hs⟩ := signs h
  have diff : (q-p)*(q+p) = 6*(4*y) := by
    generalize hd : q-p = d
    have he : q = d+p := by omega
    rw [he] at h ⊢
    grind
  rcases hs with ht|ht
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero ht
    rw [hu, Nat.mul_assoc] at diff
    exact ⟨u,q+p, by unfold gap; omega, by omega⟩
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero ht
    rw [Nat.mul_comm, hu, Nat.mul_assoc] at diff
    exact ⟨u,q-p, by unfold gap; omega, by omega⟩

/-- One factor of 16 suffices to make the nonnegative quartic chart complete. -/
theorem saturation (n : Nat) : Quartic (16*n) ↔ Has n := by
  constructor
  · exact fun h => (scale_iff n).mp (quartic_rep h)
  · rintro ⟨x,y,z,w,hs,⟨p,hp⟩,⟨q,hq⟩⟩
    subst x
    obtain ⟨u,v,hg,hy⟩ := inverse_pair p q y hq
    refine ⟨u,v,4*z,4*w,?_⟩
    unfold F
    rw [hg,hy,← hs]; grind

theorem complete_on_multiples (n : Nat) (h : n%16 = 0) : Quartic n ↔ Has n := by
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [saturation,scale_iff]

theorem square16 (x : Nat) :
    (x%4 = 0 ∧ x*x%16 = 0) ∨ x*x%16 = 1 ∨ x*x%16 = 4 ∨ x*x%16 = 9 := by
  have t : ∀ a : Fin 16, (a.val%4 = 0 ∧ a.val*a.val%16 = 0) ∨
      a.val*a.val%16 = 1 ∨ a.val*a.val%16 = 4 ∨ a.val*a.val%16 = 9 := by decide
  have hh := t ⟨x%16, by omega⟩
  simp only [← Nat.mul_mod] at hh
  omega

private theorem smallF {u v : Nat} (h : F u v ≤ 12) : u = 0 ∧ v ≤ 1 := by
  unfold F at h
  have d : gap u v ≤ 1 := by
    by_cases he : 2 ≤ gap u v
    · have t := Nat.mul_le_mul he he
      have := Nat.mul_le_mul t t
      omega
    · omega
  unfold gap at d
  by_cases hu : u = 0
  · omega
  · have := Nat.mul_le_mul (show 1 ≤ u by omega) (show 5 ≤ v by omega)
    have := Nat.mul_le_mul this this
    omega

/-- Failure even with axes allowed. This is not a failure of the original problem. -/
theorem sharp12 : Has 12 ∧ ¬ Quartic 12 ∧ Quartic 192 := by
  have yes : Has 12 := ⟨1,1,1,3,rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩
  refine ⟨yes,?_,(saturation 12).mpr yes⟩
  rintro ⟨u,v,z,w,h⟩
  obtain ⟨rfl,hv⟩ := smallF (u:=u) (v:=v) (by omega)
  have hz := square16 z
  have hw := square16 w
  rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
  · rw [show F 0 0 = 0 from rfl] at h; omega
  · rw [show F 0 1 = 1 from rfl] at h; omega

end Sun24.R02
