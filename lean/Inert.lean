import Primitive

namespace Sun24.R03

def Inert (p : Nat) := p%4 = 3 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem factor3 {a b : Nat} (h : a*b%4 = 3) : a%4 = 3 ∨ b%4 = 3 := by
  rw [Nat.mul_mod] at h
  have t : ∀ i j : Fin 4, i.val*j.val%4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
  exact t ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ h

theorem inert_factor (n : Nat) (h : n%4 = 3) : ∃ p, Inert p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n,⟨h,e⟩,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro hn
    apply e
    intro d hd
    by_cases le : d = 1 ∨ d = n
    · exact le
    have dl := Nat.le_of_dvd (by omega : 0 < n) hd
    obtain ⟨q,eq⟩ := hd
    have d2 : 2 ≤ d := by
      by_cases z : d = 0
      · rw [z,Nat.zero_mul] at eq; omega
      · omega
    have ql := Nat.mul_le_mul_right q d2
    have f : d*q%4 = 3 := eq ▸ h
    rcases factor3 f with a|a
    · obtain ⟨p,hp,hpd⟩ := ih d (by omega) a
      exact (hn ⟨p,hp,Nat.dvd_trans hpd ⟨_,eq⟩⟩).elim
    · obtain ⟨p,hp,hpq⟩ := ih q (by omega) a
      exact (hn ⟨p,hp,Nat.dvd_trans hpq ⟨d,by rw [eq,Nat.mul_comm]⟩⟩).elim

private theorem descend3 {p q x : Nat} (h : p%4 = 3) (eq : x*x+1 = p*q) :
    q%4 = 3 ∨ q%8 = 6 := by
  have k : ∀ i j : Fin 8, i.val%4 = 3 →
      (i.val*j.val%8 = 1 ∨ i.val*j.val%8 = 2 ∨ i.val*j.val%8 = 5) →
      j.val%4 = 3 ∨ j.val = 6 := by decide
  have e := R02.square16 x
  have t := k ⟨p%8,by omega⟩ ⟨q%8,by omega⟩ (show p%8%4 = 3 by omega)
  simp only [← Nat.mul_mod] at t
  omega

/-- Descent for a divisor of a sum of a square and 1. No primality needed. -/
theorem no_minus_one (p : Nat) (hp : p%4 = 3) (x : Nat) : ¬ p ∣ x*x+1 := by
  induction p using Nat.strongRecOn generalizing x with
  | ind p ih =>
    intro hd
    have pos : 0 < p := by omega
    have div : p ∣ (x%p)*(x%p)+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,← Nat.mul_mod,← Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]
    obtain ⟨q,hq⟩ := div
    have hl := Nat.mod_lt x pos
    have hb := Nat.mul_le_mul (show x%p+1 ≤ p by omega) (show x%p+1 ≤ p by omega)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hb
    have small : q < p := by
      by_cases z : x%p = 0
      · rw [z,Nat.zero_mul] at hq
        have t := Nat.mul_le_mul (show 3 ≤ p by omega) (show 1 ≤ q by
          by_cases e : q = 0
          · rw [e,Nat.mul_zero] at hq; omega
          · omega)
        omega
      · exact Nat.lt_of_mul_lt_mul_left (a:=p) (by omega)
    rcases descend3 hp hq with t|t
    · exact ih q small t (x%p) ⟨p,by rw [hq,Nat.mul_comm]⟩
    · apply ih (q/2) (by omega) (by omega) (x%p)
      refine ⟨2*p,?_⟩
      rw [hq,show q/2*(2*p) = p*(q/2*2) by ac_rfl,show q/2*2 = q by omega]

/-- Signed Bezout coefficients suffice, since the next step squares them. -/
private theorem bez (a b : Nat) (h : Nat.gcd a b = 1) :
    ∃ i j, a*i+1 = b*j ∨ b*j+1 = a*i := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases z : a = 0
    · subst a
      simp only [Nat.gcd_zero_left] at h
      exact ⟨0,1,Or.inl (by omega)⟩
    rw [Nat.gcd_rec] at h
    obtain ⟨i,j,he⟩ := ih (b%a) (Nat.mod_lt _ (by omega)) a h
    have eq : b*i = b%a*i+a*(b/a*i) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    refine ⟨j+b/a*i,i,?_⟩
    rw [Nat.mul_add]; omega

private theorem one_factor {p x y : Nat} (hp : Inert p) (hd : p ∣ x*x+y*y) : p ∣ x := by
  by_cases e : p ∣ x
  · exact e
  have co : Nat.gcd x p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right x p) with h|h
    · exact h
    · exact (e (h ▸ Nat.gcd_dvd_left x p)).elim
  obtain ⟨a,b,hab⟩ := bez _ _ co
  apply False.elim
  apply no_minus_one p hp.1 (y*a)
  have hh : p ∣ x*a*(x*a)+y*a*(y*a) := by
    rw [show x*a*(x*a)+y*a*(y*a) = (x*x+y*y)*(a*a) by grind]
    exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  have u : p ∣ 2*(p*b) := Nat.dvd_trans (Nat.dvd_mul_right p b) (Nat.dvd_mul_left _ _)
  have v : p ∣ p*b*(p*b) := Nat.dvd_trans (Nat.dvd_mul_right p b) (Nat.dvd_mul_right _ _)
  rcases hab with h|h
  · have eq : x*a*(x*a)+y*a*(y*a)+2*(p*b) = y*a*(y*a)+1+p*b*(p*b) := by
      rw [← h]; grind
    have t := Nat.dvd_add hh u
    rw [eq] at t
    exact (Nat.dvd_add_iff_left v).mpr t
  · have eq : x*a*(x*a)+y*a*(y*a) = y*a*(y*a)+1+(2*(p*b)+p*b*(p*b)) := by
      rw [← h]; grind
    rw [eq] at hh
    exact (Nat.dvd_add_iff_left (Nat.dvd_add u v)).mpr hh

theorem inert_square {p x y : Nat} (hp : Inert p) (hd : p ∣ x*x+y*y) :
    p*p ∣ x*x+y*y := by
  have a := one_factor hp hd
  have b := one_factor (x:=y) (y:=x) hp (by rwa [Nat.add_comm])
  exact Nat.dvd_add (Nat.mul_dvd_mul a a) (Nat.mul_dvd_mul b b)

end Sun24.R03
