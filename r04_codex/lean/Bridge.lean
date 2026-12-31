import Primitive

namespace Sun24.R03
open R02

/-- Only the 3-test remains when the tail is an actual sum of two squares. -/
theorem local_tail (z w : Nat) : Local (z*z+w*w) ↔ (z*z+w*w)%3 ≠ 0 := by
  refine ⟨fun h => h.1, ?_⟩
  suffices aux : ∀ n a b : Nat, a*a+b*b = n → n%3 ≠ 0 → Local n from
    aux _ z w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b h hn
    have ha := square16 a
    have hb := square16 b
    by_cases h1 : n%4 = 1
    · exact ⟨hn,0,n/4,by rw [Nat.pow_zero]; omega⟩
    by_cases h2 : n%8 = 2
    · exact ⟨hn,1,n/8,by rw [Nat.pow_one]; omega⟩
    have ev (i : Nat) : i*i%4 = 0 → i = 2*(i/2) := by
      have e : ∀ j : Fin 4, j.val*j.val%4 = 0 → j.val%2 = 0 := by decide
      have t := e ⟨i%4,by omega⟩
      simp only [← Nat.mul_mod] at t
      omega
    have ea := ev a (by omega)
    have eb := ev b (by omega)
    rw [ea,eb] at h
    have he : n = 4*(a/2*(a/2)+b/2*(b/2)) := by
      rw [← h]; grind
    obtain ⟨_,e,t,ht⟩ := ih _ (show a/2*(a/2)+b/2*(b/2) < n by omega)
      (a/2) (b/2) rfl (by omega)
    refine ⟨hn,2+e,t,?_⟩
    rw [Nat.pow_add, show 2^2 = (4:Nat) from rfl,Nat.mul_assoc,← ht,← he]

def Guard (b : Bool) (z w : Nat) := b = true → (z*z+w*w)%3 ≠ 0

def Chart (b : Bool) (n : Nat) := ∃ u v z w : Nat, 0 < u ∧ 0 < v ∧
  F u v + z*z+w*w = n ∧ Guard b z w

def Linked (b : Bool) (n : Nat) := ∃ x y z w : Nat,
  Rep n x y z w ∧ 0 < y ∧ Guard b z w

abbrev P := Chart false
abbrev G := Chart true
abbrev B := Linked false
abbrev C := Linked true

theorem actual_G (n : Nat) : G n ↔ ∃ u v z w : Nat, 0 < u ∧ 0 < v ∧
    F u v + z*z+w*w = n ∧ Local (z*z+w*w) := by
  simp only [G, Chart, Guard, local_tail, forall_const]

theorem chart_link {b n} (h : Chart b n) : Linked b n := by
  obtain ⟨u,v,z,w,hu,hv,he,hg⟩ := h
  exact ⟨_,_,z,w,⟨he,⟨gap u v,rfl⟩,⟨_,paramEq u v⟩⟩,Nat.mul_pos hu hv,hg⟩

theorem forget {b n} (h : Linked b n) : Has n := by
  obtain ⟨x,y,z,w,hr,_⟩ := h
  exact ⟨x,y,z,w,hr⟩

theorem weak_chart {n} (h : G n) : P n := by
  obtain ⟨u,v,z,w,hu,hv,he,_⟩ := h
  exact ⟨u,v,z,w,hu,hv,he,by simp [Guard]⟩

theorem weak_link {n} (h : C n) : B n := by
  obtain ⟨x,y,z,w,he,hy,_⟩ := h
  exact ⟨x,y,z,w,he,hy,by simp [Guard]⟩

private theorem guard4 (b z w) : Guard b (4*z) (4*w) ↔ Guard b z w := by
  unfold Guard
  rw [show 4*z*(4*z)+4*w*(4*w) = 16*(z*z+w*w) by grind]
  constructor <;> intro h he <;> have := h he <;> omega

theorem linked16 (b n) : Linked b (16*n) ↔ Linked b n := by
  constructor
  · rintro ⟨x,y,z,w,h,hy,hg⟩
    obtain ⟨a,i,c,d,_,_,hz,hw,hr⟩ := descend h
    rw [hz,hw,guard4] at hg
    exact ⟨a,i,c,d,hr,by omega,hg⟩
  · rintro ⟨x,y,z,w,h,hy,hg⟩
    exact ⟨_,4*y,_,_,lift16 h,by omega,(guard4 _ _ _).mpr hg⟩

/-- Positivity is imposed before inversion. The same tail survives both directions. -/
theorem chart16 (b n) : Chart b (16*n) ↔ Linked b n := by
  constructor
  · exact fun h => (linked16 b n).mp (chart_link h)
  · rintro ⟨x,y,z,w,⟨hs,⟨p,hp⟩,⟨q,hq⟩⟩,hy,hg⟩
    subst x
    obtain ⟨u,v,hgap,huv⟩ := inverse_pair p q y hq
    have hu : 0 < u := by
      by_cases e : u = 0
      · rw [e,Nat.zero_mul] at huv; omega
      · omega
    have hv : 0 < v := by
      by_cases e : v = 0
      · rw [e,Nat.mul_zero] at huv; omega
      · omega
    refine ⟨u,v,4*z,4*w,hu,hv,?_,(guard4 _ _ _).mpr hg⟩
    unfold F
    rw [hgap,huv,← hs]; grind

theorem linkedTower (b k m) : Linked b (16^k*m) ↔ Linked b m := by
  induction k with
  | zero => simp
  | succ k ih => rwa [Nat.pow_succ',Nat.mul_assoc,linked16]

theorem chartTower (b k m) : Chart b (16^(k+1)*m) ↔ Linked b m := by
  rw [Nat.pow_succ',Nat.mul_assoc,chart16,linkedTower]

theorem fate (b k m) :
    Chart b (16^k*m) ↔ if k = 0 then Chart b m else Linked b m := by
  cases k with
  | zero => simp
  | succ k => simp only [chartTower,Nat.succ_ne_zero, ite_false]

end Sun24.R03
