import Range
import AllPairs
open Sun24 Sun24.R03 Sun24.R04

-- Consumer-side statements. Deliberately restate the predicates.
example : ∀ n : Nat, n ≤ 8388608 →
    ∃ x y z w p q : Nat, x*x+y*y+z*z+w*w = n ∧ x = p*p ∧ x+24*y = q*q := by
  intro n le
  obtain ⟨x,y,z,w,h,⟨p,hp⟩,⟨q,hq⟩⟩ := sun23 n le
  exact ⟨x,y,z,w,p,q,h,hp,hq⟩

example (k m : Nat) (hm : m%16 ≠ 0) (le : m ≤ 8388608) :
    ((∃ u v z w : Nat, 0 < u ∧ 0 < v ∧ F u v + z*z+w*w = 16^(k+1)*m)
       ↔ m ∉ ([1,8,17,24,29,344,1784] : List Nat)) ∧
    ((∃ u v z w : Nat, 0 < u ∧ 0 < v ∧ F u v + z*z+w*w = 16^(k+1)*m ∧ Local (z*z+w*w))
       ↔ m ∉ ([1,2,5,8,11,14,17,20,23,24,26,29,35,47,50,59,71,74,83,113,344,365,
                   449,1157,1400,1619,1688,1724,1784] : List Nat)) := by
  obtain ⟨p,g,_⟩ := towers23 hm le (k+1)
  simp only [Nat.succ_ne_zero,ite_false] at p g
  rw [← actual_G]
  refine ⟨?_,g⟩
  simpa only [P, Chart, Guard, missB, Bool.false_eq_true, false_implies,and_true] using p

example (r k H : Nat) :
    ∃ n, H < n ∧ k < n ∧ n%48 = r%48 ∧
      (∃ u v z w : Nat, 0 < u ∧ 0 < v ∧ F u v + z*z+w*w = n ∧ Local (z*z+w*w)) ∧
      (∀ f a b : Nat, f ≤ k → f+a*a+b*b ≠ n) := by
  obtain ⟨n,t,s,h,g,bad⟩ := gap48 r k H
  refine ⟨n,t,s,h,(actual_G _).mp g,?_⟩
  intro f a b le eq
  exact bad (a*a+b*b) (by omega) (by omega) ⟨a,b,rfl⟩

example : P 1724 ∧ ¬ G 1724 ∧ Has 1784 ∧ ¬ P 1784 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := persistent 0
  simpa using And.intro c (And.intro d (And.intro a b))
