import Avoid
import Closed

namespace Sun24.R04
open R03

/-- Every residue class has a starting witness, including the three imprimitive classes. -/
theorem seed (m : Nat) : ∃ r, G r ∧ r%48 = m%48 := by
  by_cases h : m%16 = 0
  · rcases (show m%48 = 0 ∨ m%48 = 16 ∨ m%48 = 32 by omega) with e|e|e
    · exact ⟨48,⟨1,4,0,4,by decide,by decide,rfl,fun _ => by decide⟩,e.symm⟩
    · exact ⟨64,⟨1,4,4,4,by decide,by decide,rfl,fun _ => by decide⟩,e.symm⟩
    · exact ⟨1472,⟨2,6,4,4,by decide,by decide,rfl,fun _ => by decide⟩,e.symm⟩
  · let r := 2016+m%48
    have ok := small_exact (m:=r) (by unfold r; omega) (by unfold r; omega)
    have low : ∀ i ∈ missG, i ≤ 1982 := by decide +kernel
    refine ⟨r,ok.2.1.mpr ?_,by unfold r; omega⟩
    intro bad
    have := low _ bad
    unfold r at this
    omega

/-- A block of k+1 consecutive non-sums of two squares ending at a genuine
    guarded chart value. Both the endpoint class and lower bound are free. -/
theorem gap48 (m k H : Nat) :
    ∃ n, H < n ∧ k < n ∧ n%48 = m%48 ∧ G n ∧
      ∀ s, n-k ≤ s → s ≤ n → ¬ ∃ a b : Nat, a*a+b*b = s := by
  obtain ⟨r,hr,eq⟩ := seed m
  obtain ⟨u,v,z,w,D,_,_,_,seq⟩ := progression hr k
  obtain ⟨le,res,_,g,avoid⟩ := seq (H+k+1)
  refine ⟨_,?_,?_,res.trans eq,g,?_⟩
  · omega
  · omega
  · rintro s hs hi ⟨a,b,he⟩
    exact avoid _ rfl (value u v z (w+D*(H+k+1))-s) (by omega) a b (by omega)

/-- Equivalently the least weight of ANY pair of coordinates is unbounded.
    The order of the four variables is free. There are no square-root,
    positivity or guard hypotheses on the representation being excluded. -/
theorem all_pairs (m k H : Nat) :
    ∃ n, H < n ∧ n%48 = m%48 ∧ G n ∧ Has n ∧
      ∀ x y z w : Nat, x*x+y*y+z*z+w*w = n → k < x*x+y*y := by
  obtain ⟨n,hi,_,eq,g,gap⟩ := gap48 m k H
  refine ⟨n,hi,eq,g,forget (chart_link g),?_⟩
  intro x y z w h
  by_cases e : x*x+y*y ≤ k
  · exact (gap (z*z+w*w) (by omega) (by omega) ⟨z,w,rfl⟩).elim
  · omega

/-- The obstruction applies to every original Sun witness, including y = 0. -/
theorem sun_weight (m k H : Nat) :
    ∃ n, H < n ∧ n%48 = m%48 ∧ G n ∧
      ∀ x y z w, Rep n x y z w → k < x*x+y*y := by
  obtain ⟨n,hi,eq,g,_,h⟩ := all_pairs m k H
  exact ⟨n,hi,eq,g,fun x y z w r => h x y z w r.1⟩

end Sun24.R04
