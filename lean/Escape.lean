import Obstacle
import Closed

namespace Sun24.R03

theorem primitive_escape (xs : List (Nat × Nat)) (pos : ∀ t ∈ xs, 0 < F t.1 t.2)
    (m bound : Nat) (hm : m%16 ≠ 0) :
    ∃ n, bound < n ∧ n%48 = m%48 ∧ n%16 ≠ 0 ∧ G n ∧ Miss xs n := by
  let r := 2016+m%48
  have hr : r%16 ≠ 0 := by unfold r; omega
  have ht := small_exact hr (by unfold r; omega)
  have low : ∀ i ∈ missG, i ≤ 1982 := by decide +kernel
  have yes : G r := ht.2.1.mpr (fun h => by have := low _ h; unfold r at this; omega)
  obtain ⟨n,l,e,g,miss⟩ := escape xs pos 48 r bound (by decide) yes
  unfold r at e
  exact ⟨n,l,by omega,by omega,g,miss⟩

def box (k : Nat) :=
  (List.range k).flatMap (fun u => (List.range k).map (fun v => (u+1,v+1)))

private theorem box_spec (u v k : Nat) :
    (u,v) ∈ box k ↔ 0 < u ∧ u ≤ k ∧ 0 < v ∧ v ≤ k := by
  simp only [box,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,e,f⟩; omega
  · rintro ⟨hu,huk,hv,hvk⟩
    exact ⟨u-1,by omega,v-1,by omega,by omega,by omega⟩

/-- In each primitive class, even the least successful P weight is unbounded
    along genuine G inputs. This does not say it is large compared with n. -/
theorem unbounded_weight (m k bound : Nat) (hm : m%16 ≠ 0) :
    ∃ n, bound < n ∧ n%48 = m%48 ∧ n%16 ≠ 0 ∧ G n ∧
    ∀ u v z w, 0 < u → 0 < v → F u v+z*z+w*w = n → k < F u v := by
  have all : ∀ t ∈ box k, 0 < F t.1 t.2 := by
    rintro ⟨u,v⟩ h
    obtain ⟨a,_,b,_⟩ := (box_spec _ _ _).mp h
    have p := Nat.mul_pos a b
    have := Nat.mul_pos p p
    change 0 < F u v
    unfold F; omega
  obtain ⟨n,l,e,h,g,s⟩ := primitive_escape _ all m bound hm
  refine ⟨n,l,e,h,g,?_⟩
  intro u v z w hu hv eq
  by_cases small : F u v ≤ k
  · have x := Nat.mul_le_mul_left u hv
    have y := Nat.mul_le_mul_right v hu
    have a := Nat.mul_le_mul_left (u*v) (Nat.mul_pos hu hv)
    unfold F at small
    have mem := (box_spec u v k).mpr ⟨hu,by omega,hv,by omega⟩
    exact (s (u,v) mem z w eq).elim
  · omega

end Sun24.R03
