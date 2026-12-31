import Masks

namespace Sun24.R04
open R03

/-- The only skipped coordinates are nonprimitive inputs and the actual
    primitive G exceptions. All other coordinates have a bounded witness. -/
theorem bounded {m : Nat} (hm : m%16 ≠ 0) (le : m ≤ 8388608) (out : m ∉ missG) : BoxG m := by
  by_cases h0 : m < 1048576
  · exact read_window m0 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h1 : m < 2097152
  · exact read_window m1 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h2 : m < 3145728
  · exact read_window m2 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h3 : m < 4194304
  · exact read_window m3 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h4 : m < 5242880
  · exact read_window m4 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h5 : m < 6291456
  · exact read_window m5 (by decide) (by decide) hm out (by omega) (by omega)
  by_cases h6 : m < 7340032
  · exact read_window m6 (by decide) (by decide) hm out (by omega) (by omega)
  exact read_window m7 (by decide) (by decide) hm out (by omega) (by omega)

/-- Two directions, using the old negative proofs on exactly their stated domain. -/
theorem exact23 {m : Nat} (hm : m%16 ≠ 0) (le : m ≤ 8388608) : Exact m := by
  by_cases small : m ≤ 4096
  · exact small_exact hm small
  have low : ∀ i ∈ missP ++ missG ++ missB ++ missC, i ≤ 1982 := by decide +kernel
  have out : m ∉ missP ++ missG ++ missB ++ missC := fun h => by have := low m h; omega
  simp only [List.mem_append,not_or] at out
  have g := unrestricted (bounded hm le out.1.1.2)
  have p := weak_chart g
  have b := chart_link p
  exact ⟨⟨fun _ => out.1.1.1,fun _ => p⟩,⟨fun _ => out.1.1.2,fun _ => g⟩,
    ⟨fun _ => out.1.2,fun _ => b⟩,⟨fun _ => out.2,fun _ => chart_link g⟩,forget b⟩

theorem towers23 {m : Nat} (hm : m%16 ≠ 0) (le : m ≤ 8388608) (k : Nat) :
    (P (16^k*m) ↔ m ∉ (if k = 0 then missP else missB)) ∧
    (G (16^k*m) ↔ m ∉ (if k = 0 then missG else missC)) ∧ Has (16^k*m) :=
  classify_tower (exact23 hm le) k

/-- A simple corollary for ordinary inputs, including both endpoints. -/
theorem sun23 (n : Nat) (le : n ≤ 8388608) : Has n := by
  by_cases z : n = 0
  · subst n; exact ⟨0,0,0,0,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩
  obtain ⟨k,m,hm,eq,h⟩ := R02.strip n (by omega)
  have one : 1 ≤ 16^k := Nat.pow_pos (by decide)
  have := Nat.mul_le_mul_right m one
  exact h.mpr (exact23 hm (by omega)).2.2.2.2

/-- Each of the 29 distinct cores: all heights fail G. Seven also fail P;
    the remaining 22 have a positive chart at every strictly positive height. -/
theorem persistent29 {m : Nat} (mem : m ∈ missC) (k : Nat) :
    Has (16^k*m) ∧ ¬ G (16^k*m) ∧
    (m ∈ missB → ¬ P (16^k*m)) ∧ (P (16^(k+1)*m) ↔ m ∉ missB) := by
  have sub : ∀ i ∈ missC, i ∈ missG := by decide +kernel
  have sub' : ∀ i ∈ missB, i ∈ missP := by decide +kernel
  have e := exceptions _ (sub m mem)
  obtain ⟨p,g,a⟩ := classify_tower e k
  refine ⟨a,?_,?_,?_⟩
  · rw [g]
    split
    · exact fun h => h (sub _ mem)
    · exact fun h => h mem
  · intro b
    rw [p]
    split
    · exact fun h => h (sub' _ b)
    · exact fun h => h b
  · simpa only [Nat.succ_ne_zero,ite_false] using (classify_tower e (k+1)).1


/-- In the original coordinates, the seven force y = 0. On the other 22
    there is a positive y, but both tail coordinates must then be multiples
    of 3. This holds even before lifting the positive chart. -/
theorem rigidity29 {m : Nat} (mem : m ∈ missC) (k : Nat) :
    (m ∈ missB ↔ ∀ x y z w, Rep (16^k*m) x y z w → y = 0) ∧
    (m ∉ missB → ∃ x y z w, Rep (16^k*m) x y z w ∧ 0 < y) ∧
    (∀ x y z w, Rep (16^k*m) x y z w → 0 < y → z%3 = 0 ∧ w%3 = 0) := by
  have sub : ∀ i ∈ missC, i ∈ missG := by decide +kernel
  have e := exceptions _ (sub m mem)
  have b : B (16^k*m) ↔ m ∉ missB := (linkedTower false k m).trans e.2.2.1
  have c : C (16^k*m) ↔ m ∉ missC := (linkedTower true k m).trans e.2.2.2.1
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro bad x y z w h
    by_cases pos : 0 < y
    · exact (b.mp ⟨x,y,z,w,h,pos,by simp [Guard]⟩ bad).elim
    · omega
  · intro forced
    by_cases bad : m ∈ missB
    · exact bad
    obtain ⟨x,y,z,w,h,hy,_⟩ := b.mpr bad
    have := forced x y z w h
    omega
  · intro ok
    obtain ⟨x,y,z,w,h,hy,_⟩ := b.mpr ok
    exact ⟨x,y,z,w,h,hy⟩
  · intro x y z w h pos
    have div : (z*z+w*w)%3 = 0 := by
      by_cases d : (z*z+w*w)%3 = 0
      · exact d
      exact (c.mp ⟨x,y,z,w,h,pos,fun _ => d⟩ mem).elim
    have mod3 : ∀ i j : Fin 3, (i.val*i.val+j.val*j.val)%3 = 0 →
        i.val = 0 ∧ j.val = 0 := by decide
    apply mod3 ⟨z%3,by omega⟩ ⟨w%3,by omega⟩
    rw [Nat.add_mod,← Nat.mul_mod,← Nat.mul_mod,← Nat.add_mod]
    exact div

theorem counts : missB.Nodup ∧ missC.Nodup ∧ missB.length = 7 ∧ missC.length = 29 ∧
    (∀ m ∈ missB, m ∈ missC) ∧ (∀ m ∈ missC, m%16 ≠ 0 ∧ m ≤ 4096) := by decide +kernel

end Sun24.R04
