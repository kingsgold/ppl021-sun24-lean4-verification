import Bounds

namespace Sun24.R03

/-- A union of bit planes. The soundness direction does not assume completeness. -/
def grid (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => grid f k ||| f k

theorem grid_spec (f : Nat → Nat) (k m : Nat) :
    (grid f k).testBit m = true ↔ ∃ i, i < k ∧ (f i).testBit m = true := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    rw [grid,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,g⟩|h)
      · exact ⟨i,by omega,g⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨i,h,g⟩
      by_cases e : i = k
      · exact Or.inr (e ▸ g)
      · exact Or.inl ⟨i,by omega,g⟩

def squares (k : Nat) := grid (fun i => 2^(i*i)) k
def tails (k : Nat) := grid (fun i => squares k <<< (i*i)) k

theorem all_tails : OKTail (tails 65) := by
  apply tail_bound
  intro z w _
  rw [tails,grid_spec]
  refine ⟨z.val,z.isLt,?_⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.add_sub_cancel_left,squares,grid_spec]
  exact ⟨by simp, w.val,w.isLt,by simp⟩

def validTails (k : Nat) :=
  grid (fun z => if z%3 = 0 then 0 else squares k <<< (z*z)) k

private theorem tail_sound {k m} (h : (validTails k).testBit m = true) :
    ∃ z w : Nat, z*z+w*w = m ∧ Guard true z w := by
  rw [validTails,grid_spec] at h
  obtain ⟨z,_,hz⟩ := h
  split at hz
  · simp at hz
  · rename_i hn
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,squares,grid_spec] at hz
    obtain ⟨hz,w,_,hw⟩ := hz
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hw
    refine ⟨z,w,by omega,?_⟩
    have sq3 (a : Nat) : (a%3 = 0 ∧ a*a%3 = 0) ∨ a*a%3 = 1 := by
      rw [Nat.mul_mod]
      rcases (show a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 by omega) with e|e|e <;> rw [e] <;> decide
    have ez := sq3 z
    have ew := sq3 w
    unfold Guard
    omega

def row (k cap u v : Nat) : Nat :=
  let f := F (u+1) (v+1)
  if f < cap then validTails k <<< f else 0

def board (k cap height width : Nat) :=
  grid (fun u => grid (row k cap u) width) height

theorem board_sound {k cap a b m} (h : (board k cap a b).testBit m = true) : G m := by
  rw [board,grid_spec] at h
  obtain ⟨i,_,hi⟩ := h
  rw [grid_spec] at hi
  obtain ⟨j,_,hj⟩ := hi
  simp only [row] at hj
  split at hj
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨z,w,hw,hg⟩ := tail_sound hj.2
    exact ⟨i+1,j+1,z,w,by omega,by omega,by omega,hg⟩
  · simp at hj

def holes : List Nat → Nat
  | [] => 0
  | m::ms => 2^m ||| holes ms

theorem holes_spec (ms : List Nat) (m : Nat) : (holes ms).testBit m = true ↔ m ∈ ms := by
  induction ms with
  | nil => simp [holes]
  | cons i ms ih =>
    rw [holes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
        ih,List.mem_cons,eq_comm (a:=i)]

def axes : Nat → Nat
  | 0 => 1
  | k+1 => axes k ||| (axes k <<< (16*2^k))

private theorem axes_spec (k m : Nat) (h : (axes k).testBit m = true) : m%16 = 0 := by
  induction k generalizing m with
  | zero =>
    change ((2^0 : Nat).testBit m) = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [axes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨le,h⟩
    · exact ih m h
    · have := ih _ h; omega

def PlaneOK (k cap a b depth : Nat) (ms : List Nat) :=
  (board k cap a b ||| axes depth ||| holes ms) &&& (2^cap-1) = 2^cap-1

theorem read_plane {k cap a b depth ms} (checked : PlaneOK k cap a b depth ms)
    {m : Nat} (hm : m%16 ≠ 0) (lt : m < cap) (out : m ∉ ms) : G m := by
  have h := congrArg (fun bits : Nat => bits.testBit m) checked
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
      decide_eq_true lt,Bool.and_true,Bool.or_eq_true,holes_spec] at h
  rcases h with (h|h)|h
  · exact board_sound h
  · exact False.elim (hm (axes_spec _ _ h))
  · contradiction

end Sun24.R03
