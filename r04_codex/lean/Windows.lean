import Closed

namespace Sun24.R04
open R03

/-- A witness inside this finite box is also an unrestricted G witness. -/
def BoxG (m : Nat) : Prop := ∃ u v z w : Nat, 0 < u ∧ u ≤ 21 ∧ 0 < v ∧ v ≤ 180 ∧
    z < 896 ∧ w < 896 ∧ F u v + z*z + w*w = m ∧ Local (z*z+w*w)

theorem unrestricted {m} (h : BoxG m) : G m := by
  obtain ⟨u,v,z,w,a,_,b,_,_,_,e,g⟩ := h
  exact (actual_G _).mpr ⟨u,v,z,w,a,b,e,g⟩

-- The bit decoding steps follow Board.lean, retaining both coordinate bounds.
private theorem tail {m : Nat} (h : (validTails 896).testBit m = true) :
    ∃ z w : Nat, z < 896 ∧ w < 896 ∧ z*z+w*w = m ∧ Local (z*z+w*w) := by
  rw [validTails,grid_spec] at h
  obtain ⟨z,hz,h⟩ := h
  split at h
  · simp at h
  · rename_i hn
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,squares,grid_spec] at h
    obtain ⟨le,w,hw,b⟩ := h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at b
    refine ⟨z,w,hz,hw,by omega,(local_tail _ _).mpr ?_⟩
    have sq3 (a : Nat) : (a%3 = 0 ∧ a*a%3 = 0) ∨ a*a%3 = 1 := by
      rw [Nat.mul_mod]
      rcases (show a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 by omega) with e|e|e <;> rw [e] <;> decide
    have ez := sq3 z
    have ew := sq3 w
    omega

private theorem axis (k m : Nat) (h : (axes k).testBit m = true) : m%16 = 0 := by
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

/-- Shift to a window origin first. If f < lo the tail can straddle
    the left boundary. An empty lane never supplies a positive witness. -/
def lane (lo f : Nat) : Nat :=
  if lo ≤ f then
    if f < lo+1048576 then validTails 896 <<< (f-lo) else 0
  else
    if lo < f+2*896*896 then validTails 896 >>> (lo-f) else 0

private theorem decode {lo f i : Nat} (h : (lane lo f).testBit i = true) :
    ∃ z w : Nat, z < 896 ∧ w < 896 ∧ f+z*z+w*w = lo+i ∧ Local (z*z+w*w) := by
  unfold lane at h
  split at h <;> split at h
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨z,w,hz,hw,eq,g⟩ := tail h.2
    exact ⟨z,w,hz,hw,by omega,g⟩
  · simp at h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨z,w,hz,hw,eq,g⟩ := tail h
    exact ⟨z,w,hz,hw,by omega,g⟩
  · simp at h

/-- Skip inactive shifts before allocating a union. This duplicates only
    a necessary filter, so a skipped entry cannot create a witness. -/
def sparse (lo u : Nat) : Nat → Nat
  | 0 => 0
  | b+1 =>
    let f := F (u+1) (b+1)
    if lo < f + 2*896*896 ∧ f < lo+1048576 then
      sparse lo u b ||| lane lo f
    else sparse lo u b

private theorem sparse_spec {lo u b i : Nat} (h : (sparse lo u b).testBit i = true) :
    ∃ v, v < b ∧ (lane lo (F (u+1) (v+1))).testBit i = true := by
  induction b with
  | zero => simp [sparse] at h
  | succ b ih =>
    have old (e : (sparse lo u b).testBit i = true) :
        ∃ v, v < b+1 ∧ (lane lo (F (u+1) (v+1))).testBit i = true := by
      obtain ⟨v,hv,e⟩ := ih e
      exact ⟨v,by omega,e⟩
    simp only [sparse] at h
    split at h
    · rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim old (fun e => ⟨b,by omega,e⟩)
    · exact old h

def cover (j a b : Nat) :=
  grid (fun u => sparse (1048576*j) u b) a

def Window (j a b : Nat) : Prop :=
  (cover j a b ||| axes 16 ||| (if j = 0 then holes missG else 0)) &&&
    (2^1048576-1) = 2^1048576-1

theorem read_window {j a b : Nat} (checked : Window j a b) (ha : a ≤ 21) (hb : b ≤ 180)
    {m : Nat} (hm : m%16 ≠ 0) (out : m ∉ missG) (lo : 1048576*j ≤ m)
    (hi : m < 1048576*(j+1)) : BoxG m := by
  let i := m-1048576*j
  have lt : i < 1048576 := by unfold i; omega
  have eq : 1048576*j+i = m := by unfold i; omega
  have h := congrArg (fun bits : Nat => bits.testBit i) checked
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true lt,Bool.and_true,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · rw [cover,grid_spec] at h
    obtain ⟨u,hu,h⟩ := h
    obtain ⟨v,hv,h⟩ := sparse_spec h
    obtain ⟨z,w,hz,hw,rep,g⟩ := decode h
    exact ⟨u+1,v+1,z,w,by omega,by omega,by omega,by omega,hz,hw,rep.trans eq,g⟩
  · have := axis _ _ h; omega
  · split at h
    · rw [holes_spec] at h
      have e : i = m := by omega
      exact (out (e ▸ h)).elim
    · simp at h

end Sun24.R04
