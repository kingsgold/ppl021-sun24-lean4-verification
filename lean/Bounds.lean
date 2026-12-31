import Bridge

namespace Sun24.R03
open R02

/-- Universal negative test. A set bit is only necessary: all positive cells
    must be supplied with actual square roots separately. -/
def OKTail (mask : Nat) : Prop := ∀ z w : Nat, z*z+w*w ≤ 4096 →
  mask.testBit (z*z+w*w) = true

def fits (mask n f : Nat) (b : Bool) : Bool :=
  f ≤ n && (!b || (n-f)%3 != 0) && mask.testBit (n-f)

private theorem fits_of_tail {mask n f z w b} (ok : OKTail mask) (hn : n ≤ 4096)
    (he : f+z*z+w*w = n) (hg : Guard b z w) : fits mask n f b = true := by
  have hs : n-f = z*z+w*w := by omega
  unfold Guard at hg
  unfold fits
  rw [hs,ok _ _ (by omega)]
  cases b <;> simp_all <;> omega

private theorem sqBound {a b : Nat} (h : a*a < b*b) : a < b := by
  by_cases e : b ≤ a
  · have := Nat.mul_le_mul e e; omega
  · omega

theorem tail_bound (mask : Nat)
    (ok : ∀ z w : Fin 65, z.val*z.val+w.val*w.val ≤ 4096 →
      mask.testBit (z.val*z.val+w.val*w.val) = true) : OKTail mask := by
  intro z w h
  exact ok ⟨z,sqBound (by omega)⟩ ⟨w,sqBound (by omega)⟩ h

def checkChart (mask n : Nat) (b : Bool) (i : Fin 4) (j : Fin 32) :=
  fits mask n (F (i.val+1) (j.val+1)) b

theorem no_chart {mask n b} (ok : OKTail mask) (hn : n ≤ 4096)
    (neg : ∀ i j, checkChart mask n b i j = false) : ¬ Chart b n := by
  rintro ⟨u,v,z,w,hu,hv,h,hg⟩
  have hit := fits_of_tail ok hn h hg
  unfold F at h
  have h1 : gap u v * gap u v < 81 := sqBound (b:=81) (by omega)
  have d : gap u v < 9 := sqBound h1
  have y : u*v < 65 := sqBound (by omega)
  unfold gap at d
  have hu' : u ≤ 4 := by
    by_cases e : 5 ≤ u
    · have := Nat.mul_le_mul e (show 22 ≤ v by omega); omega
    · omega
  have test := neg ⟨u-1,by omega⟩ ⟨v-1,by omega⟩
  change fits mask n (F (u-1+1) (v-1+1)) b = false at test
  rw [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv,hit] at test
  contradiction

def checkLink (mask n : Nat) (b : Bool) (i : Fin 9) (j : Fin 41) : Bool :=
  let x := i.val*i.val
  let r := j.val*j.val
  let y := (r-x)/24
  (x < r) && (x+24*y == r) && fits mask n (x*x+y*y) b

theorem no_link {mask n b} (ok : OKTail mask) (hn : n ≤ 4096)
    (neg : ∀ i j, checkLink mask n b i j = false) : ¬ Linked b n := by
  rintro ⟨x,y,z,w,⟨h,⟨p,hp⟩,⟨q,hq⟩⟩,hy,hg⟩
  have hit := fits_of_tail ok hn h hg
  have hx : x < 65 := sqBound (by omega)
  have hy' : y < 65 := sqBound (by omega)
  have t := neg ⟨p,sqBound (by omega)⟩ ⟨q,sqBound (by omega)⟩
  simp only [checkLink,← hp,show (q*q-x)/24 = y by omega,hit, hq, beq_self_eq_true,
    decide_eq_true (show x < q*q by omega), Bool.and_self] at t
  contradiction

end Sun24.R03
