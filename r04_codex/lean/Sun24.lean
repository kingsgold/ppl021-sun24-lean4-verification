import Init

namespace Sun24

/-- No ordering of the last two variables is needed for existence. -/
def Rep (n x y z w : Nat) : Prop :=
  x*x + y*y + z*z + w*w = n ∧ (∃ a : Nat, x = a*a) ∧ (∃ b : Nat, x + 24*y = b*b)

def Has (n : Nat) : Prop := ∃ x y z w, Rep n x y z w

private theorem sqMul (a b : Nat) : (a*b)*(a*b) = (a*a)*(b*b) := by ac_rfl

private theorem sqClass (x : Nat) :
    (x%4 = 0 ∧ x*x%16 = 0) ∨ (x%4 = 2 ∧ x*x%16 = 4) ∨
    (x%2 = 1 ∧ x*x%8 = 1) := by
  have t : ∀ i : Fin 16,
      (i.val%4 = 0 ∧ i.val*i.val%16 = 0) ∨ (i.val%4 = 2 ∧ i.val*i.val%16 = 4) ∨
      (i.val%2 = 1 ∧ (i.val*i.val%16)%8 = 1) := by decide
  have h := t ⟨x%16, Nat.mod_lt x (by decide)⟩
  simp only [← Nat.mul_mod] at h
  omega

private theorem halve {n x y z w : Nat} (h : x*x + y*y + z*z + w*w = 4*n)
    (extra : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d, x = 2*a ∧ y = 2*b ∧ z = 2*c ∧ w = 2*d ∧
      a*a + b*b + c*c + d*d = n := by
  have ev : x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 ∧ w%2 = 0 := by
    have step (r : Nat) : (r%2 = 0 ∧ r*r%4 = 0) ∨ (r%2 = 1 ∧ r*r%8 = 1) := by
      have := sqClass r
      omega
    have hx := step x
    have hy := step y
    have hz := step z
    have hw := step w
    omega
  refine ⟨x/2, y/2, z/2, w/2, by omega, by omega, by omega, by omega, ?_⟩
  rw [show x = 2*(x/2) by omega, show y = 2*(y/2) by omega,
      show z = 2*(z/2) by omega, show w = 2*(w/2) by omega,
      sqMul, sqMul 2 (y/2), sqMul 2 (z/2), sqMul 2 (w/2)] at h
  omega

private theorem unscale {x a : Nat} (h : 4*x = a*a) : ∃ b : Nat, x = b*b := by
  have := sqClass a
  have he : a = 2*(a/2) := by omega
  rw [he, sqMul] at h
  exact ⟨a/2, by omega⟩

/-- Every witness, not just a chosen one, descends. The square on x rules out
    the all-odd alternative in the second halving. -/
theorem descend {n x y z w : Nat} (h : Rep (16*n) x y z w) :
    ∃ a b c d, x = 4*a ∧ y = 4*b ∧ z = 4*c ∧ w = 4*d ∧ Rep n a b c d := by
  obtain ⟨hs, ⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  rw [show 16*n = 4*(4*n) by omega] at hs
  obtain ⟨i,j,k,l,hx,hy,hz,hw,hh⟩ := halve hs (Or.inl (by omega))
  have := sqClass p
  obtain ⟨a,b,c,d,hi,hj,hk,hl,hab⟩ := halve hh (Or.inr (by omega))
  exact ⟨a,b,c,d, by omega, by omega, by omega, by omega, hab,
    unscale (a := p) (by omega), unscale (a := q) (by omega)⟩

theorem lift16 {n x y z w : Nat} (h : Rep n x y z w) :
    Rep (16*n) (4*x) (4*y) (4*z) (4*w) := by
  obtain ⟨hs, ⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  refine ⟨?_, ⟨2*p, ?_⟩, ⟨2*q, ?_⟩⟩
  · rw [sqMul 4 x, sqMul 4 y, sqMul 4 z, sqMul 4 w]; omega
  · rw [sqMul 2 p]; omega
  · rw [sqMul 2 q]; omega

theorem scale_iff (n : Nat) : Has (16*n) ↔ Has n := by
  constructor
  · rintro ⟨x,y,z,w,h⟩
    obtain ⟨a,b,c,d,_,_,_,_,r⟩ := descend h
    exact ⟨a,b,c,d,r⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨_,_,_,_,lift16 h⟩

/-- Conditional equivalence only: neither side is assumed as a fact. -/
theorem eventual_iff_all : (∃ B, ∀ n, B ≤ n → Has n) ↔ (∀ n, Has n) := by
  constructor
  · rintro ⟨B,h⟩ n
    by_cases hn : n = 0
    · subst n; exact ⟨0,0,0,0,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩
    have step (k : Nat) : k < 16^k*n ∧ (Has (16^k*n) ↔ Has n) := by
      induction k with
      | zero => simp [Nat.pos_of_ne_zero hn]
      | succ k ih =>
        rw [Nat.pow_succ', Nat.mul_assoc, scale_iff]
        exact ⟨by omega, ih.2⟩
    exact (step B).2.mp (h _ (Nat.le_of_lt (step B).1))
  · exact fun h => ⟨0, fun n _ => h n⟩

private theorem small {r : Nat} (h : r*r ≤ 2) : r ≤ 1 := by
  by_cases h' : 2 ≤ r
  · have := Nat.mul_le_mul h' h'
    omega
  · omega

private theorem base8 {x y z w : Nat} (h : Rep 8 x y z w) : x = 0 ∧ y = 0 := by
  obtain ⟨hs, ⟨p,hp⟩, ⟨q,hq⟩⟩ := h
  obtain ⟨a,b,c,d,hx,hy,_,_,hab⟩ := halve (n := 2) hs (Or.inl rfl)
  have ha := small (r := a) (by omega)
  have hb := small (r := b) (by omega)
  have hc := sqClass p
  have t : ∀ i : Fin 5, i.val*i.val%5 ≠ 3 := by decide
  have h5 := t ⟨q%5, Nat.mod_lt q (by decide)⟩
  simp only [← Nat.mul_mod] at h5
  omega

/-- An infinite family on which no representation can have a positive y. -/
theorem forced_zero (k : Nat) {x y z w : Nat} (h : Rep (16^k*8) x y z w) :
    x = 0 ∧ y = 0 := by
  induction k generalizing x y z w with
  | zero => exact base8 (by simpa using h)
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    obtain ⟨a,b,c,d,_,_,_,_,r⟩ := descend h
    have := ih r
    omega

theorem family_has (k : Nat) : Has (16^k*8) := by
  induction k with
  | zero => exact ⟨0,0,2,2,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩
  | succ k ih => rwa [Nat.pow_succ', Nat.mul_assoc, scale_iff]

def gap (u v : Nat) := (v - 6*u) + (6*u - v)
def F (u v : Nat) := (gap u v * gap u v) * (gap u v * gap u v) + (u*v)*(u*v)

private theorem param (u v : Nat) :
    gap u v * gap u v + 24*(u*v) = (v + 6*u)*(v + 6*u) := by
  unfold gap
  rcases Nat.le_total v (6*u) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
    generalize he : 6*u-v = t
    have ht : 6*u = t+v := by omega
    grind
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
    generalize he : v-6*u = t
    have ht : v = t+6*u := by omega
    rw [ht]
    grind

theorem no_positive_box (k u v z w : Nat) (hu : 0 < u) (hv : 0 < v) :
    F u v + z*z + w*w ≠ 16^k*8 := by
  intro h
  have r : Rep (16^k*8) (gap u v * gap u v) (u*v) z w :=
    ⟨h, ⟨_,rfl⟩, ⟨_,param u v⟩⟩
  exact (Nat.ne_of_gt (Nat.mul_pos hu hv)) (forced_zero k r).2

/-- The seven pairs in §3.1 of arXiv:2609.13338v1, with arbitrary lifts. -/
def Seven (u v : Nat) : Prop :=
  (u%96 = 0 ∧ v%96 = 0) ∨ (u%96 = 1 ∧ v%96 = 1) ∨
  (u%96 = 3 ∧ v%96 = 2) ∨ (u%96 = 1 ∧ v%96 = 3) ∨
  (u%96 = 1 ∧ v%96 = 8) ∨ (u%96 = 0 ∧ v%96 = 2) ∨
  (u%96 = 0 ∧ v%96 = 4)

def Local (s : Nat) : Prop := s%3 ≠ 0 ∧ ∃ e t : Nat, s = 2^e*(4*t+1)

private theorem badOdd (s : Nat) (h : Local s) :
    s%8 ≠ 6 ∧ s%16 ≠ 12 ∧ s%64 ≠ 48 ∧ s%256 ≠ 192 := by
  obtain ⟨_, e, t, rfl⟩ := h
  have aux (i : Nat) : ∀ a : Nat, a = 2^i*(4*t+1) →
      a%4 ≠ 3 ∧ a%8 ≠ 6 ∧ a%16 ≠ 12 ∧ a%32 ≠ 24 ∧
      a%64 ≠ 48 ∧ a%128 ≠ 96 ∧ a%256 ≠ 192 := by
    induction i with
    | zero => simp only [Nat.pow_zero, Nat.one_mul]; intros; omega
    | succ i ih =>
      intro a ha
      rw [Nat.pow_succ', Nat.mul_assoc] at ha
      have := ih _ rfl
      omega
  have := aux e _ rfl
  omega

private theorem sqZero {a m : Nat} (h : a%m = 0) : a*a%(m*m) = 0 := by
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero h
  rw [hb, sqMul, Nat.mul_mod_right]

private theorem sqFour (a : Nat) (h : a%16 = 4) : a*a%64 = 16 := by
  have t : ∀ i : Fin 64, i.val%16 = 4 → i.val*i.val%64 = 16 := by decide
  have hh := t ⟨a%64, Nat.mod_lt a (by decide)⟩
  simp only [← Nat.mul_mod] at hh
  omega

private theorem mult3 (a b : Nat) (h : a%3 = 0) : a*b%3 = 0 := by
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]

private theorem third {u v : Nat} (h : v%3 = 0) : F u v%3 = 0 := by
  have hg : gap u v%3 = 0 := by unfold gap; omega
  have hy : u*v%3 = 0 := by rw [Nat.mul_comm]; exact mult3 _ _ h
  unfold F
  rw [Nat.add_mod, mult3 _ _ (mult3 _ _ hg), mult3 _ _ hy]

private theorem fourth16 {a : Nat} (h : a%4 = 2) : a*a*(a*a)%64 = 16 := by
  have := sqClass a
  exact sqFour _ (by omega)

private theorem gap_multiples {u v : Nat} (h : gap u v%4 = 2) (hy : u*v%8 = 0) :
    F u v%64 = 16 := by
  have hx := fourth16 h
  have hs := sqZero hy
  unfold F
  omega

private theorem residues {u v : Nat} (h : Seven u v) :
    F u v%3 = 0 ∨ F u v%8 = 2 ∨ F u v%16 = 4 ∨ F u v%64 = 16 ∨ F u v%256 = 0 := by
  rcases h with h|h|h|h|h|h|h
  · exact Or.inl (third (by omega))
  · have hg : gap u v%2 = 1 := by unfold gap; omega
    have hy : u*v%2 = 1 := by rw [Nat.mul_mod, show u%2 = 1 by omega, show v%2 = 1 by omega]
    have h1 := sqClass (gap u v)
    have h2 := sqClass (gap u v * gap u v)
    have h3 := sqClass (u*v)
    unfold F
    omega
  · have hg : gap u v%4 = 0 := by unfold gap; omega
    have hy : u*v%4 = 2 := by rw [Nat.mul_mod, show u%4 = 3 by omega, show v%4 = 2 by omega]
    have h1 := sqClass (gap u v)
    have h2 := sqClass (gap u v * gap u v)
    have h3 := sqClass (u*v)
    unfold F
    omega
  · exact Or.inl (third (by omega))
  · have hy : u*v%8 = 0 := by rw [Nat.mul_mod, show v%8 = 0 by omega, Nat.mul_zero]
    have := gap_multiples (u := u) (v := v) (by unfold gap; omega) hy
    omega
  · have hy : u*v%8 = 0 := by rw [Nat.mul_mod, show u%8 = 0 by omega, Nat.zero_mul]
    have := gap_multiples (u := u) (v := v) (by unfold gap; omega) hy
    omega
  · have hg : gap u v%4 = 0 := by unfold gap; omega
    have hy : u*v%16 = 0 := by rw [Nat.mul_mod, show u%16 = 0 by omega, Nat.zero_mul]
    have hx := sqZero (sqZero hg)
    have hs := sqZero hy
    unfold F
    omega

/-- Even allowing the valuation to vary with each lift, (3.1) is impossible
    on this entire progression for all seven listed classes. -/
theorem seven_obstruction (k u v s : Nat) (h : Seven u v) (hs : Local s) :
    F u v + s ≠ 192 + 768*k := by
  have := residues h
  have hb := badOdd s hs
  have h3 := hs.1
  omega

#print axioms sqMul
#print axioms sqClass
#print axioms halve
#print axioms unscale
#print axioms descend
#print axioms lift16
#print axioms scale_iff
#print axioms eventual_iff_all
#print axioms small
#print axioms base8
#print axioms forced_zero
#print axioms family_has
#print axioms param
#print axioms no_positive_box
#print axioms badOdd
#print axioms sqZero
#print axioms sqFour
#print axioms mult3
#print axioms third
#print axioms fourth16
#print axioms gap_multiples
#print axioms residues
#print axioms seven_obstruction

end Sun24
