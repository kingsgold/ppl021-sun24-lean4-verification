import Board

namespace Sun24.R03
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def missP : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 47, 74, 83, 146, 245, 344, 1667, 1784]
def missG : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 35, 47, 50, 59, 71, 74, 83, 113, 146, 197, 245, 314, 338, 344, 365, 377, 449, 785, 827, 1157, 1400, 1427, 1619, 1667, 1688, 1724, 1784, 1982]
def missB : List Nat := [1, 8, 17, 24, 29, 344, 1784]
def missC : List Nat := [1, 2, 5, 8, 11, 14, 17, 20, 23, 24, 26, 29, 35, 47, 50, 59, 71, 74, 83, 113, 344, 365, 449, 1157, 1400, 1619, 1688, 1724, 1784]

def Exact (n : Nat) :=
  (P n ↔ n ∉ missP) ∧ (G n ↔ n ∉ missG) ∧
  (B n ↔ n ∉ missB) ∧ (C n ↔ n ∉ missC) ∧ Has n

private theorem yes {p q : Prop} (a : p) (b : q) : p ↔ q := ⟨fun _ => b, fun _ => a⟩
private theorem no {p q : Prop} (a : ¬p) (b : ¬q) : p ↔ q :=
  ⟨fun h => (a h).elim, fun h => (b h).elim⟩

private theorem inside {n : Nat} (out : n ∉ missG) (g : G n) : Exact n := by
  have sub : ∀ x ∈ missP ++ missB ++ missC, x ∈ missG := by decide +kernel
  have avoid : n ∉ missP ++ missB ++ missC := fun h => out (sub n h)
  simp only [List.mem_append,not_or] at avoid
  exact ⟨yes (weak_chart g) avoid.1.1,yes g out,yes (chart_link (weak_chart g)) avoid.1.2,
    yes (chart_link g) avoid.2,forget (chart_link g)⟩

private theorem on_list {x : Nat} {xs : List Nat} (h : Exact x)
    (t : ∀ i ∈ xs, Exact i) : ∀ i ∈ x::xs, Exact i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h'
  · exact h
  · exact t i h'

private theorem ex1 : Exact 1 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨0,0,0,1,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩⟩

private theorem ex2 : Exact 2 := by
  have b : B 2 := ⟨1,1,0,0,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex3 : Exact 3 := by
  have b : B 3 := ⟨1,1,0,1,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 3 := ⟨1,1,0,1,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex4 : Exact 4 := by
  have b : B 4 := ⟨1,1,1,1,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 4 := ⟨1,1,1,1,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex5 : Exact 5 := by
  have b : B 5 := ⟨1,2,0,0,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex6 : Exact 6 := by
  have b : B 6 := ⟨1,1,0,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 6 := ⟨1,1,0,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex7 : Exact 7 := by
  have b : B 7 := ⟨1,1,1,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 7 := ⟨1,1,1,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex8 : Exact 8 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨0,0,2,2,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩⟩

private theorem ex9 : Exact 9 := by
  have b : B 9 := ⟨1,2,0,2,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 9 := ⟨1,2,0,2,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex10 : Exact 10 := by
  have b : B 10 := ⟨1,1,2,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 10 := ⟨1,1,2,2,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex11 : Exact 11 := by
  have b : B 11 := ⟨1,1,0,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex12 : Exact 12 := by
  have b : B 12 := ⟨1,1,1,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 12 := ⟨1,1,1,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex13 : Exact 13 := by
  have b : B 13 := ⟨1,2,2,2,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 13 := ⟨1,2,2,2,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex14 : Exact 14 := by
  have b : B 14 := ⟨1,2,0,3,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex15 : Exact 15 := by
  have b : B 15 := ⟨1,1,2,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 15 := ⟨1,1,2,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex17 : Exact 17 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨0,0,1,4,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩⟩

private theorem ex18 : Exact 18 := by
  have b : B 18 := ⟨1,1,0,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 18 := ⟨1,1,0,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex19 : Exact 19 := by
  have b : B 19 := ⟨1,1,1,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 19 := ⟨1,1,1,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex20 : Exact 20 := by
  have b : B 20 := ⟨1,1,3,3,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex21 : Exact 21 := by
  have b : B 21 := ⟨1,2,0,4,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 21 := ⟨1,2,0,4,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex22 : Exact 22 := by
  have b : B 22 := ⟨1,1,2,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 22 := ⟨1,1,2,4,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex23 : Exact 23 := by
  have b : B 23 := ⟨1,2,3,3,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex24 : Exact 24 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨4,0,2,2,rfl,⟨2,rfl⟩,⟨2,rfl⟩⟩⟩

private theorem ex25 : Exact 25 := by
  have b : B 25 := ⟨1,2,2,4,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 25 := ⟨1,2,2,4,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex26 : Exact 26 := by
  have p : P 26 := ⟨1,5,0,0,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 26 := ⟨1,5,0,0,⟨rfl,⟨1,rfl⟩,⟨11,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex29 : Exact 29 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨0,0,2,5,rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩⟩

private theorem ex35 : Exact 35 := by
  have p : P 35 := ⟨1,5,0,3,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 35 := ⟨1,5,0,3,⟨rfl,⟨1,rfl⟩,⟨11,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex47 : Exact 47 := by
  have b : B 47 := ⟨1,1,3,6,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex50 : Exact 50 := by
  have p : P 50 := ⟨1,4,3,3,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 50 := ⟨1,2,3,6,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex59 : Exact 59 := by
  have p : P 59 := ⟨1,7,0,3,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 59 := ⟨1,7,0,3,⟨rfl,⟨1,rfl⟩,⟨13,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex71 : Exact 71 := by
  have p : P 71 := ⟨1,5,3,6,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 71 := ⟨1,5,3,6,⟨rfl,⟨1,rfl⟩,⟨11,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex74 : Exact 74 := by
  have b : B 74 := ⟨1,1,6,6,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex83 : Exact 83 := by
  have b : B 83 := ⟨1,1,0,9,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex113 : Exact 113 := by
  have p : P 113 := ⟨1,4,0,9,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 113 := ⟨4,4,0,9,⟨rfl,⟨2,rfl⟩,⟨10,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex146 : Exact 146 := by
  have b : B 146 := ⟨1,1,0,12,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 146 := ⟨1,12,0,1,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex197 : Exact 197 := by
  have p : P 197 := ⟨1,8,6,9,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 197 := ⟨1,12,4,6,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 197 := ⟨1,12,4,6,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex245 : Exact 245 := by
  have b : B 245 := ⟨1,12,0,10,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 245 := ⟨1,12,0,10,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex314 : Exact 314 := by
  have p : P 314 := ⟨1,5,12,12,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 314 := ⟨1,5,12,12,⟨rfl,⟨1,rfl⟩,⟨11,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 314 := ⟨1,12,0,13,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex338 : Exact 338 := by
  have p : P 338 := ⟨1,4,9,15,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 338 := ⟨1,2,3,18,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 338 := ⟨1,12,7,12,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex344 : Exact 344 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨4,0,2,18,rfl,⟨2,rfl⟩,⟨2,rfl⟩⟩⟩

private theorem ex365 : Exact 365 := by
  have p : P 365 := ⟨1,4,3,18,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 365 := ⟨1,2,6,18,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex377 : Exact 377 := by
  have p : P 377 := ⟨1,2,6,9,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 377 := ⟨1,12,6,14,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 377 := ⟨1,12,6,14,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex449 : Exact 449 := by
  have p : P 449 := ⟨1,8,12,15,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 449 := ⟨4,8,12,15,⟨rfl,⟨2,rfl⟩,⟨14,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex785 : Exact 785 := by
  have p : P 785 := ⟨2,10,12,15,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 785 := ⟨1,12,8,24,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 785 := ⟨1,12,8,24,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex827 : Exact 827 := by
  have p : P 827 := ⟨1,5,15,24,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 827 := ⟨1,5,15,24,⟨rfl,⟨1,rfl⟩,⟨11,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 827 := ⟨1,15,5,24,⟨rfl,⟨1,rfl⟩,⟨19,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex1157 : Exact 1157 := by
  have p : P 1157 := ⟨1,4,15,30,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1157 := ⟨1,2,24,24,⟨rfl,⟨1,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex1400 : Exact 1400 := by
  have p : P 1400 := ⟨1,10,12,30,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1400 := ⟨16,10,12,30,⟨rfl,⟨4,rfl⟩,⟨16,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex1427 : Exact 1427 := by
  have p : P 1427 := ⟨1,1,15,24,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1427 := ⟨1,7,9,36,⟨rfl,⟨1,rfl⟩,⟨13,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 1427 := ⟨1,12,21,29,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex1619 : Exact 1619 := by
  have p : P 1619 := ⟨1,11,12,27,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1619 := ⟨1,40,3,3,⟨rfl,⟨1,rfl⟩,⟨31,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex1667 : Exact 1667 := by
  have b : B 1667 := ⟨1,1,12,39,⟨rfl,⟨1,rfl⟩,⟨5,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 1667 := ⟨1,12,1,39,⟨rfl,⟨1,rfl⟩,⟨17,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

private theorem ex1688 : Exact 1688 := by
  have p : P 1688 := ⟨1,10,6,36,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1688 := ⟨16,10,6,36,⟨rfl,⟨4,rfl⟩,⟨16,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex1724 : Exact 1724 := by
  have p : P 1724 := ⟨1,1,3,33,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1724 := ⟨25,1,3,33,⟨rfl,⟨5,rfl⟩,⟨7,rfl⟩⟩,by decide,by simp [Guard]⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    forget b⟩

private theorem ex1784 : Exact 1784 := by
  exact ⟨no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    no (no_link all_tails (by decide) (by decide +kernel)) (by decide),
    ⟨4,0,2,42,rfl,⟨2,rfl⟩,⟨2,rfl⟩⟩⟩

private theorem ex1982 : Exact 1982 := by
  have p : P 1982 := ⟨2,13,24,27,by decide,by decide,rfl,by simp [Guard]⟩
  have b : B 1982 := ⟨1,26,3,36,⟨rfl,⟨1,rfl⟩,⟨25,rfl⟩⟩,by decide,by simp [Guard]⟩
  have c : C 1982 := ⟨25,6,5,36,⟨rfl,⟨5,rfl⟩,⟨13,rfl⟩⟩,by decide,fun _ => by decide⟩
  exact ⟨yes p (by decide),
    no (no_chart all_tails (by decide) (by decide +kernel)) (by decide),
    yes b (by decide),
    yes c (by decide),
    forget b⟩

theorem exceptions : ∀ m ∈ missG, Exact m :=
  on_list ex1 (
  on_list ex2 (
  on_list ex3 (
  on_list ex4 (
  on_list ex5 (
  on_list ex6 (
  on_list ex7 (
  on_list ex8 (
  on_list ex9 (
  on_list ex10 (
  on_list ex11 (
  on_list ex12 (
  on_list ex13 (
  on_list ex14 (
  on_list ex15 (
  on_list ex17 (
  on_list ex18 (
  on_list ex19 (
  on_list ex20 (
  on_list ex21 (
  on_list ex22 (
  on_list ex23 (
  on_list ex24 (
  on_list ex25 (
  on_list ex26 (
  on_list ex29 (
  on_list ex35 (
  on_list ex47 (
  on_list ex50 (
  on_list ex59 (
  on_list ex71 (
  on_list ex74 (
  on_list ex83 (
  on_list ex113 (
  on_list ex146 (
  on_list ex197 (
  on_list ex245 (
  on_list ex314 (
  on_list ex338 (
  on_list ex344 (
  on_list ex365 (
  on_list ex377 (
  on_list ex449 (
  on_list ex785 (
  on_list ex827 (
  on_list ex1157 (
  on_list ex1400 (
  on_list ex1427 (
  on_list ex1619 (
  on_list ex1667 (
  on_list ex1688 (
  on_list ex1724 (
  on_list ex1784 (
  on_list ex1982 (
  by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem exact_of_mask {k cap a b depth} (ok : PlaneOK k cap a b depth missG)
    {m : Nat} (hm : m%16 ≠ 0) (lt : m < cap) : Exact m := by
  by_cases h : m ∈ missG
  · exact exceptions m h
  · exact inside h (read_plane ok hm lt h)

/-- A completely general interface, including k=0. -/
theorem classify_tower {m} (h : Exact m) (k : Nat) :
    (P (16^k*m) ↔ m ∉ (if k = 0 then missP else missB)) ∧
    (G (16^k*m) ↔ m ∉ (if k = 0 then missG else missC)) ∧ Has (16^k*m) := by
  obtain ⟨p,g,b,c,s⟩ := h
  refine ⟨?_,?_,(R02.tower _ _).mpr s⟩
  · rw [P,fate]; split <;> assumption
  · rw [G,fate]; split <;> assumption

theorem small_mask : PlaneOK 64 4096 4 32 8 missG := by
  unfold PlaneOK
  decide +kernel

theorem small_exact {m} (hm : m%16 ≠ 0) (le : m ≤ 4096) : Exact m :=
  exact_of_mask small_mask hm (by omega)

/-- Two distinct obstructions, each persistent at every height. -/
theorem persistent (k : Nat) :
    (Has (16^k*1784) ∧ ¬ P (16^k*1784)) ∧
    (P (16^k*1724) ∧ ¬ G (16^k*1724)) := by
  obtain ⟨p,_,a⟩ := classify_tower ex1784 k
  obtain ⟨q,g,_⟩ := classify_tower ex1724 k
  refine ⟨⟨a,?_⟩,?_⟩
  · rw [p]; split <;> decide
  · rw [q,g]; split <;> decide

theorem recovery : ¬ P 1667 ∧ ¬ G 1982 ∧
    ∀ k, G (16^(k+1)*1667) ∧ G (16^(k+1)*1982) := by
  refine ⟨?_,?_,?_⟩
  · rw [ex1667.1]; decide
  · rw [ex1982.2.1]; decide
  · intro k
    simp only [G,chartTower]
    exact ⟨ex1667.2.2.2.1.mpr (by decide),ex1982.2.2.2.1.mpr (by decide)⟩

end Sun24.R03
