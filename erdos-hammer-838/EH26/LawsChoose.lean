module

public import EH26.LawsModel

/-! Sampling without replacement by Pascal recursion. The exact
single and pair counts refer to the same finite list. -/

@[expose] public section
namespace EH26.Laws
open EH25.Geo
def selections : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => [[]]
  | n+1, h+1 => selections n (h+1) ++ (selections n h).map (n :: ·)

def size (n h : Nat) := (selections n h).length

@[simp] theorem size_zero (n : Nat) : size n 0 = 1 := by cases n <;> rfl

theorem size_succ (n h : Nat) :
    size (n+1) (h+1) = size n (h+1) + size n h := by simp [size,selections]

theorem size_pos {h n : Nat} (b : h ≤ n) : 0 < size n h := by
  induction n generalizing h with
  | zero => have : h = 0 := by omega
            simp [this]
  | succ n ih =>
    cases h with
    | zero => simp
    | succ h => rw [size_succ]; have := ih (h:=h) (by omega); omega

theorem size_eq (n h : Nat) : (n+1)*size n h = (h+1)*size (n+1) (h+1) := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => rfl
    | succ h => rw [size_succ]; simp [size,selections]
  | succ n ih =>
    rw [size_succ]
    cases h with
    | zero =>
      have := ih 0
      simp only [size_zero] at *
      grind
    | succ h =>
      have := ih h
      have := ih (h+1)
      have := size_succ n h
      grind

def pick (a : List Nat) (j : Nat) := decide (j ∈ a)

theorem bounded {a : List Nat} {n h : Nat} (ha : a ∈ selections n h) :
    ∀ j ∈ a, j < n := by
  induction n generalizing a h with
  | zero => cases h <;> simp [selections] at ha <;> simp [ha]
  | succ n ih =>
    cases h with
    | zero => simp [selections] at ha; simp [ha]
    | succ h =>
      rw [selections] at ha
      rcases List.mem_append.mp ha with u|u
      · exact fun j hj => Nat.lt_succ_of_lt (ih u j hj)
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp u
      intro j hj
      rcases List.mem_cons.mp hj with rfl|t
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih m j t)

def count (n h j : Nat) := ((selections n h).filter fun a => pick a j).length

theorem above (n h : Nat) : count n h n = 0 := by
  unfold count
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro a ha
  have ne : n ∉ a := fun t => Nat.lt_irrefl _ (bounded ha n t)
  simp [pick,ne]

@[simp] theorem empty (n j : Nat) : count n 0 j = 0 := by
  cases n <;> simp [count,selections,pick]

theorem count_eq (n h j : Nat) (hj : j < n+1) :
    count (n+1) (h+1) j = size n h := by
  rw [count,selections,List.filter_append,List.length_append,List.filter_map,List.length_map]
  by_cases e : j = n
  · subst j
    change count n (h+1) n + _ = _
    rw [above,Nat.zero_add]
    unfold size
    congr 1
    exact List.filter_eq_self.mpr (by simp [pick])
  · have r (a : List Nat) : pick (n::a) j = pick a j := by simp [pick,e]
    simp only [Function.comp_def,r]
    change count n (h+1) j + count n h j = size n h
    cases n with
    | zero => omega
    | succ n =>
      have u : j < n+1 := by omega
      rw [count_eq n h j u]
      cases h with
      | zero => simp
      | succ h => rw [count_eq n h j u,size_succ n h]
termination_by n

end EH26.Laws
