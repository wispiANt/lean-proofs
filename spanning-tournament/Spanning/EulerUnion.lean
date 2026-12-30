module

public import Spanning.EulerBinom
public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β γ : Type} {m N D : Nat} {X P : List β}

/-- A set specified by a duplicate-free list can be checked in the order
it inherits from the ambient vertex list. -/
theorem subset_perm_sublist (np : P.Nodup) (nx : X.Nodup) (sub : X ⊆ P) :
    ∃ Y, Y.Sublist P ∧ X.Perm Y := by
  let Y := P.filter fun i => decide (i ∈ X)
  have ny : Y.Nodup := np.filter _
  refine ⟨Y,List.filter_sublist,(List.perm_ext_iff_of_nodup nx ny).mpr ?_⟩
  intro i
  exact ⟨fun ix => List.mem_filter.mpr ⟨sub ix,decide_eq_true ix⟩,
    fun iy => of_decide_eq_true (List.mem_filter.mp iy).2⟩

namespace Union

def choose : List β → Nat → List (List β)
  | _, 0 => [[]]
  | [], _+1 => []
  | i :: l, a+1 => choose l (a+1) ++ (choose l a).map (i :: ·)

theorem length_choose (P : List β) (a : Nat) :
    (choose P a).length = binom P.length a := by
  induction P generalizing a with
  | nil => cases a <;> simp [choose,binom]
  | cons i l ih => cases a <;> simp [choose,binom,ih]

theorem mem_choose {a : Nat} :
    X ∈ choose P a ↔ X.Sublist P ∧ X.length = a := by
  induction P generalizing X a with
  | nil =>
    cases a with
    | zero => simp [choose]
    | succ a =>
      simp only [choose,List.not_mem_nil,List.sublist_nil]
      constructor
      · exact False.elim
      rintro ⟨rfl,e⟩
      simp at e
  | cons i l ih =>
    cases a with
    | zero =>
      simp only [choose,List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨List.nil_sublist _,rfl⟩,
        fun e => List.eq_nil_of_length_eq_zero e.2⟩
    | succ a =>
      rw [choose,List.mem_append,List.mem_map]
      constructor
      · rintro (h|⟨T,h,rfl⟩)
        · obtain ⟨sub,len⟩ := ih.mp h
          exact ⟨sub.cons i,len⟩
        obtain ⟨sub,len⟩ := ih.mp h
        exact ⟨sub.cons_cons i,by simp [len]⟩
      rintro ⟨sub,len⟩
      cases sub with
      | cons _ p => exact .inl (ih.mpr ⟨p,len⟩)
      | cons_cons _ p => exact .inr ⟨_,ih.mpr ⟨p,Nat.succ.inj len⟩,rfl⟩

private theorem map_add (L : List γ) (f g : γ → Nat) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem member_le (L : List γ) (f : γ → Nat) (i : γ) (hi : i ∈ L) :
    f i ≤ (L.map f).sum := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|e
    · omega
    have := ih e
    omega

private theorem cover (E : List (α × α)) (L : List γ) (base keep : List α → Nat)
    (event : γ → List α → Nat)
    (le : ∀ s, base s ≤ keep s ∨ ∃ i ∈ L, base s ≤ event i s) :
    pairSum E base ≤ pairSum E keep + (L.map (fun i => pairSum E (event i))).sum := by
  induction E generalizing base keep event with
  | nil =>
    rcases le [] with e|⟨i,hi,e⟩
    · exact Nat.le_trans e (Nat.le_add_right _ _)
    exact Nat.le_trans e (Nat.le_trans (member_le L (fun i => event i []) i hi)
      (Nat.le_add_left _ _))
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    have branch (z) := ih (fun s => base (z::s)) (fun s => keep (z::s))
      (fun i s => event i (z::s)) (fun s => le (z::s))
    have := branch x
    have := branch y
    simp only [pairSum]
    rw [map_add L (fun i => pairSum E (fun s => event i (x::s)))
      (fun i => pairSum E (fun s => event i (y::s)))]
    omega

private theorem group_cost (L : List γ) (f : γ → Nat) {C B : Nat}
    (len : L.length ≤ B) (row : ∀ i ∈ L, D * B * f i ≤ C) :
    D * (L.map f).sum ≤ C := by
  have sum (R : List γ) (sub : R ⊆ L) :
      D * B * (R.map f).sum ≤ R.length * C := by
    induction R with
    | nil => simp
    | cons i R ih =>
      have := row i (sub (List.mem_cons_self ..))
      have := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
      omega
  by_cases pos : 0 < B
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.le_trans (sum L (fun _ h => h)) (Nat.mul_le_mul_right _ len)
  rw [List.eq_nil_of_length_eq_zero (show L.length = 0 by omega)]
  simp

end Union

/-- Sum the failure charges over sublists grouped by size. No invariance
of the event under reordering is required for this statement. -/
theorem union_bound (E : List (α × α)) (P : List β) (np : P.Nodup) (size : P.length ≤ N)
    (base : List α → Nat) (pos : 0 < pairSum E base)
    (bad : List β → List α → Prop) (cost : Nat → Nat) (_den : 0 < D)
    (small : ((List.range (m+1)).map cost).sum < D)
    (bound : ∀ X : List β, X ⊆ P → X.Nodup → 3 ≤ X.length → X.length ≤ m →
      D * binom N X.length * pairSum E (fun s => if bad X s then base s else 0) ≤
        cost X.length * pairSum E base) :
    0 < pairSum E (fun s => if ∀ X : List β, X.Sublist P → 3 ≤ X.length →
      X.length ≤ m → ¬ bad X s then base s else 0) := by
  let group (a : Nat) := if 3 ≤ a then Union.choose P a else []
  let sizes := List.range (m+1)
  let event (X : List β) (s : List α) := if bad X s then base s else 0
  let val (X : List β) := pairSum E (event X)
  let keep (s : List α) := if ∀ X : List β, X.Sublist P → 3 ≤ X.length →
    X.length ≤ m → ¬ bad X s then base s else 0
  have one (a : Nat) (ha : a ∈ sizes) :
      D * ((group a).map val).sum ≤ cost a * pairSum E base := by
    have le : a ≤ m := Nat.le_of_lt_succ (List.mem_range.mp ha)
    by_cases enough : 3 ≤ a
    · rw [show group a = Union.choose P a by simp [group,enough]]
      apply Union.group_cost _ _ (B := binom N a) (by rw [Union.length_choose]; exact binom_mono size a)
      intro X hx
      obtain ⟨sub,len⟩ := Union.mem_choose.mp hx
      have := bound X sub.subset (np.sublist sub) (by omega) (by omega)
      rw [len] at this
      exact this
    simp [group,enough]
  have sum (L : List Nat) (sub : L ⊆ sizes) :
      D * ((L.flatMap group).map val).sum ≤ (L.map cost).sum * pairSum E base := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,Nat.mul_add,
        List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (one a (sub (List.mem_cons_self ..)))
        (ih (fun _ e => sub (List.mem_cons_of_mem _ e)))
  have total := Nat.lt_of_le_of_lt (sum sizes (fun _ e => e)) (Nat.mul_lt_mul_of_pos_right small pos)
  have cover := Union.cover E (sizes.flatMap group) base keep event (by
    intro s
    unfold keep
    split
    · exact .inl (Nat.le_refl _)
    next fails =>
      right
      apply Classical.byContradiction
      intro none
      apply fails
      intro X sub lo hi badX
      have mem : X ∈ sizes.flatMap group := by
        refine List.mem_flatMap.mpr ⟨X.length,List.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
        simp only [group,lo,ite_true]
        exact Union.mem_choose.mpr ⟨sub,rfl⟩
      exact none ⟨X,mem,by simp [event,badX]⟩)
  have lt := Nat.lt_of_mul_lt_mul_left total
  change pairSum E base ≤ pairSum E keep + ((sizes.flatMap group).map val).sum at cover
  change 0 < pairSum E keep
  omega

end Spanning.Euler
