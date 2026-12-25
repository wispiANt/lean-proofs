module

public import Shen.Structure.Staircase.Normalize
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace BrualdiShen.Staircase
open Finset

variable {R C : Type*} [Fintype R] [Fintype C] {A : R → C → ℤ}

/-- A charge is admissible if every possible other position, with either
choice of sign, costs at least this much. Distances count rows. -/
structure Charge (A : R → C → ℤ) (f : C → ℕ) : Prop where
  cap : ∀ x, f x ≤ Fintype.card R
  bound : ∀ x y, x ≠ y → ∀ d, IsSign d →
    f x ≤ #{i | A i x ≠ d * A i y}

variable {f : C → ℕ}

/-- Each column uses a disjoint interval starting at its rank, even with ties.
A terminal interval may run past the maximum rank. -/
theorem interval_bound (N : ℕ) (k : C → ℕ)
    (hk : ∀ x, k x ≤ N) (hf : ∀ x, f x ≤ N)
    (h : ∀ x y, x ≠ y → k x + f x ≤ k y ∨ k y + f y ≤ k x ∨ f x = 0 ∨ f y = 0) :
    ∑ x, f x ≤ 2*N := by
  let I := fun x => Ico (k x) (k x + f x)
  have hd : (↑(univ : Finset C) : Set C).PairwiseDisjoint I := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    obtain ⟨c,d⟩ := mem_Ico.mp hj
    specialize h x y hxy
    omega
  have hs : univ.biUnion I ⊆ range (2*N) := by
    intro i hi
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hi
    have := (mem_Ico.mp hx).2
    exact mem_range.mpr (by have := hk x; have := hf x; omega)
  simpa [card_biUnion hd, I] using card_le_card hs

variable {r : R → ℤ} {c : C → ℤ}

omit [Fintype C] in
theorem Charge.on_cuts (hf : Charge A f) (hs : ∀ i x, IsSign (A i x))
    (hr : ∀ i, IsSign (r i)) (hc : ∀ x, IsSign (c x))
    (x y : C) (hne : x ≠ y)
    (h : cuts (fun i w => r i * A i w * c w) x ⊆ cuts (fun i w => r i * A i w * c w) y) :
    f x ≤ #{i | r i * A i y * c y = -1} - #{i | r i * A i x * c x = -1} := by
  classical
  have sub : ({i | r i * A i x * c x = -1} : Finset R) ⊆ ({i | r i * A i y * c y = -1} : Finset R) :=
    by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact h hi
  rw [← card_sdiff_of_subset sub]
  refine (hf.bound x y hne (c x * c y) (mulSign (hc x) (hc y))).trans (card_le_card ?_)
  intro i hi
  have hn := (mem_filter.mp hi).2
  have he : r i * A i x * c x ≠ r i * A i y * c y := by
    intro eq
    apply hn
    calc
      _ = r i * c x * (r i * A i x * c x) := by
        symm
        calc
          _ = (r i * r i) * (c x * c x) * A i x := by ac_rfl
          _ = _ := by rw [sqSign (hr i), sqSign (hc x), one_mul, one_mul]
      _ = _ := by
        rw [eq]
        calc
          _ = (r i * r i) * (c x * c y * A i y) := by ac_rfl
          _ = _ := by rw [sqSign (hr i), one_mul]
  have a := mulSign (mulSign (hr i) (hs i x)) (hc x)
  have b := mulSign (mulSign (hr i) (hs i y)) (hc y)
  have hh : r i * A i x * c x = -1 → r i * A i y * c y = -1 := fun e => h e
  simp only [mem_sdiff, mem_filter, mem_univ, true_and]
  unfold IsSign at a b
  omega

theorem Charge.nested (hf : Charge A f) (hs : ∀ i x, IsSign (A i x))
    (hr : ∀ i, IsSign (r i)) (hc : ∀ x, IsSign (c x))
    (h : ∀ x y, let s := cuts (fun i w => r i * A i w * c w)
      s x ⊆ s y ∨ s y ⊆ s x) : ∑ x, f x ≤ 2 * Fintype.card R := by
  apply interval_bound _ (fun x => #{i | r i * A i x * c x = -1})
    (fun _ => card_le_univ _) hf.cap
  intro x y hne
  rcases h x y with e | e
  · have := hf.on_cuts hs hr hc x y hne e
    omega
  have := hf.on_cuts hs hr hc y x hne.symm e
  omega

theorem Charge.four (hf : Charge A f) (hs : ∀ i x, IsSign (A i x))
    (hr : ∀ i, IsSign (r i)) (hc : ∀ x, IsSign (c x))
    (U V W : Set R)
    (h : ∀ x, let s := cuts (fun i w => r i * A i w * c w)
      s x = ∅ ∨ s x = U ∨ s x = V ∨ s x = W) : ∑ x, f x ≤ 4 * Fintype.card R := by
  classical
  let s := cuts (fun i w => r i * A i w * c w)
  let T : Finset (Set R) := {∅, U, V, W}
  let S := univ.filter fun x => f x ≠ 0
  have hcS : S.card ≤ T.card := by
    apply card_le_card_of_injOn s
    · intro x _
      simpa [T, s] using h x
    intro x hx y _ he
    by_contra hne
    have := hf.on_cuts hs hr hc x y hne (show s x ⊆ s y by rw [he])
    have eq : #{i | r i * A i y * c y = -1} = #{i | r i * A i x * c x = -1} := by
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact Set.ext_iff.mp he.symm i
    rw [eq, Nat.sub_self] at this
    exact (mem_filter.mp hx).2 (Nat.eq_zero_of_le_zero this)
  have ht : T.card ≤ 4 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  calc
    _ = ∑ x ∈ S, f x := (sum_filter_of_ne (fun _ _ h => h)).symm
    _ ≤ ∑ _x ∈ S, Fintype.card R := sum_le_sum fun x _ => hf.cap x
    _ = S.card * Fintype.card R := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hcS.trans ht)

/-- Nearest-other-column budget on a sample with no crossing triple.
Repeated positions are distinct indices and can serve as witnesses. -/
theorem Charge.total (hf : Charge A f) (hs : ∀ i x, IsSign (A i x))
    (b : R) (a : C) (hn : ∀ x y z, ¬ Cross A x y z) :
    ∑ x, f x ≤ 4 * Fintype.card R := by
  classical
  obtain ⟨r, c, hr, hc, h⟩ := normalize hs b a hn
  rcases h.classify with ⟨t, ht, hchain⟩ | ⟨x, y, z, _, _, he⟩
  · let s := cuts (fun i x => r i * A i x * c x)
    let d := fun x => if t x = s x then c x else -c x
    have hd (x) : IsSign (d x) := by
      dsimp [d]
      split
      · exact hc x
      rcases hc x with h | h <;> simp [IsSign, h]
    have eq (x) : cuts (fun i w => r i * A i w * d w) x = t x := by
      by_cases e : t x = s x
      · simp [d, e, s, cuts]
      have h' : t x = (s x)ᶜ := (ht x).resolve_left e
      ext i
      simp only [cuts, d, ite_eq_right e, Set.mem_ofPred_eq, mul_neg]
      rw [h']
      change -(r i * A i x * c x) = -1 ↔ ¬ r i * A i x * c x = -1
      rcases mulSign (mulSign (hr i) (hs i x)) (hc x) with p | p <;> omega
    refine (hf.nested hs hr hd ?_).trans (Nat.mul_le_mul_right _ (by decide))
    intro x y
    dsimp only
    rw [eq, eq]
    exact hchain x y
  exact hf.four hs hr hc _ _ _ he

end BrualdiShen.Staircase
