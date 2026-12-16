module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Sample independent labels by summing over the next label. For a shuffle,
a transposition makes all labels outside the exposed set interchangeable. -/

noncomputable section
namespace Duchi
open Finset Equiv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unnormalized independent sampling. -/
def iid : ℕ → (List ι → ℝ) → ℝ
  | 0, f => f []
  | m+1, f => ∑ i, iid m (fun l => f (i :: l))

/-- Uniform sampling without replacement by shuffling a fixed list of distinct labels. -/
def shuffle (l : List ι) (f : List ι → ℝ) := ∑ σ : Perm ι, f (l.map σ)

def comparison (l : List ι) (f : List ι → ℝ) :=
  (Fintype.card ι : ℝ)^l.length * shuffle l f ≤
    (Fintype.card (Perm ι) : ℝ) * iid l.length f


lemma nextLabel (s : Finset ι) (a : ι) (_ha : a ∉ s)
    (f : Perm ι → ι → ℝ)
    (hf : ∀ (σ : Perm ι) (i : ι), i ∉ s → ∀ j, f (σ * swap a i) j = f σ j) :
    (∑ σ : Perm ι, ∑ j, f σ j) =
    (∑ i ∈ s, ∑ σ : Perm ι, f σ (σ i)) +
      ((Fintype.card ι : ℝ) - s.card) * ∑ σ : Perm ι, f σ (σ a) := by
  have he (i : ι) (hi : i ∉ s) :
      (∑ σ : Perm ι, f σ (σ i)) = ∑ σ : Perm ι, f σ (σ a) := by
    refine Fintype.sum_equiv (Equiv.mulRight (swap a i)) _ _ fun σ => ?_
    change _ = f (σ * swap a i) (σ (swap a i a))
    rw [hf σ i hi, swap_apply_left]
  calc
    _ = ∑ σ : Perm ι, ∑ i, f σ (σ i) := by
      exact sum_congr rfl fun σ _ => (Equiv.sum_comp σ (f σ)).symm
    _ = _ := by
      rw [sum_comm, ← sum_add_sum_compl s]
      congr 1
      rw [sum_congr (s₁ := sᶜ) rfl (fun i hi => he i (mem_compl.mp hi)),
        sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ s)]

def partialSum (f : List ι → ℝ) (m : ℕ) (l : List ι) :=
  ∑ σ : Perm ι, iid m (fun r => f (l.map σ ++ r))

lemma extend (f : List ι → ℝ) (m : ℕ) (l : List ι) (s : Finset ι)
    (a : ι) (ha : a ∉ s) (hl : ∀ i ∈ l, i ∈ s) :
    partialSum f (m+1) l =
    (∑ i ∈ s, partialSum f m (l ++ [i])) +
      ((Fintype.card ι : ℝ) - s.card) * partialSum f m (l ++ [a]) := by
  simp only [partialSum, iid, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.singleton_append]
  apply nextLabel s a ha
  intro σ i hi j
  have h : l.map (σ * swap a i) = l.map σ := by
    apply List.map_congr_left
    intro x hx
    change σ (swap a i x) = _
    rw [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (hl x hx) ha)
      (ne_of_mem_of_not_mem (hl x hx) hi)]
  rw [h]

lemma start (f : List ι → ℝ) (m : ℕ) :
    (Fintype.card (Perm ι) : ℝ) * iid m f = partialSum f m [] := by
  simp [partialSum]

lemma finish (f : List ι → ℝ) (l : List ι) :
    partialSum f 0 l = shuffle l f := by simp [partialSum, iid, shuffle]

end Duchi
