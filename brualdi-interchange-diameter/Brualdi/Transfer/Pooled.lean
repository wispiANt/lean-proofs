module

public import Brualdi.Transfer.Local
public import Brualdi.Transfer.Block
public import Brualdi.Transfer.Pool
public import Brualdi.Transfer.Rate
public import Brualdi.Transfer.Union
public import Brualdi.Transfer.Sign

@[expose] public section

namespace BipartiteFeedback
open Finset Brualdi.Partition

variable {r c m : ℕ}

private theorem in_bin (hc : 0 < c) (P N : Fin c → Finset (Fin r))
    (hdis : ∀ x, Disjoint (P x) (N x))
    (U : Finset (Fin r)) (hU : ∀ x, P x ⊆ U ∧ N x ⊆ U) :
    ∃ Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      Z ⊆ cycleFamily P N ∧
      (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      max ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (U.card : ℝ)))
        ((∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ))) ≤
      Z.card + (2 * imbalance P N +
        Real.sqrt ((U.card : ℝ) * (U.card - 1 : ℝ) * U.card * c)) / 2 := by
  obtain ⟨w, hw, hcap, ht⟩ := block_fractional hc P N U hU
  obtain ⟨Z, hz, hd, h⟩ := round_cycle_packing hc P N hdis U hU w hw hcap
  refine ⟨Z, hz, hd, ?_⟩
  have he : (∑ x, ((P x).card + (N x).card)) ≤ U.card * c := by
    calc
      _ ≤ ∑ _x : Fin c, U.card := by
        refine sum_le_sum fun x _ => ?_
        rw [← card_union_of_disjoint (hdis x)]
        exact card_le_card (union_subset (hU x).1 (hU x).2)
      _ = _ := by simp [mul_comm]
  have hmul : 0 ≤ (U.card : ℝ) * (U.card - 1 : ℝ) := by
    by_cases h0 : U.card = 0
    · simp [h0]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0))
  have hle := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr he) hmul)
  rw [Nat.cast_mul, ← mul_assoc] at hle
  linarith only [hle, ht, h]

/-- An integral packing with a uniform degree-sensitive bound.
The columns are retained, with no restriction on the aspect ratio. -/
theorem pooled_packing (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (hdis : ∀ x, Disjoint (P x) (N x)) :
    ∃ Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      Z ⊆ cycleFamily P N ∧
      (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      max ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (r : ℝ)))
        ((∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ))) ≤
        Z.card + (r : ℝ) * c / Real.sqrt (Real.sqrt (c : ℝ)) := by
  obtain ⟨x, hx, hz, hx'⟩ := sign_bins P N hrow hcol
  obtain ⟨m, f, hf⟩ := uniform_partition hr hc x hx hz
  let D (k : Fin m) := univ.filter fun i => f i = k
  have hd (k : Fin m) (a : Fin c) :
      Disjoint (restrictRows f k P a) (restrictRows f k N a) :=
    (hdis a).mono (filter_subset _ _) (filter_subset _ _)
  have hu (k : Fin m) (a : Fin c) :
      restrictRows f k P a ⊆ D k ∧ restrictRows f k N a ⊆ D k := by
    constructor <;> exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  choose Z hZ hdisZ hbound using fun k =>
    in_bin hc (restrictRows f k P) (restrictRows f k N) (hd k) (D k) (hu k)
  obtain ⟨U, hU, hdU, hcard⟩ := pool_cycles P N f Z hZ hdisZ
  refine ⟨U, hU, hdU, (pool_degrees hr hc P N f).trans
    ((sum_le_sum (fun k _ => hbound k)).trans ?_)⟩
  rw [hcard, Nat.cast_sum, sum_add_distrib]
  apply add_le_add le_rfl
  rw [← Finset.sum_div, sum_add_distrib]
  simp_rw [hx']
  unfold size at hf
  unfold D
  exact (div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))

end BipartiteFeedback
