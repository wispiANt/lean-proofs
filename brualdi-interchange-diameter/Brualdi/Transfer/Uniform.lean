module

public import Brualdi.Transfer.Pooled
public import Brualdi.Transfer.Path
public import Brualdi.Transfer.Trans
public import Brualdi.Transfer.Agree

@[expose] public section

namespace BipartiteFeedback
open Finset

variable {r c : ℕ}

private theorem columns_bound (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ n, SwitchPath A B n ∧
      (n : ℝ) ≤ (r : ℝ)*c/4 -
        max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
            ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) +
        (r : ℝ)*c / Real.sqrt (Real.sqrt (c : ℝ)) := by
  obtain ⟨hrow,hcol⟩ := h.balance
  have hd (x) : Disjoint (plus A B x) (plus B A x) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact Bool.noConfusion ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.2)
  obtain ⟨Z, hz, hdZ, hb⟩ := pooled_packing hr hc _ _ hrow hcol hd
  obtain ⟨n, hn, hcost⟩ := switch_from_packing hr hc A B h Z hz hdZ
  refine ⟨n, hn, ?_⟩
  have hcost' : 2 * ((n : ℝ) + Z.card) ≤ (differences A B).card := by exact_mod_cast hcost
  rw [← agreement_identity hr hc A B h]
  linarith only [hb, hcost']

/-- A uniform interchange bound with an explicit error valid for every
aspect ratio, even if the smaller dimension is fixed. -/
theorem uniform_interchange (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ n, SwitchPath A B n ∧ (∀ j, SwitchPath A B j → n ≤ j) ∧
      (n : ℝ) ≤ (r : ℝ)*c/4 -
        max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
            ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) +
        (r : ℝ)*c / Real.sqrt (Real.sqrt (max r c : ℝ)) := by
  obtain ⟨n, hn, hmin, _⟩ := interchange_bound hr hc A B h
  refine ⟨n, hn, hmin, ?_⟩
  rcases le_total r c with hrc | hcr
  · obtain ⟨j, hj, hle⟩ := columns_bound hr hc A B h
    rw [max_eq_right (by exact_mod_cast hrc : (r : ℝ) ≤ c)]
    exact (Nat.cast_le.mpr (hmin _ hj)).trans hle
  · obtain ⟨j, hj, hle⟩ := columns_bound hc hr _ _ (transpose_margins h)
    rw [max_eq_left (by exact_mod_cast hcr : (c : ℝ) ≤ r)]
    apply (Nat.cast_le.mpr (hmin _ (transpose_path hj))).trans
    rw [mul_comm (r : ℝ) (c : ℝ), max_comm]
    exact hle

end BipartiteFeedback
