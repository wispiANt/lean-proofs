module

public import Chord.ChordBenchmark
public import Chord.TiltBinomial
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open Set

namespace Chord

theorem candidate_zero_formula {d : ℕ} {c l : ℝ} :
    candidate d c l 0 = (1-c*l/d)^d := by
  simp [candidate,binCDF]

theorem V_pos_of_deficit_lt_dim {d : ℕ} {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (hx : c*l < d) : 0 < V d c l := by
  have hd : (0 : ℝ) < d := (mul_pos (zero_lt_one.trans_le hc) hl).trans hx
  have h₁ : 0 < candidate d c l 0 := by
    rw [candidate_zero_formula]
    exact pow_pos (sub_pos.mpr ((div_lt_one hd).mpr hx)) _
  exact h₁.trans_le (le_csSup (feasible_bounded hc hl)
    (mem_insert_of_mem _ ⟨0, by simpa using hx.le,rfl⟩))

theorem exists_maximizing_candidate {d : ℕ} {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (hV : 0 < V d c l) :
    ∃ k : ℕ, k < d ∧ c*(k+l) < d ∧ candidate d c l k = V d c l := by
  let S := {k : ℕ | c*((k : ℝ)+l) ≤ d}
  have hS : S ⊆ Iio d := by
    intro k hk
    change c*((k : ℝ)+l) ≤ d at hk
    have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (k : ℝ)+l by positivity)
    have h : (k : ℝ) < d := by linarith only [hl,hmul,hk]
    exact Nat.cast_lt.mp h
  have hfin := ((finite_Iio d).subset hS).image (candidate d c l)
  have hin := hfin.insert 0
  have hmem : V d c l ∈ insert 0 (candidate d c l '' S) :=
    Set.Nonempty.csSup_mem ⟨0,mem_insert _ _⟩ hin
  rcases hmem with h0 | ⟨k,hk,he⟩
  · exact (hV.ne' h0).elim
  have hkd : k < d := hS hk
  refine ⟨k,hkd,?_,he⟩
  change c*((k : ℝ)+l) ≤ d at hk
  exact hk.lt_of_ne (fun h => by
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have he₀ : candidate d c l k = 0 := by
      unfold candidate
      rw [h,div_self hd.ne',binCDF_at_one hkd]
    exact hV.ne' (he.symm.trans he₀))

end Chord
