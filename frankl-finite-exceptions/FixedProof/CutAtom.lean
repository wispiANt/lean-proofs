module

public import FixedProof.Locate.BlockAtom
public import FixedProof.CutScales

@[expose] public section

open LastTools LastClose

namespace Last

/-- The cut-atom limit of Lemma 50 at a width supplied by Proposition 37. -/
theorem block_atom_at_cut {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ : 0 < ξ)
    {ε : ℝ} (hε : 0 < ε) : ∃ T γ : ℝ, 0 < γ ∧
    ∀ (x : Situation r) (m K : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      η ≤ γ → x.h * √(m : ℝ) ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
      |weight x.n x.d m K * (√((m : ℝ) * (1 - (m : ℝ) / x.n)) *
        sig x.toData / phi 0) - 1| ≤ ε := by
  obtain ⟨T, δ, δ0, H⟩ := Locate.block_atom hr hξ ε hε
  refine ⟨T, δ / 2, by positivity, ?_⟩
  intro x m K η hT hl hη hh cut
  have hm : x.m K = m := cut.hm.symm
  have width : |(x.m K : ℝ) / x.w - 1| ≤ δ := by
    rw [hm]
    exact (relative_width_of_cut cut).trans (by linarith only [hη])
  have small : x.h * x.P K ≤ δ := by
    change x.h * √(x.m K : ℝ) ≤ δ
    rw [hm]
    exact hh.trans (by linarith)
  simpa only [hm] using H x.toData K hT hl width small

end Last
