module

public import FixedProof.Locate.Loc4
public import FixedProof.Locate.Asymptotic

@[expose] public section

/-!
# Theorem 56, core, with the hypotheses of the paper only: `t^64 ≤ w` follows from `t^ξ ≤ log(2w)` for large `t`
-/

open Filter

namespace Locate

/-- **Theorem 56, core**, with only the hypotheses of the paper. -/
theorem location {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
      T₀ ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F → (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      |E x.d (Last.ind F) - (1 / 2 - LastTools.phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x))| ≤ C / √x.w ∧
      E x.d (Last.ind (nb F)) - E x.d (Last.ind F) ≤ C / √x.w ∧
      ∀ y, |dir x.d (Last.ind F) y| ≤ C / √x.w := by
  obtain ⟨C, T₁, C0, H⟩ := location_core hr hξ0 hξ1
  obtain ⟨T₂, T20, H2⟩ := pow64_of_log hξ0
  refine ⟨C, max T₁ T₂, C0, fun x K F hT hl hm hs hf hsh hB => H x K F ((le_max_left _ _).trans hT) hl ?_ hm hs hf hsh hB⟩
  have hw : 0 < x.w := LastClose.data_w_pos x
  exact H2 _ _ ((le_max_right _ _).trans hT) hw hl

end Locate
