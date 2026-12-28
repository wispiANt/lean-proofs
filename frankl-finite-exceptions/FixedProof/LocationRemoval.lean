module

public import FixedProof.ClipLoss
public import FixedProof.LocationNormalize
public import FixedProof.ThirdScales
public import FixedProof.ModifiedRemoval

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1000000 in
/-- Lemma 62(c)'s loss bound for the modified test on the full slice,
with a single threshold for all sufficiently good cuts. -/
theorem removed_mass_of_location {r : ℕ} (hr : 3 ≤ r) {ξ δ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hδ : 0 < δ) :
    ∃ C T γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K L : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
      Cut r x.n x.t x.u x.d m K x.h η x.F →
      let a := Locate.dir x.d (ind x.F)
      let c := normalizedScore m a
      ∃ cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1,
        let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F x.shifted cross
        Locate.E x.d (fun X => by classical
          let j : ℤ := ((X ∩ inside x.n m).card : ℤ) - K
          exact if X ∈ x.F ∧ ¬ f.acc j X then 1 else 0) ≤ C / x.w := by
  obtain ⟨C, T₁, C0, tail⟩ := Locate.clipping_loss_bound hr hξ0 hξ1 (κ := δ / 4) (by positivity)
  obtain ⟨_, T₂, γ, _, γ0, norm⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨T₃, small⟩ := range_three_scales hr hξ0 (ε := δ / 2) (by positivity)
  refine ⟨C, max T₁ (max T₂ T₃), γ, C0, γ0, ?_⟩
  intro x K₀ m K L η ht hl hw hn hη cut a c
  have t₁ : T₁ ≤ (x.t : ℝ) := (le_max_left _ _).trans ht
  have t₂ : T₂ ≤ (x.t : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have t₃ : T₃ ≤ (x.t : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  obtain ⟨scale, _, _, _, cross, _⟩ := norm x K₀ m K η t₂ hl hw hn hη cut
  refine ⟨cross, ?_⟩
  have card : (block x.n x.d (x.m K₀) K₀).card ≤ x.F.card :=
    x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl hn)
  have total : ∑ y, a y = 0 := by
    unfold a Locate.dir
    rw [← sum_div, Locate.sum_cen _ x.n_pos, zero_div]
  have off := (cut_offset_correction cut).2
  have tp : (x.t : ℝ) ≤ δ * √(m : ℝ) / 2 := by
    have p := (small x.toData t₃ hl cut).1
    rw [div_le_iff₀ (Real.sqrt_pos.mpr cut.m0')] at p
    linarith only [p]
  exact (modified_removal_of_tail (L := L) cut x.shifted total hδ tp cross off scale.1).trans
    (tail x.toData K₀ x.F t₁ hl hw x.largest.1 x.largest.2.1 x.shifted card)

end Last
