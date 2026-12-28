module

public import BoundProof.Bounded45.SequenceRankGaps
public import BoundProof.Bounded45.RankTail

@[expose] public section

/-! The uniform density localisation in the diverging-deficit case of §6. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology

def FamilySequence.mirrored (s : FamilySequence) (i : ℕ) : Finset (Finset ℕ) :=
  (s.F i).image co

theorem diverging_localisation {s : FamilySequence} {θ T c L ε : ℝ}
    (hθ : 0 < θ) (hL : 0 < L) (hε : 0 < ε)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : Tendsto s.d atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    ∃ J : ℕ, ∃ γ H : ℝ, 0 < γ ∧ 0 < H ∧
      ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i,
        (∀ X ∈ G, ∃ j ≤ J, s.r i * j ≤ s.n i - s.t i ∧
          GoodG γ (s.r i) (s.n i) (s.n i - s.t i) (s.n i - s.t i - s.r i * j) H X) ∧
        (((s.mirrored i) \ G).card : ℝ) ≤ ε * (s.n i).choose (s.d i) := by
  classical
  have hc₁ := divergingPopulationRatio_ge hr hlambda hd hdata hc
  have hc' : 1 + θ / 2 < c := by linarith
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨J, hJ⟩ := largeRanks_negligible (show 1 < 1 + θ / 2 by linarith) hε'
  obtain ⟨γ, hγ, hγq, hgap⟩ := common_rankGap (range (J + 1)) fun j _ => by
    obtain ⟨γ, hγ, hγq, hgap⟩ := divergingRankGaps (K := j) hθ hL hr hlambda hd hdata hc
    exact ⟨γ, hγ, hγq, hgap.mono fun _ h => h.1⟩
  obtain ⟨H, hH, hloc⟩ := boundedRanks_goodSubfamily γ (ε / 2) hγ (by linarith) hε' (J + 1)
  refine ⟨J, γ, H, hγ, hH, ?_⟩
  filter_upwards [hgap,
    hc.eventually_const_le hc', hdata, tendsto_atTop.1 hr 4] with i hgi hci hi hri
  rcases hi with ⟨htr, _, hkn, hlarge, _, _, hF, hshift, _⟩
  have ht : s.t i ≤ s.n i := by omega
  have hr₀ : 0 < s.r i := by omega
  have ht₀ : 0 < s.t i := by omega
  let E := ((Ico (J + 1) (s.d i + 1)).filter
    (fun j => s.t i + s.r i * j ≤ s.n i)).biUnion
      (fun j => rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j)
  have hE := hJ (s.n i) (s.d i) (s.r i) (s.t i) (Nat.sub_le _ _) hci
  have hFam : Fam (s.r i) (s.t i) (s.n i) (s.d i) (s.mirrored i) := fam_co ht hF hshift
  have hcover : s.mirrored i ⊆ E ∪ (range (J + 1)).biUnion
      (fun j => rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j) := by
    intro X hX
    obtain ⟨j, hj, hXj⟩ := class_exists hFam (Nat.sub_add_cancel ht) hr₀ hX
    have hjd : j ≤ s.d i := by
      rw [← hXj, ← hFam.card X hX]
      exact card_le_card sdiff_subset
    have hmem : X ∈ rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j :=
      mem_rk.mpr ⟨hFam.sub X hX, hFam.card X hX, hXj⟩
    by_cases hjJ : j ≤ J
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), hmem⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,
        mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, hmem⟩)
  obtain ⟨G, hG, hGj, hmiss⟩ :=
    hloc (s.r i) (s.t i) (s.n i) (s.n i - s.t i) (s.d i) hr₀
      (Nat.sub_add_cancel ht) ht₀ _ _ E (by simp) hgi hcover
  refine ⟨G, hG, ?_, ?_⟩
  · intro X hX
    obtain ⟨j, hj, _, hgood⟩ := hGj X hX
    exact ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj), (hgi j hj).rank_lt.le, hgood⟩
  · change (E.card : ℝ) ≤ _ at hE
    linarith

end Bounded45
