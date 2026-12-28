module

public import BoundProof.Bounded45.FixedExceptions
public import BoundProof.Bounded45.SequenceLocalisation

@[expose] public section

/-! The uniform density localisation in the fixed-deficit case of §6. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

theorem fixed_localisation {s : FamilySequence} {θ T c L ε : ℝ} {d : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hε : 0 < ε)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : ∀ᶠ i in atTop, s.d i = d) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    ∃ γ H : ℝ, 0 < γ ∧ 0 < H ∧
      ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i,
        (∀ X ∈ G, ∃ j ≤ d, s.r i * j ≤ s.n i - s.t i ∧
          GoodG γ (s.r i) (s.n i) (s.n i - s.t i) (s.n i - s.t i - s.r i * j) H X) ∧
        (((s.mirrored i) \ G).card : ℝ) ≤ ε * (s.n i).choose (s.d i) := by
  classical
  let J := (range d).filter fun j : ℕ => c * (j + L) < d
  let E := (range d).filter fun j : ℕ => (d : ℝ) ≤ c * (j + L)
  have hcap := fixedCapacity hc₁ hr hlambda hdata hc hd
  have hcd : 0 < c * L := mul_pos (by linarith) hL
  have hdp : (0 : ℝ) < d := by linarith
  have hdp' : 0 < d := by exact_mod_cast hdp
  have hε₀ : 0 < ε / 2 := by positivity
  have hdε : 0 < ε / 2 / (d : ℝ) := by positivity
  obtain ⟨γ, hγ, hγq, hgap⟩ := common_rankGap J fun j hj => by
    obtain ⟨γ, hγ, hγq, hg⟩ :=
      fixedRankGaps hc₁ hL (mem_filter.mp hj).2 hr hlambda hdata hc hd
    exact ⟨γ, hγ, hγq, hg.mono fun _ hi => hi.1⟩
  obtain ⟨H, hH, hloc⟩ := boundedRanks_goodSubfamily γ (ε / 2) hγ (by linarith) hε₀ d
  have hE : ∀ᶠ i in atTop, ∀ j ∈ E, s.n i < s.blockSize j i ∨
      ((rk (s.n i) (s.d i) (s.n i - s.blockSize j i) j).card : ℝ) ≤
        ε / 2 / (d : ℝ) * (s.n i).choose (s.d i) := by
    rw [Finset.eventually_all]
    intro j hj
    obtain ⟨hJ, hcap⟩ := mem_filter.mp hj
    exact fixed_exceptional_rank hdε hdp' (mem_range.mp hJ) hcap hr hlambda hdata hc hd
  refine ⟨γ, H, hγ, hH, ?_⟩
  filter_upwards [hgap, hE, hd, hdata, tendsto_atTop.1 hr 4] with i hgi hEi hdi hi hri
  rcases hi with ⟨htr, hnd, hkn, hlarge, _, _, hF, hshift, _⟩
  have ht : s.t i ≤ s.n i := by omega
  have hr₀ : 0 < s.r i := by omega
  have ht₀ : 0 < s.t i := by omega
  let Q := E.filter (fun j => s.blockSize j i ≤ s.n i)
  let Bad := Q.biUnion (fun j => rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j)
  have hFam : Fam (s.r i) (s.t i) (s.n i) (s.d i) (s.mirrored i) := fam_co ht hF hshift
  have hcover : s.mirrored i ⊆ Bad ∪ J.biUnion
      (fun j => rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j) := by
    intro X hX
    obtain ⟨j, hj, hXj⟩ := class_exists hFam (Nat.sub_add_cancel ht) hr₀ hX
    have hjd : j ≤ d := by
      rw [← hXj, ← hdi, ← hFam.card X hX]
      exact card_le_card sdiff_subset
    have hlt : j < d := by
      by_contra! h
      have he : j = s.d i := by omega
      rw [he] at hj
      omega
    have hmem : X ∈ rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j :=
      mem_rk.mpr ⟨hFam.sub X hX, hFam.card X hX, hXj⟩
    by_cases hjJ : c * (j + L) < d
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hlt, hjJ⟩, hmem⟩)
    · have hQ : j ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt, le_of_not_gt hjJ⟩,
        by unfold FamilySequence.blockSize; omega⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨j, hQ, hmem⟩)
  have hBad : (Bad.card : ℝ) ≤ ε / 2 * (s.n i).choose (s.d i) := by
    have hcard : (Bad.card : ℝ) ≤
        ∑ j ∈ Q, ((rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := Q) (t := fun j =>
        rk (s.n i) (s.d i) (s.n i - s.t i - s.r i * j) j))
    refine hcard.trans ((sum_le_sum (g := fun _ => ε / 2 / (d : ℝ) * (s.n i).choose (s.d i)) (fun j hj => ?_)).trans ?_)
    · obtain ⟨hjE, hjQ⟩ := mem_filter.mp hj
      have h := (hEi j hjE).resolve_left (not_lt_of_ge hjQ)
      simpa only [FamilySequence.blockSize, Nat.sub_sub] using h
    · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hQ : (Q.card : ℝ) ≤ d := by
        exact_mod_cast (card_le_card ((filter_subset _ _).trans (filter_subset _ _)
          : Q ⊆ range d)).trans_eq (card_range d)
      calc
        _ ≤ (d : ℝ) * (ε / 2 / (d : ℝ)) := mul_le_mul_of_nonneg_right hQ hdε.le
        _ = _ := mul_div_cancel₀ _ hdp.ne'
  obtain ⟨G, hG, hGj, hmiss⟩ :=
    hloc (s.r i) (s.t i) (s.n i) (s.n i - s.t i) (s.d i) hr₀
      (Nat.sub_add_cancel ht) ht₀ J _ Bad (by exact (card_filter_le (range d) _).trans_eq (card_range d)) hgi hcover
  refine ⟨G, hG, ?_, by linarith⟩
  intro X hX
  obtain ⟨j, hj, _, hgood⟩ := hGj X hX
  exact ⟨j, (mem_range.mp (mem_filter.mp hj).1).le, (hgi j hj).rank_lt.le, hgood⟩

end Bounded45
