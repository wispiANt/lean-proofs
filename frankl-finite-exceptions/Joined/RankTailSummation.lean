module

public import Joined.DenseNegativeBand
public import Joined.RankWindowTheorem

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

private theorem boundarySetting_subseq {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ}
    {φ : ℕ → ℕ} (h : BoundarySetting s K c₁) (hφ : StrictMono φ) :
    BoundarySetting (s.subseq φ) (K ∘ φ) c₁ := by
  obtain ⟨hb, hr, ht, hw, ⟨hK, hg, hl, ha⟩, hc⟩ := h
  have hp := hφ.tendsto_atTop
  refine ⟨hp.eventually hb, hr.comp hp, ht.comp hp, hp.eventually hw, ?_, ?_⟩
  · refine ⟨hK.comp hp, hp.eventually hg, hl.comp hp, ?_⟩
    rcases ha with ha | ⟨⟨⟨C, hC, HC⟩, ⟨D, hD, HD⟩⟩, ⟨E, hE, HE⟩⟩
    · exact Or.inl (ha.comp hp)
    · exact Or.inr ⟨⟨⟨C, hC, hp.eventually HC⟩, ⟨D, hD, hp.eventually HD⟩⟩, ⟨E, hE, hp.eventually HE⟩⟩
  · intro ε hε
    exact hp.eventually (hc ε hε)

private theorem littleO_subseq {f g : ℕ → ℝ} {φ : ℕ → ℕ} (h : LittleO f g)
    (hφ : StrictMono φ) : LittleO (f ∘ φ) (g ∘ φ) :=
  fun ε hε => hφ.tendsto_atTop.eventually (h ε hε)

set_option maxHeartbeats 1000000 in
/-- Section 22.3(4) with its inclusive comparison interval and
separate geometric remainder. Relative closeness gives the dense
negative rank when the scaled drift tends to infinity. -/
theorem rank_tail_summation (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_22_3d c₁ := by
  intro c hc
  refine ⟨1, c / 16, by norm_num, by positivity, ?_⟩
  intro s K b h hb v
  let good (i : ℕ) := let a := s.params i
    let w := v i
    let J := min w.g (a.r * K i / 10)
    ∀ L : ℕ, b i < L → L ≤ J →
      (∀ j : ℕ, L ≤ j → w.p (s.family i) j ≤ Real.exp (-(c * a.r))) →
      w.upper (s.family i) (L - 1) ≤
        Real.exp (-((c / 16) * a.r)) * w.lowerMissing (s.family i) ((L - b i - 1) / (a.r - 1))
  have hg : ∀ᶠ i in atTop, good i := by
    by_contra H
    have HF : ∃ᶠ i in atTop, ¬ good i := by simpa only [Filter.Frequently, not_not] using H
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop HF
    let s₀ := s.subseq φ
    let K₀ := K ∘ φ
    let b₀ := b ∘ φ
    have h₀ := boundarySetting_subseq h hφ
    have hb₀ : LittleO (fun i => (b₀ i : ℝ)) (fun i => (s₀.params i).r) := littleO_subseq hb hφ
    let x (i : ℕ) := (v (φ i)).ell * (v (φ i)).P
    have hEq (i : ℕ) : ((K (φ i) : ℕ) : ℝ) * (v (φ i)).ell^2 = (x i)^2 := by
      unfold x
      rw [mul_pow, show (v (φ i)).P^2 = (K (φ i) : ℝ) from Real.sq_sqrt (by positivity), mul_comm]
    by_cases HB : ∃ B : ℝ, ∃ᶠ i in atTop, x i ≤ B
    · obtain ⟨B, hB⟩ := HB
      obtain ⟨ψ, hψ, hBx⟩ := extraction_of_frequently_atTop hB
      have hBd : ∀ᶠ i in atTop,
          (K₀ (ψ i) : ℝ) * (v (φ (ψ i))).ell^2 ≤ (|B|)^2 := by
        have hnon := (hφ.comp hψ).tendsto_atTop.eventually
          (shifted_ell_small c₁ hc₁ s K b h hb 1 (by norm_num))
        filter_upwards [hnon] with i HH
        change (K (φ (ψ i)) : ℝ) * (v (φ (ψ i))).ell^2 ≤ (|B|)^2
        rw [hEq]
        have h₁ : 0 ≤ x (ψ i) := mul_nonneg HH.1 (Real.sqrt_nonneg _)
        exact pow_le_pow_left₀ h₁ ((hBx i).trans (le_abs_self _)) 2
      have ht := rank_tail_comparison_regimes c₁ c hc₁ hc (s₀.subseq ψ) (K₀ ∘ ψ) (b₀ ∘ ψ)
        (boundarySetting_subseq h₀ hψ) (littleO_subseq hb₀ hψ) (Or.inl ⟨_, hBd⟩)
      have ht' : ∀ᶠ i in atTop, good (φ (ψ i)) := by
        simpa only [good, v, s₀, K₀, b₀, Sequence.subseq, Function.comp_apply, div_mul_eq_mul_div] using ht
      obtain ⟨i, Hi⟩ := ht'.exists
      exact hbad (ψ i) Hi
    · have hstrong : Tendsto x atTop atTop := by
        apply tendsto_atTop.mpr
        intro B
        have hh : ¬ ∃ᶠ i in atTop, x i ≤ B := fun h => HB ⟨B, h⟩
        have hh' : ∀ᶠ i in atTop, B < x i := by
          simpa only [Filter.Frequently, not_not, not_le] using hh
        exact hh'.mono fun _ hi => hi.le
      have law := strong_drift_dense_negative_rank c₁ hc₁ s₀ K₀ b₀ h₀ hb₀ hstrong
      have ht := rank_tail_comparison_regimes c₁ c hc₁ hc s₀ K₀ b₀ h₀ hb₀
        (Or.inr ⟨hstrong, law⟩)
      have ht' : ∀ᶠ i in atTop, good (φ i) := by
        simpa only [good, v, s₀, K₀, b₀, Sequence.subseq, Function.comp_apply, div_mul_eq_mul_div] using ht
      obtain ⟨i, Hi⟩ := ht'.exists
      exact hbad i Hi
  filter_upwards [hg, rank_tail_geometric_remainder c₁ hc₁ s K b h hb] with i H HD
  exact ⟨by simpa only [one_mul] using H, HD⟩

end WindowRanks
