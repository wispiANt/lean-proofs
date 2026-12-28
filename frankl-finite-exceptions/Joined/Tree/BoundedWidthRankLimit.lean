module

public import Joined.Tree.PureRejectionTail

@[expose] public section

open Filter Finset Window WindowRanks
open scoped Topology BigOperators

namespace WindowTree

/-- The actual pure rejection estimate gives the starting k⁻¹ bound
for every fixed-rank limit in the bounded-width case. -/
theorem bounded_width_rank_limit (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ Stmt_22_4 c₁ δ₀ ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
        let v i := Split.pure (s.params i) (K i)
        let w := ShortWidth s δ₀ K
        ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
          ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
            ∀ᶠ i in atTop, (v i).reject (s.family i) k ≤ C/(k : ℝ) := by
  obtain ⟨δ₀,hδ,h22,htail⟩ := pure_rejection_tail c₁ hc₁
  refine ⟨δ₀,hδ,h22,?_⟩
  intro s K hset v w B hB hw
  have hH : Tendsto (fun i => (v i).H) atTop (𝓝 0) :=
    (short_width_scales hset.1 hset.2.2.1 hc₁ hset.2.2.2.2.1 rank_ratios).1
  obtain ⟨ρ,C,hρ,hC,hTail⟩ := htail 3 (by decide)
  refine ⟨C*(B^3+2),by positivity,?_⟩
  intro k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have htol : 0 < min (ρ/k) (1/B^2) := lt_min (by positivity) (by positivity)
  have he := hH.eventually (gt_mem_nhds htol)
  filter_upwards [hTail s K hset,hw,he,eventual_clipped_rank_window c₁ δ₀ hc₁ s K hset] with
    i ht hw' he ⟨_,_,hHi,_⟩
  have hwin : (k : ℝ) ≤ ρ/(v i).H := by
    apply (le_div_iff₀ hHi).mpr
    have hh := (lt_div_iff₀ hk').mp (he.trans_le (min_le_left _ _))
    linarith only [hh]
  have hw₀ : 0 ≤ w i := (show 0 ≤ (1 : ℝ) by norm_num).trans (shortWidth_pos s hδ.1.le K i)
  have h₁ : (w i/(k : ℝ))^3 ≤ B^3/(k : ℝ) := by
    rw [div_pow]
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₃ : (k : ℝ) ≤ (k : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hk₁ (show (1 : ℕ) ≤ 3 by decide)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw₀ hw' 3) (by positivity)).trans
      (div_le_div_of_nonneg_left (pow_nonneg (by linarith : 0 ≤ B) 3) hk' hk₃)
  have h₂ : (v i).H*(w i)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀ hw' 2) hHi.le).trans
      (by have hh := (lt_div_iff₀ (show 0 < B^2 by positivity)).mp (he.trans_le (min_le_right _ _)); exact hh.le)
  refine (ht k hk hwin).trans ?_
  calc
    _ ≤ C*(B^3/k+2/(k : ℝ)) := mul_le_mul_of_nonneg_left
      (add_le_add h₁ (div_le_div_of_nonneg_right (by linarith only [h₂]) hk'.le)) (by linarith)
    _ = _ := by ring

end WindowTree
