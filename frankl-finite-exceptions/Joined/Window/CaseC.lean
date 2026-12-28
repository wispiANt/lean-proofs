module

public import Joined.Window.NearWidth

@[expose] public section

open Filter
open scoped Topology

namespace Window

/-- A width within relative error tending to zero of w satisfies the
long-slope alternative as soon as λθ is bounded away from zero. -/
theorem near_width_slope {s : Sequence} (hs : s.Base) {K : ℕ → ℕ} {c₁ : ℝ}
    (hPure : PureWidths s K) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3)
    (hn : Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1))
    (hRank : Stmt_21_1) {η : ℝ} (hη : 0 < η)
    (hLamTheta : ∀ᶠ i in atTop, η ≤ (s.params i).lam * (s.params i).θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ (Split.pure (s.params i) (K i)).ell * (Split.pure (s.params i) (K i)).P := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  obtain ⟨hKT, hA, hB, _⟩ := near_width_rates hs hPure hn
  have hAs := (near_width_A hs hPure hc₁' hn).1
  obtain ⟨c₀, C, _, _, hRest⟩ := hRank.2.2 c₁ hc₁
  have hEll := (hRest s K hs hPure hAs).2.1
  have hθ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hW := (Sequence.width_tendsto hs).eventually_gt_atTop 0
  refine ⟨Real.sqrt (η / 16), Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [hKT.eventually (lt_mem_nhds hhalf),
    hA.eventually (lt_mem_nhds hhalf), hB.eventually (lt_mem_nhds hhalf),
    hEll.eventually (lt_mem_nhds hhalf), hθ, hLamTheta, hW] with i hKW hα hβ hℓ hiθ hiη hiW
  change (1 / 2 : ℝ) < (K i : ℝ) / (a i).W at hKW
  change (1 / 2 : ℝ) < (b i).α / (a i).ϑ at hα
  change (1 / 2 : ℝ) < (b i).β / (a i).ϑ at hβ
  change (1 / 2 : ℝ) < (b i).ell / ((b i).α + (b i).β) at hℓ
  set v := (a i).ϑ
  set L := (a i).lam
  have hpar := width_parameters (hs.1 i).1 (hs.1 i).2.2.1
  have hv : 0 < v := hpar.2.1
  have hθp : 0 < (a i).θ := hpar.1
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (Sequence.lambda_lower hs i)
  have hWv : (a i).W * v = L := div_mul_cancel₀ _ hv.ne'
  have hVsmall : (a i).θ / 2 ≤ v := by nlinarith [hpar.2.2.1]
  have hKlarge : (a i).W / 2 ≤ K i := by linarith [(lt_div_iff₀ hiW).mp hKW]
  have hsum : v ≤ (b i).α + (b i).β := by
    linarith [(lt_div_iff₀ hv).mp hα, (lt_div_iff₀ hv).mp hβ]
  have hSpos : 0 < (b i).α + (b i).β := hv.trans_le hsum
  have hLell : v / 2 ≤ (b i).ell := by linarith [(lt_div_iff₀ hSpos).mp hℓ]
  have hEllN : 0 ≤ (b i).ell := by linarith
  have hP : 0 ≤ (b i).P := Real.sqrt_nonneg _
  have hP2 : (b i).P ^ 2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hjoint :
      η / 16 ≤ ((b i).ell * (b i).P)^2 := by
    rw [mul_pow, hP2]
    have hSq : (v / 2)^2 ≤ (b i).ell ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLell 2
    calc
      _ ≤ (L * (a i).θ) / 16 := by linarith
      _ ≤ L * v / 8 := by nlinarith
      _ = (v / 2)^2 * ((a i).W / 2) := by rw [← hWv]; ring
      _ ≤ _ := mul_le_mul hSq hKlarge (by positivity) (by positivity)
  exact (Real.sqrt_le_iff.mpr ⟨mul_nonneg hEllN hP, hjoint⟩)

theorem caseC_block {s : Sequence} (hs : s.Base) (hm : s.Maximum) (hC : CaseC s)
    (hG2 : Stmt_G2) (hRank : Stmt_21_1) {c₁ δ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hX1 : Stmt_X1 c₁ δ₀) : s.EventuallyBlock := by
  obtain ⟨K, hPure, hClose, hn⟩ := hG2 s hs (caseC_G2_condition hs hC)
  have hθ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hlog := (Real.tendsto_log_atTop.comp hC.1).eventually_ge_atTop 1
  have hratio := hC.2.eventually_ge_atTop 8
  have hLamTheta : ∀ᶠ i in atTop, 1 ≤ (s.params i).lam * (s.params i).θ := by
    filter_upwards [hθ, hlog, hratio] with i hiθ hil hiR
    change 1 ≤ Real.log (s.params i).lam at hil
    have hp : 0 < Real.log (s.params i).lam := by linarith
    have hbound := (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 (by exact hiθ.le)).2
    have hLower := (le_div_iff₀ hp).mp hiR
    linarith
  have ⟨hAs, hαβ⟩ := near_width_A hs hPure hc₁' hn
  exact hX1 s K hs hm hPure hClose hAs
    (Or.inl (near_width_slope hs hPure hc₁ hc₁' hn hRank (by norm_num) hLamTheta))
    (fun h => (h hαβ).elim)

end Window
