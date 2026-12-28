module

public import Joined.Leaf.Main
public import Joined.Mean.PairLeaf

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

theorem scale_ratio {s : Sequence} {K : ℕ → ℕ} {p : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K p)
    (hPT : Tendsto (fun i => (Split.pure (s.params i) (K i)).P) atTop atTop) :
    Tendsto (fun i => (p i).scale/(Split.pure (s.params i) (K i)).P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((long_scale_le hq (ε/2) (by positivity)).and
    (hPT.eventually_ge_atTop 1))
  refine ⟨n,fun i hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := hn i hi.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h₁.1 (by linarith))]
  exact lt_of_le_of_lt ((div_le_iff₀ (by linarith)).mpr h₁.2) (by linarith)

/-- The facts about one tree give what the two goals need. -/
theorem leaf_ready {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} {t : Tree D X B p k} {j : RowVertex}
    {κ K₄ v₃ η C₁ C' R β : ℝ} {z : ℕ} (ht : t.Good) (hf : ScoreFacts b B p k.C) (hz : Sizes b p)
    (hD : D.Fits z p.scale β p.coeff X.φ X.ψ) (hC : 0 ≤ k.C ∧ k.d = 24) (hj : j ∈ t.leaves)
    (hj2 : j.1.card = 2) (hrow : ∀ l ∈ j.1, RowSetting t C₁ R C' η l) (hC₁ : 1 ≤ C₁) (hR : 1 ≤ R)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hK : 0 ≤ K₄) (hδ : 0 < k.δ)
    (hδ' : k.δ < 1/20) (hv₃ : 0 < v₃ ∧ v₃ ≤ 1) (hsmall : p.scale ≤ v₃/2*b.P)
    (herr : b.P*leafError b.P p.scale ≤ η)
    (hv : ∑ x, D.mass x*((t.variance x:ℝ)-baseVariance b p)^2 ≤ (η*p.budget b/p.scale)^2) :
    LeafReady t j κ K₄ v₃ (96*(R*C₁)*(η*p.budget b)+(2000*k.δ*(C'+η)+K₄*η)*p.budget b)
      (48*(R*C₁)*(η*p.budget b)) η := by
  have hB : 1 ≤ p.budget b := hz.budget
  have hS : 0 < p.scale := by linarith [hz.scale]
  have hP : 0 < b.P := by linarith [hz.scale_le]
  have hE : 0 ≤ η*p.budget b/p.scale := by positivity
  have hcan : p.scale*(η*p.budget b/p.scale) = η*p.budget b := mul_div_cancel₀ _ hS.ne'
  have hstar : 0 ≤ b.cStar ∧ b.cStar ≤ 6 := ⟨by linarith [hz.star.1],hz.star.2⟩
  refine ⟨ht,hf,hz,hC,hj,hj2,(div_le_iff₀ hP).mpr hsmall,hv₃,herr,fun l hl => ?_,fun l hl => ?_,
    fun l hl => ?_⟩ <;> obtain ⟨r,hin,hest⟩ := (hrow l hl).row
  · have := target_average ht hf r hz.inside hin hest hC₁ hR hS hz.budget_le hD.holes_sub
      hD.repeats_sub hstar hE hv hκ hκ' hK hδ.le
    rw [hcan,hz.base] at this
    exact this
  · have := linearAt_near ht hf r hz.inside hin hC₁ hR hS hz.budget_le hD.holes_sub
      hD.repeats_sub hstar hE hv
    rw [hcan] at this
    exact (abs_le.mp this).1
  · exact square_average ht hf r hz.inside hin hest (by linarith) (hz.budget_le.trans hz.scale_le)
      hD.holes_sub hD.repeats_sub hδ'.le hη'

/-- **33.2 for one pair leaf, with the gain** (32.6, 32.7(a) and 33.2). -/
theorem pairLeafGain {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    PairLeafGain s K p := by
  intro β hβ hβ'
  obtain ⟨κ,hκ,hκ',hmain⟩ := main_pair
  refine ⟨κ,hκ,by linarith,fun H₁ C hH hC => ?_⟩
  obtain ⟨C₁,C',hC₁,hset⟩ := row_setting h
  obtain ⟨R,hR,hset⟩ := hset C β hC hβ hβ'
  refine ⟨4000*(|C'|+1),1/20,by positivity,by norm_num,le_rfl,fun δ hδ hδ' => ?_⟩
  refine ⟨0,fun Q _ hQ he => ?_⟩
  obtain ⟨v₁,C₀,K₄,M,hv₁,hC₀,hK₄,F,hF,hmain⟩ := hmain (2*C) 12 (by linarith) (by norm_num) δ hδ hδ'
  obtain ⟨C₂,hC₂,htilt⟩ := tilt_pair (2*C) 12 (by linarith) (by norm_num)
  obtain ⟨M₂,v₂,hv₂,hplain⟩ := plain_allowed
  obtain ⟨T₁,hT₁,law₁⟩ := leaf_law h H₁ C M (1/10) δ hH (by linarith) Q (by omega)
  obtain ⟨T₂,hT₂,law₂⟩ := leaf_law h H₁ C M₂ (4/10) δ hH (by linarith) Q (by omega)
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),fun η hη => ?_⟩
  obtain ⟨η₁,hη₁,hη₁',hη₂⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      η₁*(192*(R*C₁)+2*K₄+6*C₀+6*C₂+1) ≤ η := by
    have hd : 0 < 192*(R*C₁)+2*K₄+6*C₀+6*C₂+1 := by positivity
    exact ⟨min 1 (η/(192*(R*C₁)+2*K₄+6*C₀+6*C₂+1)),by positivity,min_le_left _ _,by
      rw [← le_div_iff₀ hd]; exact min_le_right _ _⟩
  obtain ⟨v₃,hv₃,b₁,b₂,b₃,b₄⟩ : ∃ v₃ : ℝ, 0 < v₃ ∧ v₃ ≤ 1 ∧ v₃ ≤ v₁ ∧ v₃ ≤ v₂ ∧ v₃ ≤ 1/768 :=
    ⟨min (1/768) (min v₁ v₂),by positivity,(min_le_left _ _).trans (by norm_num),
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
      min_le_left _ _⟩
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  have herr := leafError_tendsto hPT (scale_ratio hq hPT)
    ((long_scale_le hq 1 one_pos).mono fun i hi => by simpa using hi)
  filter_upwards [hset H₁ Q (by omega) δ hδ hδ' η₁ hη₁,
    variance_step h β H₁ C hβ hβ' hH hC δ hδ hδ' Q hQ he η₁ hη₁,sizes_eventually h,law₁ η₁ hη₁,
    law₂ η₁ hη₁,herr.eventually (gt_mem_nhds hη₁),long_scale_le hq (v₃/2) (by positivity)]
    with i hset hvar hz law₁ law₂ herr hsmall X hX D hD hs t ht j hj hj2
  have hv := hvar X hX D hD hs t ht
  have law₁ := law₁ X hX D t ht j hj hj2
  have law₂ := law₂ X hX D t ht j hj hj2
  have hsub := (ht.layout.2.1 j hj).2
  have hrow : ∀ l ∈ j.1, RowSetting t C₁ R C' η₁ l := fun l hl => hset X hX D _ hD hs t ht l (hsub hl)
  have hB : 1 ≤ (p i).budget (Split.pure (s.params i) (K i)) := hz.budget
  have hS : 0 ≤ (p i).scale := by linarith [hz.scale]
  have hP : 0 ≤ (Split.pure (s.params i) (K i)).P := by linarith [hz.scale_le]
  have ready := leaf_ready (κ := κ) (K₄ := K₄) (v₃ := v₃) ht hX hz hD ⟨by linarith,rfl⟩ hj hj2 hrow
    hC₁ hR hη₁.le hη₁' hκ.le (by linarith) hK₄ hδ hδ' ⟨hv₃,b₁⟩ hsmall.2 herr.le hv
  obtain ⟨g₁,at₁,goal₁⟩ := ready.first hη₁.le hκ.le (by linarith) hC₀.le
    (fun a q v ha ha' hq hq' hv => hF a q v ha ha' hq hq' (hv.trans b₂))
    (fun hp hv => hmain hp (hv.trans b₂)) law₁
  obtain ⟨G,hG,g₂,at₂,goal₂⟩ := ready.second hC₂.le b₄
    (fun q hq hq' a v ha ha' hv => hplain q hq hq' a v ha ha' (hv.trans b₃)) htilt law₂
  refine ⟨G,hG,g₁,g₂,at₁.mono (le_max_left _ _) hP hS,at₂.mono (le_max_right _ _) hP hS,?_,?_⟩
  all_goals
    generalize (p i).budget (Split.pure (s.params i) (K i)) = U at *
    have l₀ := mul_le_mul_of_nonneg_right hη₂ (by linarith : 0 ≤ U)
    have l₁ : (6*C₀+6*C₂+1)*η₁ ≤ (6*C₀+6*C₂+1)*η₁*U := le_mul_of_one_le_right (by positivity) hB
    have l₂ : δ*(C'+η₁)*U ≤ δ*(|C'|+1)*U := by
      gcongr
      exact le_abs_self _
    have l₃ : 0 ≤ C₀*η₁ := by positivity
    have l₄ : 0 ≤ C₂*η₁ := by positivity
    have l₅ : 0 ≤ (R*C₁)*(η₁*U) := by positivity
    have l₆ : 0 ≤ K₄*η₁*U := by positivity
    have l₇ : 0 ≤ (|C'|+1)*δ*U := by positivity
  · refine le_trans (sub_le_sub le_rfl ?_) goal₁
    linarith
  · refine le_trans (sub_le_sub le_rfl ?_) goal₂
    linarith

/-- **33.2 for one pair leaf** without the gain. -/
theorem pairLeaf {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    PairLeaf s K p := (pairLeafGain h).pairLeaf h

/-- **(33.2)**, the two mean bounds of Theorem X2, for every `δ₀`. -/
theorem mean_bounds_all (δ₀ : ℝ) : Stmt_mean_full δ₀ ∧ Stmt_mean_marked δ₀ :=
  mean_bounds_of_pairLeaf fun _ _ _ h => pairLeaf h

/-- **(33.2) with the gain** for the uniform designs. -/
theorem gain_inequality {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    GainInequality s K p fun _ _ => 0 := gain_inequality_of_pairLeaf h (pairLeafGain h)

end WindowMean
