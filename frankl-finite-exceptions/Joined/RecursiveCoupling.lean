module

public import Joined.BridgeBlockEndpoints
public import Joined.BridgeBlockProbability
public import Joined.BridgeExactCoupling
public import Joined.SparseMatchedCoupling

@[expose] public section

/-! Proposition 3.2 with the original joint-law interface and a single
absolute constant for both the deviation and failure probability. -/

open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

private theorem bridgeError_measurable (M : ℕ) (a : ℝ) (j : ℕ) :
    Measurable (fun p : Finset (Fin M) × Vec M => bridgeError a p.1 p.2 j) := by
  simp_rw [bridgeError_eq_inner]
  have hcnt : Measurable (fun p : Finset (Fin M) × Vec M => (countPrefix p.1 j : ℝ)) :=
    (Measurable.of_discrete (f := fun X : Finset (Fin M) => (countPrefix X j : ℝ))).comp measurable_fst
  have hg : Measurable (fun p : Finset (Fin M) × Vec M => inner ℝ (prefixVec M j) p.2) :=
    ((innerSL ℝ (prefixVec M j)).continuous.measurable).comp measurable_snd
  exact (hcnt.sub_const _).sub (hg.const_mul _)

private theorem bridge_raw_zero (M k : ℕ) (hM : 1 ≤ M) (w : ℕ → ℝ) :
    let g := bridgeGaussianVector M hM w
    bridgeError ((k:ℝ)/M) (cset M hM k g) g 0 = 0 := by
  intro g
  exact (bridge_raw_root_error M k 0 hM (Nat.zero_le _) w).trans (by
    simp [bridgeLocalDeviation,cnt_zero,gsum_zero])

private theorem bridge_short_root (M r k : ℕ) (hM : 1 ≤ M) (hr : 0 < r)
    (hMr : M < r) (hk : k ≤ M) (a : ℝ) (ha : a = (k:ℝ)/M)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ha₂ : a ≤ 2/(r:ℝ))
    (D x : ℝ) (hD : 20 ≤ D) (hx : 1 ≤ x) :
    Measure.infinitePi gams {w | ∃ j ≤ M,
      let g := bridgeGaussianVector M hM w
      D*(x+bridgeEdgeLog M r j) < |bridgeError a (cset M hM k g) g j|} ≤
        ENNReal.ofReal (2*Real.exp (-x)) := by
  let p := Real.sqrt (2*x)
  let σ := Real.sqrt (a*(1-a))
  let G := {g : Vec M | ∃ j ≤ M, 2*Real.sqrt (M:ℝ)*p ≤ |bridgeBlockGaussian g 0 M j|}
  have hG : MeasurableSet G := bridge_block_gaussian_event_measurable M 0 M p
  have htail : Measure.infinitePi gams ((bridgeGaussianVector M hM) ⁻¹' G) ≤
      ENNReal.ofReal (2*Real.exp (-x)) := by
    rw [← Measure.map_apply (bridgeGaussianVector_law M hM).measurable hG,
      (bridgeGaussianVector_law M hM).map_eq]
    have hp : 0 < p := Real.sqrt_pos.mpr (by linarith)
    have h := bridge_gaussian_block_max M 0 M (by omega) (by omega) p hp
    have he : -(p^2/2) = -x := by dsimp [p]; rw [Real.sq_sqrt (by linarith)]; ring
    simpa only [he] using h
  refine (measure_mono ?_).trans htail
  intro w hw
  obtain ⟨j,hj,hbad⟩ := hw
  by_contra hn
  have hg : |bridgeBlockGaussian (bridgeGaussianVector M hM w) 0 M j| ≤
      2*Real.sqrt (M:ℝ)*p := le_of_not_gt fun h => hn ⟨j,hj,h.le⟩
  have hσl : σ*Real.sqrt (M:ℝ) ≤ 2 := bridge_sigma_length_bound r M hr (by omega) a ha₀ ha₁ ha₂
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hMt : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hka : (k:ℝ) = a*M := by rw [ha,div_mul_cancel₀ _ hMt.ne']
  have hkr : (k:ℝ) ≤ 2 := by
    calc
      _ = a*M := hka
      _ ≤ (2/(r:ℝ))*r := mul_le_mul ha₂ (by exact_mod_cast hMr.le) (by positivity) (by positivity)
      _ = _ := div_mul_cancel₀ _ hr'.ne'
  have hp : p ≤ 2*x := by
    apply (le_abs_self _).trans
    apply abs_le_of_sq_le_sq _ (by linarith)
    dsimp [p]
    rw [Real.sq_sqrt (by linarith)]
    nlinarith only [hx,mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hx)]
  have hraw := bridge_raw_root_error M k j hM hj w
  have hterm := bridge_terminal_error σ M 0 k j (Real.sqrt M*w 0) w (by omega) hk hj
  let B : BridgeTraceEntry := ⟨⟨0,M,j⟩,k,Real.sqrt M*w 0⟩
  have hB : B ∈ bridgeTrace r B w := by
    rw [bridgeTrace,dite_eq_right (show ¬(2*r ≤ B.node.length ∧ 2 ≤ B.node.length) by
      change ¬(2*r ≤ M ∧ 2 ≤ M)
      omega)]
    simp
  have he := bridge_trace_terminal_gaussian r M k j hM w B hB (show 0 < B.node.length from by change 0 < M; omega) j hj
  change gsum M 0 (Real.sqrt M*w 0) j w - (j:ℝ)*((Real.sqrt M*w 0)/M) =
    bridgeBlockGaussian (bridgeGaussianVector M hM w) 0 M j at he
  rw [he,abs_mul,abs_of_nonneg hσ] at hterm
  have hG' : σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) 0 M j| ≤ 8*x := by
    have h := mul_le_mul_of_nonneg_left hg hσ
    have h' := mul_le_mul_of_nonneg_right hσl (show 0 ≤ p from Real.sqrt_nonneg _)
    nlinarith only [h,h',hp]
  have hLj : 0 ≤ bridgeEdgeLog M r j := Real.log_nonneg
    (le_trans (by norm_num) (le_add_of_nonneg_right (by positivity)))
  have hcap : (k:ℝ)+σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) 0 M j| ≤
      D*(x+bridgeEdgeLog M r j) := by
    have h := mul_le_mul hD (show x ≤ x+bridgeEdgeLog M r j by linarith) (by linarith)
      (by linarith : 0 ≤ D)
    linarith only [hG',hkr,h,hx]
  apply (not_lt_of_ge ((hterm.trans hcap)))
  simpa only [ha,hraw,σ] using hbad

private theorem bridge_long_root (M r k : ℕ) (hM : 1 ≤ M) (hr : 0 < r)
    (hrM : r ≤ M) (hk : k ≤ M) (a : ℝ) (ha : a = (k:ℝ)/M)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1/4) (ha₂ : a ≤ 2/(r:ℝ))
    (C x : ℝ) (hC : 0 ≤ C) (hx : 1 ≤ x)
    (hsplit : ∀ (E : BridgeTraceEntry) (w : ℕ → ℝ), 2 ≤ E.node.length → E.count ≤ E.node.length →
      |E.splitError (Real.sqrt (a*(1-a))) w| ≤ C*(1+(w E.node.midpoint)^2+(E.countError a)^2)) :
    Measure.infinitePi gams {w | ∃ j ≤ M,
      let g := bridgeGaussianVector M hM w
      20000*(C+2)*(x+bridgeEdgeLog M r j) < |bridgeError a (cset M hM k g) g j|} ≤
        ENNReal.ofReal (8*Real.exp (-x)) := by
  let L := bridgeBlockLengths r M
  let d (i : ℕ) := (L.take i).sum
  let A (i : ℕ) := {w : ℕ → ℝ | ∃ j : ℕ, d i < j ∧ j ≤ d (i+1) ∧
      let g := bridgeGaussianVector M hM w
      10000*(C+2)*(x+bridgeEdgeLog M r (d (i+1))) < |bridgeError a (cset M hM k g) g j|}
  have ht (i : ℕ) (hi : i < L.length) :
      Measure.infinitePi gams (A i) ≤ ENNReal.ofReal (4*Real.exp (-x)*
        (1/(2+(min (d (i+1)) (M-d (i+1)):ℕ)/(r:ℝ))^2)) := by
    obtain ⟨⟨hl₀,hl₁,hend,hβ⟩,hleaf⟩ := bridge_block_endpoint r M i hr hrM hi
    change d i+L.getD i 0 = d (i+1) at hend
    have h := bridge_block_probability r M k (d (i+1)) (d i) (L.getD i 0) hr hrM hM hβ hk
      ⟨hl₀,hl₁,hend⟩ hleaf a ha ha₀ ha₁ ha₂ C hC hsplit x hx
    have he : Real.exp (-(x+2*bridgeEdgeLog M r (d (i+1)))) =
        Real.exp (-x)*(1/(2+(min (d (i+1)) (M-d (i+1)):ℕ)/(r:ℝ))^2) := by
      rw [neg_add,Real.exp_add,Real.exp_neg (2*bridgeEdgeLog M r (d (i+1))),two_mul,Real.exp_add]
      unfold bridgeEdgeLog
      rw [Real.exp_log (by positivity)]
      ring
    simpa only [A,hend,he,mul_assoc] using h
  refine (measure_mono (t := ⋃ i ∈ range L.length, A i) ?_).trans ?_
  · intro w hw
    obtain ⟨j,hj,hbad⟩ := hw
    by_cases hj₀ : j = 0
    · subst j
      have he := bridge_raw_zero M k hM w
      have hlog : 0 ≤ bridgeEdgeLog M r 0 := Real.log_nonneg
        (le_trans (by norm_num) (le_add_of_nonneg_right (by positivity)))
      have hn : 0 ≤ 20000*(C+2)*(x+bridgeEdgeLog M r 0) := by
        exact mul_nonneg (by linarith) (by linarith)
      dsimp only at he hbad
      rw [ha,he,abs_zero] at hbad
      exact (not_lt_of_ge hn hbad).elim
    have hj₁ : 0 < j := Nat.pos_of_ne_zero hj₀
    obtain ⟨i,hi,hα,hβ,hjα,hjβ⟩ := bridge_terminal_block_cover r M j hr hj₁ hj
    have hβ' : (bridgeTerminalNode r ⟨0,M,j⟩).start+
      (bridgeTerminalNode r ⟨0,M,j⟩).length = d (i+1) := hβ
    have hα' : (bridgeTerminalNode r ⟨0,M,j⟩).start = d i := hα
    rw [hα'] at hjα
    rw [hβ'] at hjβ
    obtain ⟨⟨_,hsize,hend,hβM⟩,_⟩ := bridge_block_endpoint r M i hr hrM hi
    change d i + L.getD i 0 = d (i+1) at hend
    change L.getD i 0 < 2*r at hsize
    have hdiff := bridge_terminal_log_comparison M r (d (i+1)) j hr hβM hj
      (by omega) (by omega)
    have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    have hcmp : x+bridgeEdgeLog M r (d (i+1)) ≤ 2*(x+bridgeEdgeLog M r j) := by
      have hLj : 0 ≤ bridgeEdgeLog M r j := Real.log_nonneg
        (le_trans (by norm_num) (le_add_of_nonneg_right (by positivity)))
      change bridgeEdgeLog M r (d (i+1)) ≤ bridgeEdgeLog M r j+Real.log 2 at hdiff
      linarith only [hlog,hdiff,hLj,hx]
    have hle : 10000*(C+2)*(x+bridgeEdgeLog M r (d (i+1))) ≤
        20000*(C+2)*(x+bridgeEdgeLog M r j) := by
      nlinarith only [mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 10000*(C+2) by linarith)]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_range.mpr hi,⟨j,hjα,hjβ,hle.trans_lt hbad⟩⟩⟩
  have h := bridge_terminal_block_union (Measure.infinitePi gams) M r hr hrM A 4 x (by norm_num) ht
  norm_num at h ⊢
  exact h

theorem recursive_coupling :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k M : ℕ), 8 ≤ r → 1 ≤ k → k ≤ M →
      1 / (2 * (r : ℝ)) ≤ (k : ℝ) / M → (k : ℝ) / M ≤ 2 / (r : ℝ) →
      ∃ μ : Measure ((Finset (Fin M)) × Vec M),
        IsUniformSlice (k := k) (μ.map Prod.fst) ∧ μ.map Prod.snd = stdGaussian (Vec M) ∧
        ∀ x : ℝ, 1 ≤ x →
          μ {a | ∃ j ≤ M, C * (x + Real.log (2 + (edgeDist M j : ℝ) / r)) <
              |bridgeError ((k : ℝ) / M) a.1 a.2 j|} ≤
            ENNReal.ofReal (C * Real.exp (-x)) := by
  obtain ⟨C,hC,hs⟩ := BridgeTraceEntry_split_error_bound
  let D := 20000*(C+2)
  have hD : 20 ≤ D := by dsimp [D]; linarith
  refine ⟨D,by linarith,fun r k M hr hk hkM ha₁ ha₂ => ?_⟩
  have hr₀ : 0 < r := by omega
  have hM : 1 ≤ M := hk.trans hkM
  let a := (k:ℝ)/M
  have ha₀ : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/4 := by
    refine ha₂.trans ?_
    rw [div_le_iff₀ (by positivity : (0:ℝ) < r)]
    have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let f (g : Vec M) := (cset M hM k g,g)
  let γ := stdGaussian (Vec M)
  let μ := γ.map f
  have hm := bridge_transport_marginals M k hM hkM
  refine ⟨μ,hm.1,hm.2,fun x hx => ?_⟩
  let S := {p : Finset (Fin M) × Vec M | ∃ j ≤ M,
    D*(x+bridgeEdgeLog M r j) < |bridgeError a p.1 p.2 j|}
  have hS : MeasurableSet S := by
    have he : S = ⋃ j ∈ Set.Iic M, {p : Finset (Fin M) × Vec M |
      D*(x+bridgeEdgeLog M r j) < |bridgeError a p.1 p.2 j|} := by ext p; simp [S]
    rw [he]
    exact MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (bridgeError_measurable M a j))
  have hf : Measurable f := (measurable_to_countable' (measurableSet_cset hM k)).prodMk measurable_id
  have hg := bridgeGaussianVector_law M hM
  change μ S ≤ _
  unfold μ γ
  rw [Measure.map_apply hf hS,← hg.map_eq,Measure.map_apply hg.measurable (hf hS)]
  change Measure.infinitePi gams {w | ∃ j ≤ M,
    let g := bridgeGaussianVector M hM w
    D*(x+bridgeEdgeLog M r j) < |bridgeError a (cset M hM k g) g j|} ≤ _
  by_cases hshort : M < r
  · exact (bridge_short_root M r k hM hr₀ hshort hkM a rfl ha₀.le (by linarith) ha₂ D x hD hx).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ D) (Real.exp_nonneg _)))
  · refine (bridge_long_root M r k hM hr₀ (not_lt.mp hshort) hkM a rfl ha₀ ha' ha₂ C x hC.le hx ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith : (8:ℝ) ≤ D) (Real.exp_nonneg _)))
    intro E w hl hc
    simpa only [BridgeTraceEntry.countError,mul_comm a (E.node.length:ℝ)] using hs E a w hl hc ha₀ ha'

end Diffuse
