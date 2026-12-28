module

public import Joined.BridgeBlockDeterministic
public import Joined.BridgeBlockEnergy
public import Joined.BridgeBlockUnion

@[expose] public section

/-! Simultaneous deviation control inside one terminal interval of the
recursive coupling. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

theorem bridge_sigma_length_bound (r l : ℕ) (hr : 0 < r) (hl : l ≤ 2*r)
    (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (ha₂ : a ≤ 2/(r:ℝ)) :
    Real.sqrt (a*(1-a))*Real.sqrt (l:ℝ) ≤ 2 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hl' : (l:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hl
  have hal : a*(l:ℝ) ≤ 4 := by
    calc
      _ ≤ (2/(r:ℝ))*(2*(r:ℝ)) :=
        mul_le_mul ha₂ hl' (Nat.cast_nonneg l) (by positivity)
      _ = _ := by field_simp <;> norm_num
  apply (le_abs_self _).trans
  apply abs_le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha (by linarith)),Real.sq_sqrt (Nat.cast_nonneg l)]
  nlinarith only [hal,mul_nonneg (sq_nonneg a) (Nat.cast_nonneg l)]

theorem bridge_block_probability (r M k β α l : ℕ) (hr : 0 < r) (hrM : r ≤ M)
    (hM : 1 ≤ M) (hβ : β ≤ M) (hk : k ≤ M)
    (hαl : 0 < l ∧ l < 2*r ∧ α+l = β)
    (hLeaf : (bridgeTerminalNode r ⟨0,M,β⟩).start = α ∧
      (bridgeTerminalNode r ⟨0,M,β⟩).length = l)
    (a : ℝ) (ha : a = (k:ℝ)/M) (ha₀ : 0 < a) (ha₁ : a ≤ 1/4) (ha₂ : a ≤ 2/(r:ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hsplit : ∀ (E : BridgeTraceEntry) (w : ℕ → ℝ), 2 ≤ E.node.length → E.count ≤ E.node.length →
      |E.splitError (Real.sqrt (a*(1-a))) w| ≤ C*(1+(w E.node.midpoint)^2+(E.countError a)^2))
    (x : ℝ) (hx : 1 ≤ x) :
    let L := bridgeEdgeLog M r β
    Measure.infinitePi gams {w | ∃ j : ℕ, α < j ∧ j ≤ α+l ∧
      let g := bridgeGaussianVector M hM w
      10000*(C+2)*(x+L) < |bridgeError a (cset M hM k g) g j|} ≤
        ENNReal.ofReal (4*Real.exp (-(x+2*L))) := by
  intro L
  let σ := Real.sqrt (a*(1-a))
  let A₀ : BridgeTraceEntry := ⟨⟨0,M,β⟩,k,0⟩
  let s : ℝ := 1/72
  let y := x+2*L
  let b := 20*L+1
  let p := Real.sqrt (2*y)
  have hL : 0 ≤ L := Real.log_nonneg (le_trans (by norm_num) (le_add_of_nonneg_right (by positivity)))
  have hy : 1 ≤ y := by dsimp [y]; linarith
  have hp : 0 < p := Real.sqrt_pos.mpr (by linarith only [hy])
  have hs : 0 < s := by norm_num [s]
  have hroot : A₀.countError a = 0 := by
    have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [A₀,BridgeTraceEntry.countError,ha,div_mul_cancel₀ _ hM',sub_self]
  let n := (bridgePathNodes r A₀.node).length
  let u (i : ℕ) := bridgeBlockWeight M r β ((bridgePathNodes r A₀.node).getD i A₀.node)
  obtain ⟨v,hv,hU,hV,hE⟩ := bridge_block_energy_bounds M r β A₀ rfl hr hrM hβ a ha₀.le hroot
  change (∑ i ∈ range n, u i) ≤ 24*L at hU
  change (∑ i ∈ range n, v i) ≤ 9*(1+24*L) at hV
  let U (w : ℕ → ℝ) := ∑ i ∈ range n, u i*(w (bridgePathMidpoint r A₀.node i))^2
  let V (w : ℕ → ℝ) := ∑ i ∈ range n, v i*bridgePathInnovation r A₀ i w
  have hGU := bridge_path_gaussian_square_mgf (bridgePathMidpoint r A₀.node)
    (bridgePathMidpoint_injective r A₀.node) n u
      (fun i => ⟨(bridgeBlockWeight_bounds M r β _).1,
        (bridgeBlockWeight_bounds M r β _).2.trans (by norm_num)⟩) s hs.le le_rfl
  have hGV := bridge_path_actual_innovation_mgf r A₀ hk n v hv s hs.le le_rfl
  have hUm : Measurable U := by
    unfold U
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply (bridgePathMidpoint r A₀.node i)).pow_const 2).const_mul _
  have hVm : Measurable V := by
    unfold V
    exact Finset.measurable_sum _ fun i _ => (bridgePathInnovation_measurable r A₀ i).const_mul _
  have hU' : (∫⁻ w, ENNReal.ofReal (Real.exp (s*U w)) ∂Measure.infinitePi gams) ≤
      ENNReal.ofReal (Real.exp b) := hGU.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    change 6*s*(∑ i ∈ range n, u i) ≤ b
    norm_num [s,b]
    linarith only [hU,hL])))
  have hV' : (∫⁻ w, ENNReal.ofReal (Real.exp (s*V w)) ∂Measure.infinitePi gams) ≤
      ENNReal.ofReal (Real.exp b) := hGV.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    change 6*s*(∑ i ∈ range n, v i) ≤ b
    norm_num [s,b]
    linarith only [hV,hL])))
  let G := {g : Vec M | ∃ i ≤ l, 2*Real.sqrt (l:ℝ)*p ≤ |bridgeBlockGaussian g α l i|}
  have hG : MeasurableSet G := bridge_block_gaussian_event_measurable M α l p
  let D₁ := {w | (y+b)/s < U w}
  let D₂ := {w | (y+b)/s < V w}
  let D₃ := (bridgeGaussianVector M hM) ⁻¹' G
  have htail₁ : Measure.infinitePi gams D₁ ≤ ENNReal.ofReal (Real.exp (-y)) :=
    bridge_endpoint_markov _ U hUm s b y hs hU'
  have htail₂ : Measure.infinitePi gams D₂ ≤ ENNReal.ofReal (Real.exp (-y)) :=
    bridge_endpoint_markov _ V hVm s b y hs hV'
  have htail₃ : Measure.infinitePi gams D₃ ≤ ENNReal.ofReal (2*Real.exp (-y)) := by
    unfold D₃
    rw [← Measure.map_apply (bridgeGaussianVector_law M hM).measurable hG,
      (bridgeGaussianVector_law M hM).map_eq]
    have h := bridge_gaussian_block_max M α l hαl.1 (hαl.2.2 ▸ hβ) p hp
    have he : -(p^2/2) = -y := by dsimp [p]; rw [Real.sq_sqrt (by linarith)]; ring
    simpa only [he] using h
  refine (measure_mono (t := D₁ ∪ D₂ ∪ D₃) ?_).trans ?_
  · intro w hw
    obtain ⟨j,hj₁,hj₂,hbad⟩ := hw
    by_contra! hn
    have hn₁ : U w ≤ (y+b)/s := by
      rw [Set.mem_union,Set.mem_union,not_or,not_or] at hn
      exact le_of_not_gt hn.1.1
    have hn₂ : V w ≤ (y+b)/s := by
      rw [Set.mem_union,Set.mem_union,not_or,not_or] at hn
      exact le_of_not_gt hn.1.2
    have hg₀ : ¬ bridgeGaussianVector M hM w ∈ G := by
      rw [Set.mem_union,Set.mem_union,not_or,not_or] at hn
      exact hn.2
    let A : BridgeTraceEntry := { A₀ with total := Real.sqrt M*w 0 }
    obtain ⟨B,hB,_⟩ := bridgeTrace_end_length r hr A w
    have hnode := bridgeTrace_terminal_node r A w B hB
    have hstart : B.node.start = α := by simpa only [hnode] using hLeaf.1
    have hlen : B.node.length = l := by simpa only [hnode] using hLeaf.2
    have hjM : j ≤ M := hj₂.trans (hαl.2.2 ▸ hβ)
    have hraw := bridge_raw_root_error M k j hM hjM w
    have hD := bridge_block_deterministic_estimate r M k β hM hβ hr hk a ha₀ ha₁ ha₂ w C hC
      (fun E => hsplit E w) B hB (by simpa only [hlen] using hαl.1) j (by rwa [hstart]) (by rwa [hstart,hlen])
    have hE' := hE (Real.sqrt M*w 0) w B hB
    have hcount : 0 ≤ (B.countError a)^2 := sq_nonneg _
    have hboundUV : (y+b)/s ≤ 1800*(x+L) := by norm_num [y,b,s]; linarith only [hx,hL]
    have hGgood : |bridgeBlockGaussian (bridgeGaussianVector M hM w) α l (j-α)| ≤
        2*Real.sqrt (l:ℝ)*p := le_of_not_gt fun h => hg₀ ⟨j-α,by omega,h.le⟩
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    have hσl : σ*Real.sqrt (l:ℝ) ≤ 2 :=
      bridge_sigma_length_bound r l hr hαl.2.1.le a ha₀.le (by linarith) ha₂
    have hp' : p ≤ 2*y := by
      have hsq : p^2 ≤ (2*y)^2 := by dsimp [p]; rw [Real.sq_sqrt (by linarith)]; nlinarith
      exact (le_abs_self p).trans (abs_le_of_sq_le_sq hsq (by linarith))
    have hGterm : σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) α l (j-α)| ≤
        16*(x+L) := by
      calc
        _ ≤ σ*(2*Real.sqrt (l:ℝ)*p) := mul_le_mul_of_nonneg_left hGgood hσ
        _ ≤ 4*p := by nlinarith only [mul_le_mul_of_nonneg_right hσl (Real.sqrt_nonneg (2*y))]
        _ ≤ _ := by dsimp [y] at hp'; linarith only [hp',hx]
    rw [hstart,hlen] at hD
    let E := ((bridgeTrace r A w).dropLast.map (fun E =>
      bridgeBlockWeight M r β E.node*(1+(w E.node.midpoint)^2+(E.countError a)^2))).sum
    have hE₀ : 0 ≤ E := by
      apply List.sum_nonneg
      rintro _ hm
      obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hm
      exact mul_nonneg (bridgeBlockWeight_bounds M r β _).1 (by positivity)
    have hE₂ : E+(B.countError a)^2 ≤ 9024*(x+L) := by
      change E+(B.countError a)^2 ≤ (∑ i ∈ range n, u i)+U w+4*V w at hE'
      linarith only [hE',hU,hn₁.trans hboundUV,hn₂.trans hboundUV,hx]
    have hmajor : |(A.atCut j).deviation σ w| ≤ 10000*(C+2)*(x+L) := by
      refine hD.trans ?_
      change C*E+2*(B.countError a)^2+8+
        σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) α l (j-α)| ≤ _
      have h₁ := mul_le_mul_of_nonneg_left hE₂ (show 0 ≤ C+2 by linarith)
      have h₂ := mul_nonneg hC (sq_nonneg (B.countError a))
      have h₃ := mul_nonneg hC (show 0 ≤ x+L by linarith)
      nlinarith only [h₁,h₂,h₃,hE₀,hGterm,hx,hL]
    apply (not_lt_of_ge hmajor)
    simpa only [hraw,BridgeTraceEntry.deviation,BridgeTraceEntry.atCut,Nat.sub_zero,A,A₀,ha,σ]
      using hbad
  · refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add htail₁ htail₂)) htail₃) |>.trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end Diffuse
