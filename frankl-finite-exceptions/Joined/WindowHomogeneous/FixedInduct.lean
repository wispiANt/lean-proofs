module

public import Joined.WindowHomogeneous.DetNode
public import Joined.WindowHomogeneous.FixedFail
public import Joined.WindowHomogeneous.FixedStep

@[expose] public section

/-! **18.7 at constant sizes.** Two states at exponent `q` merge to a state of the parent test at any
exponent `p < q`, and the mean is that of the children with `(M-J)/2` and the gains and errors.
If the parent test fails at `-(a+b)H/2` with probability `O(τ⁴)`, so does the capped test. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
variable {P₁ P₂ P : ∀ k, Finset (Fin (N k)) → Prop}

/-- The conditions on the parent test of a node with gains and errors. -/
structure NodeStep (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) (P : ∀ k, Finset (Fin (N k)) → Prop) (p : ℝ)
    (gain err : ℕ → ℝ → ℝ) : Prop where
  shift : ∀ k, RightShift (v k) (P k)
  bottom : ∀ k S, P k S → -((a+b:ℕ):ℝ) ≤ ∑ i ∈ S, v k i
  gain_meas : ∀ k, Measurable (gain k)
  err_meas : ∀ k, Measurable (err k)
  gain_nonneg : ∀ k z, 0 ≤ gain k z
  err_nonneg : ∀ k z, 0 ≤ err k z
  integrable : ∀ k, Integrable fun z => (1+|z|^p)*(gain k z+err k z)
  cost : Tendsto (fun k => ∫ z, (1+|z|^p)*(gain k z+err k z)) atTop (𝓝 0)
  survive : ∀ k, ∀ z ∈ Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k),
    measuredCutoffTail (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))
      (cutS (h.node k).geo (H k) (c₁ k) (c₂ k)) z+(gain k z-err k z) ≤
        poolProb (d k) (a+b) (v k) z (P k)
  couple : ∀ k, ∀ z ∈ Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k),
    (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).real
      {x | z ≤ cutS (h.node k).geo (H k) (c₁ k) (c₂ k) x ∧
        ¬P k (poolU (h.node k).geo x z)} ≤ err k z

theorem num_bound {S A B m₁ m₂ s j τ e₁ e₂ g M : ℝ} (w₁ : |e₁| ≤ 1/4) (w₂ : |e₂| ≤ 1/4)
    (w₃ : |S-m₁-m₂-(s-j)/2| ≤ 1/4) (hτ : τ < 1/4) (h₀ : 0 ≤ τ) (j₁ : |A-m₁| ≤ e₁)
    (j₂ : |B-m₂| ≤ e₂) (i₁ : |A| ≤ 1+M) (i₂ : |B| ≤ 1+M) (g₁ : |s| ≤ τ) (g₂ : |j| ≤ 2*τ)
    (hg : |g| ≤ 1) : |S+g| ≤ 2*(1+M)+6 := by
  rw [abs_le] at *
  constructor
  · linarith [w₁.2,w₂.2,w₃.1,j₁.2,j₂.2,i₁.1,i₂.1,g₁.1,g₂.2,hg.1]
  · linarith [w₁.2,w₂.2,w₃.2,j₁.1,j₂.1,i₁.2,i₂.2,g₁.2,g₂.1,hg.2]

/-- The constant of 15.3. -/
def treeConst : ℝ := 2*(32*(3+48*Real.exp 4))^2+1

/-- The cutoff of the coin test on an actual space, with the spread of 15.3. -/
def Realised (N d : ℕ) (v : Fin N → ℝ) (H : ℝ) (n : ℕ) (p : ℝ) (P : Finset (Fin N) → Prop)
    (c : CoinTest N v P) : Prop :=
  ∃ ch : Child N d v P H n, ch.hi = n*H ∧ (∀ z, ch.pass z = c.pass d n z) ∧
    ∫ x, ch.X x ∂ch.μ = c.mean d n (n*H) ∧ spread ch.μ ch.X p ≤ treeConst*n

/-- The test passes when the certificate holds and the score is above `1`. -/
def Loose {N : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} (c : CoinTest N v P) : Prop :=
  ∀ q S, P S → 1 < ∑ i ∈ S, v i → c.F q S

/-- The gains and errors on the clip are at most the cost. -/
theorem cost_clip {g e : ℝ → ℝ} {p x : ℝ} (hx : 0 ≤ x) (hg : Measurable g) (he : Measurable e)
    (g₀ : ∀ z, 0 ≤ g z) (e₀ : ∀ z, 0 ≤ e z) (hi : Integrable fun z => (1+|z|^p)*(g z+e z)) :
    |∫ z in (-x)..x, (g z-e z)| ≤ ∫ z, (1+|z|^p)*(g z+e z) := by
  have h₁ (z : ℝ) : |g z-e z| ≤ (1+|z|^p)*(g z+e z) := by
    have h₂ : |g z-e z| ≤ g z+e z := abs_le.mpr ⟨by linarith [g₀ z],by linarith [e₀ z]⟩
    have h₃ : 0 ≤ |z|^p := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith [g₀ z,e₀ z,mul_nonneg h₃ (add_nonneg (g₀ z) (e₀ z))]
  have h₀ : Integrable fun z => |g z-e z| := hi.mono' (continuous_abs.measurable.comp (hg.sub he)).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_abs]; exact h₁ z)
  refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact (setIntegral_le_integral h₀ (ae_of_all _ fun z => abs_nonneg _)).trans
    (integral_mono h₀ hi h₁)

set_option maxHeartbeats 1600000 in
theorem fixed_merge (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) {p q : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) (hpq : p < q)
    (s₁ : FixedState N d v H a q P₁ c₁) (s₂ : FixedState N d v H b q P₂ c₂)
    {gain err : ℕ → ℝ → ℝ} (st : NodeStep h c₁ c₂ P p gain err)
    (hexp : ∀ᶠ k in atTop, Real.exp (-((H k)^2/2304)) ≤ (τ k)^4)
    (hfail : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      1-poolProb (d k) (a+b) (v k) (-((a+b:ℕ)*H k)/2) (P k) ≤ C*(τ k)^4) :
    ∃ c : ∀ k, CoinTest (N k) (v k) (P k), FixedState N d v H (a+b) p P c ∧
      FailSmall d τ H (a+b) c ∧ (∀ᶠ k in atTop, Loose (c k) ∧
        Realised (N k) (d k) (v k) (H k) (a+b) p (P k) (c k)) ∧
      Tendsto (fun k => ((c k).mean (d k) (a+b) ((a+b:ℕ)*H k)-(c₁ k).mean (d k) a (a*H k)-
        (c₂ k).mean (d k) b (b*H k)-(scoreM (r k) (v k)-scoreJ (r k) (v k))/2-
        ∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k), (gain k z-err k z))/τ k) atTop (𝓝 0) := by
  have hm : ((a+b:ℕ):ℝ) = a+b := by push_cast; ring
  have hmH (k) : a*H k+b*H k = ((a+b:ℕ):ℝ)*H k := by rw [hm]; ring
  have hx (k) : 0 < ((a+b:ℕ):ℝ)*H k := (h.node k).range_nonneg
  have hA (k) : 0 ≤ (a:ℝ)*H k := mul_nonneg (Nat.cast_nonneg _) (h.node k).H_pos.le
  have hB (k) : 0 ≤ (b:ℝ)*H k := mul_nonneg (Nat.cast_nonneg _) (h.node k).H_pos.le
  obtain ⟨M,m₀,m₁,m₂⟩ := state_moments h c₁ c₂ (by linarith) s₁.moment s₂.moment
    (fun _ => 0) (fun k => ⟨by linarith [hA k],hA k⟩)
  obtain ⟨θ,coin,k₀,k₁,k₂,k₃⟩ := fixed_cap_raw h c₁ c₂ s₁.miss s₂.miss hp hp' hpq m₁ m₂ st.shift
    st.bottom gain err st.gain_meas st.err_meas st.gain_nonneg st.err_nonneg st.integrable st.cost
    st.survive st.couple
  have hmean := split_mean h c₁ c₂ (by linarith) s₁ s₂
  haveI hprob (k) := pairLaw_prob (h.node k) (c₁ k) (c₂ k)
  let c (k) := tieTest (st.shift k) (θ k) (coin k)
  have hcut (k) (x) : capCut h c₁ c₂ P θ k x ∈ Icc (-(((a+b:ℕ):ℝ)*H k)) (((a+b:ℕ):ℝ)*H k) := by
    unfold capCut; rw [hmH k]
    exact parent_clip_cutoff_mem _ _ _ (by linarith [hx k])
  have htail (k) (z) (hz : z ∈ Ioc (-(((a+b:ℕ):ℝ)*H k)) (((a+b:ℕ):ℝ)*H k)) :
      measuredCutoffTail ((pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).prod
        (bernoulliMeasure true false (coin k))) (capCut h c₁ c₂ P θ k) z =
          (c k).pass (d k) (a+b) z := by
    unfold capCut; rw [hmH k]
    exact tie_tail (h.node k) (c₁ k) (c₂ k) (st.shift k) (coin k) hz
  have hJ (k) : ∫ x, capCut h c₁ c₂ P θ k x ∂((pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).prod
      (bernoulliMeasure true false (coin k))) = (c k).mean (d k) (a+b) ((a+b:ℕ)*H k) :=
    mean_layer _ (k₁ k) (hx k).le (hcut k) (htail k)
  have hlim : ∀ᶠ k in atTop, |(∫ x, cutS (h.node k).geo (H k) (c₁ k) (c₂ k) x
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))+
        ∫ z in -(a*H k+b*H k)..(a*H k+b*H k), (gain k z-err k z)| ≤ 2*(1+M)+6 := by
    have t₁ := (h.tau_err a).eventually (Metric.ball_mem_nhds 0 one_pos)
    have t₂ := (h.tau_err b).eventually (Metric.ball_mem_nhds 0 one_pos)
    have t₃ := hmean.eventually (Metric.ball_mem_nhds 0 one_pos)
    have t₄ := h.tau.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
    have t₅ := st.cost.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [t₁,t₂,t₃,t₄,t₅] with k u₁ u₂ u₃ u₄ u₅
    have ht := (h.node k).tau_pos
    have small {y : ℝ} (hy : y/τ k ∈ Metric.ball (0:ℝ) 1) : |y| ≤ 1/4 := by
      rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_lt_one ht] at hy
      linarith
    have w₁ := small u₁
    have w₂ := small u₂
    have w₃ := small u₃
    have m := cut_measurable (h.node k) (c₁ k) (c₂ k)
    have t := cut_tails (h.node k) (c₁ k) (c₂ k)
    have j₁ := mean_compare _ m.1 (hA k) (cutA_mem (h.node k) (c₁ k) (c₂ k))
      ((c₁ k).pass_continuous (d k) a) t.1
    have j₂ := mean_compare _ (m.2 0) (hB k) (cutB_mem (h.node k) (c₁ k) (c₂ k) _)
      ((c₂ k).pass_continuous (d k) b) (t.2 _ ⟨by linarith [hA k],hA k⟩)
    have i₁ := abs_mean_le _ m.1 (cutA_mem (h.node k) (c₁ k) (c₂ k)) (by linarith) (m₁ k)
    have i₂ := abs_mean_le _ (m.2 0) (cutB_mem (h.node k) (c₁ k) (c₂ k) _) (by linarith) (m₂ k)
    have hsz := (h.node k).geo.facts
    have hN : (12:ℝ) ≤ N k := by exact_mod_cast (by omega : 12 ≤ N k)
    have hd : (0:ℝ) < d k := by exact_mod_cast (h.node k).win.d_pos
    have hg := gain_cubic_correction (r k) (d k) (τ k) (v k) (by rw [Fintype.card_fin]; linarith)
      (by rw [Fintype.card_fin,h.rows k]; push_cast; ring) (by exact_mod_cast h.r_pos k) hd
      (h.node k).centered (by rw [Fintype.card_fin]; exact (h.node k).win.norm) ht.le
      (h.node k).win.bound
    have hc := cost_clip (hx k).le (st.gain_meas k) (st.err_meas k) (st.gain_nonneg k)
      (st.err_nonneg k) (st.integrable k)
    rw [hmH k]
    obtain ⟨g₁,g₂,-⟩ := hg
    exact num_bound w₁ w₂ w₃ u₄ ht.le j₁ j₂ i₁ i₂ g₁ g₂ (hc.trans u₅)
  refine ⟨c,⟨fun z => ?_,?_⟩,?_,?_,?_⟩
  · refine (k₂ z).congr' ?_
    filter_upwards [h.window z z,h.H_top.eventually_gt_atTop |z|] with k _ hk
    refine tie_miss (h.node k) (c₁ k) (c₂ k) (st.shift k) (coin k) ?_
    have h₁ : (1:ℝ) ≤ ((a+b:ℕ):ℝ) := by
      exact_mod_cast (by have := h.a_pos; omega : 1 ≤ a+b)
    have h₂ : |z| < ((a+b:ℕ):ℝ)*H k := by nlinarith [(h.node k).H_pos]
    exact ⟨(abs_lt.mp h₂).1,(abs_lt.mp h₂).2.le⟩
  · refine ⟨2^p*(((32*(3+48*Real.exp 4))^2*((a+b:ℕ):ℝ))^(p/2)+(2*(1+M)+6)^p),?_⟩
    filter_upwards [k₃,hlim] with k hk hl
    have h₁ := abs_moment ((pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).prod
      (bernoulliMeasure true false (coin k))) (k₁ k) (hx k).le (by linarith : 1 < p)
      (ae_of_all _ (hcut k))
    have h₂ := power_shift _ (k₁ k) (hx k).le (hcut k) hp hl (by positivity) hk.2.1
    refine le_trans (le_of_eq ?_) (h₁.symm.le.trans h₂)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (((a+b:ℕ):ℝ)*H k)] with z hz hz'
    rw [uIoc_of_le (hx k).le] at hz'
    have h₃ := lt_of_le_of_ne hz'.2 hz
    rw [htail k z ⟨by linarith [hz'.1,hx k],hz'.2⟩,
      htail k (-z) ⟨by linarith,by linarith [hz'.1,hx k]⟩]
    rfl
  · obtain ⟨C,hC,hC'⟩ := hfail
    refine ⟨C+4,by linarith,?_⟩
    filter_upwards [hC',hexp,k₀,h.H_top.eventually_ge_atTop 4] with k w₁ w₂ w₃ w₄
    have hsz := (h.node k).geo.facts
    have := tie_bottom (h.node k).win (h.node k).centered (by omega)
      (by have := h.a_pos; omega : 0 < a+b) (by omega) (h.node k).deep w₄ (st.shift k) w₃ (coin k)
    change 1-(tieTest (st.shift k) (θ k) (coin k)).pass (d k) (a+b) _ ≤ _
    linarith
  · filter_upwards [k₃,k₀] with k hk hθ
    refine ⟨fun q S hS h₁ => ⟨hS,Or.inl (by linarith)⟩,?_⟩
    have g := (h.node k).geo
    have hsz := g.facts
    have hd := g.d_large
    have ha := h.a_pos
    have hpm := pairsOf_mul (d k) (a+b)
    have hdm : 200 ≤ (a+b)*d k := hd.trans (Nat.le_mul_of_pos_left _ (by omega))
    let ch : Child (N k) (d k) (v k) (P k) (H k) (a+b) :=
      { Ω := mSpace (N k) (d k) a b ((c₁ k).C × (c₂ k).C) × Bool
        ms := inferInstance
        μ := (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).prod
          (bernoulliMeasure true false (coin k))
        prob := inferInstance
        X := capCut h c₁ c₂ P θ k
        meas := k₁ k
        hi := ((a+b:ℕ):ℝ)*H k
        hi_le := le_rfl
        lo_le := by linarith [hx k]
        mem := ae_of_all _ (hcut k)
        C := (c k).C
        fC := (c k).fC
        α := (c k).α
        α_nonneg := (c k).nonneg
        α_sum := (c k).sum
        F := (c k).F
        shift := (c k).shift
        cert := (c k).cert
        K := pairsOf (d k) (a+b)
        I := InRest (d k) (a+b)
        O := OutRest (N k) (d k) (a+b)
        fI := inferInstance
        fO := inferInstance
        dI := inferInstance
        dO := inferInstance
        sizeI := by rw [Fintype.card_fin]; omega
        sizeO := by rw [Fintype.card_fin]; omega
        l := nodeRate (d k) (a+b)
        l_ge := le_rfl
        l_floor := by rw [nodeRate_floor]; omega
        l_floor' := by rw [nodeRate_floor]; omega
        K_ge := le_rfl
        tail := fun z hz => htail k z hz }
    refine ⟨ch,rfl,fun z => rfl,hJ k,?_⟩
    have h₁ : (1:ℝ) ≤ ((a+b:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ a+b)
    have k₇ := hk.2.1
    have k₈ := hk.2.2
    have k₉ := hk.1
    beta_reduce at k₇ k₈ k₉
    rw [← k₉] at k₇ k₈
    change (∫ x, (capCut h c₁ c₂ P θ k x-_)^2 ∂_)+(∫ x, |capCut h c₁ c₂ P θ k x-_|^p ∂_)^(2/p)/100+1 ≤ _
    set C := (32*(3+48*Real.exp 4))^2 with hC
    have hC₀ : 0 ≤ C := by positivity
    have hCm : 0 ≤ C*((a+b:ℕ):ℝ) := by positivity
    have e₁ : treeConst*((a+b:ℕ):ℝ) = 2*(C*((a+b:ℕ):ℝ))+((a+b:ℕ):ℝ) := by
      unfold treeConst; ring
    rw [e₁]
    linarith
  · refine hmean.congr' ?_
    filter_upwards [k₃] with k hk
    rw [← hJ k,hk.1,hmH k]
    congr 1; ring

end
end WindowHomogeneous
