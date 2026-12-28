module

public import Joined.WindowMerge.EdgePairLimit
public import Joined.WindowMerge.GainCorrection
public import Joined.WindowMerge.GaussianGain
public import Joined.WindowMerge.OrthogonalGaussian
public import Joined.WindowMerge.ShiftedMean
public import Joined.WindowMerge.UniformOrderLaw
public import Joined.WindowMerge.ZeroOrder

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology InnerProductSpace
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

private theorem normalized_max_limit (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (hmax : ∀ k i, |v k i| ≤ τ k)
    (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun k => Window.maxAbs (v k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => NNReal.coe_nonneg _) ?_ ht
  intro k
  rw [← Real.coe_toNNReal _ (hτ k).le]
  apply NNReal.coe_le_coe.mpr
  exact Finset.sup_le (fun i _ => Real.toNNReal_mono (hmax k i))

theorem edge_pair_sum {n : ℕ} (v : Fin n → Fin 3 → ℝ)
    (a b s t : ℝ) (x : Fin n → StartOneTriple) :
    slotScore v a (fun i => startOneTripleAStrict (x i) s) +
      slotScore v b (fun i => startOneTripleBStrict s (x i) t) =
      a+b+∑ i, edgeReading (v i) true (s+t) (x i) := by
  have he (i) : v i (startOneTripleAStrict (x i) s) = edgeReading (v i) false s (x i) := by
    simp [edgeReading]
  simp only [slotScore,edge_middle_identity,he,Finset.sum_sub_distrib]
  ring

set_option maxHeartbeats 4800000 in
open scoped Classical InnerProductSpace in
open Filter Topology ProbabilityTheory in
theorem reset_pair_law {P : ℕ → Type*} [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)]
    {Coin : ℕ → Type*} [∀ k, Fintype (Coin k)] (coin : ∀ k, Coin k → ℝ)
    (hcoin : ∀ k x, 0 ≤ coin k x) (hc₁ : ∀ k, ∑ x, coin k x = 1)
    (q : ℕ) (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (e : ∀ k, P k ≃ Fin (N k)) (rows : ∀ k, Fin q → Window.Row (N k))
    (hrow : ∀ k, rows k ∈ Window.disjointRows (N k) (d k) q)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 6 ≤ N k) (hd : ∀ k, 0 < d k)
    (τ l L R a b f g : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hv : ∀ k, Window.Centered (v k))
    (hn : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2) = (N k:ℝ)-1)
    (hratio : Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0))
    (hτ : ∀ k, 0 < τ k) (hmax : ∀ k i, |v k i| ≤ τ k)
    (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ k, c*d k ≤ l k)
    (slot : ∀ k (n : Fin (⌊l k+l k⌋₊+1)), Fin n.val × Fin 3 ↪ P k)
    (h₀ : ∀ k, L k ≤ 0) (h₁ : ∀ k, 0 ≤ R k)
    (hbox : ∀ k, L k ≤ a k ∧ b k ≤ R k ∧ L k ≤ a k+f k ∧ b k+g k ≤ R k)
    (hex : ∀ s t : ℝ, ∀ᶠ k in atTop, s ∈ Ioc (a k) (b k) ∧ t ∈ Ioc (f k) (g k))
    (u w : EuclideanSpace ℝ (Fin q)) (huw : inner ℝ u w = 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    let I (k : ℕ) := (Fin (⌊l k+l k⌋₊+1) × (P k ≃ Fin (N k))) × Coin k
    let Ω (k : ℕ) (j : I k) := Fin (j.1.1.val+1) → StartOneTriple
    let wt (k : ℕ) (j : I k) := resetCountMass (l k) j.1.1 / Fintype.card (P k ≃ Fin (N k)) * coin k j.2
    let V (k : ℕ) (j : I k) := paddedScores (slot k j.1.1) j.1.2 (v k)
    let κ (k : ℕ) := (d k:ℝ)/l k
    let ν (k : ℕ) (j : I k) := Measure.pi (fun i => startOneTripleMeasure (V k j i) (κ k) (L k) (R k))
    let ζ (k : ℕ) := finitePathMixture (wt k) (ν k)
    ∀ (baseA baseB : ∀ k, Fin (⌊l k+l k⌋₊+1) × (P k ≃ Fin (N k)) → ℝ),
    (∀ k j i, ∀ o : StartLetters,
      0 ≤ startUnmarkedMass (V k j i) (κ k) (L k) (R k) (o 0) (o 1) (o 2)) →
    let X (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleAStrict (x.2 i) z.1
    let Y (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleBStrict z.1 (x.2 i) z.2
    let W (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) :=
      (slotScore (V k x.1) (baseA k x.1.1) (X k z x),slotScore (V k x.1) (baseB k x.1.1) (Y k z x))
    let order (k : ℕ) (x : Sigma (Ω k)) := (permuteMarkedPositions (slot k x.1.1.1)
      (fun i => strictReadOrientation 0 0 (x.2 i.succ))).trans x.1.1.2
    (∀ k x, let Z := (WithLp.toLp 2 (fun i => Window.score (v k)
      ((rows k i).image ((e k).symm.trans (order k x)))) : EuclideanSpace ℝ (Fin q))
      W k (0,0) x = (inner ℝ u Z,inner ℝ w Z)) →
    ∃ hprob : ∀ k, IsProbabilityMeasure (ζ k),
      let ρ (k) : ProbabilityMeasure (Sigma (Ω k)) := ⟨ζ k,hprob k⟩
      (∀ k z, Measurable (W k z)) ∧
      (∀ z, Tendsto (fun k => (ρ k).map (W k z)) atTop
        (𝓝 (⟨(gaussianReal (-z.1) (‖u‖^2).toNNReal).prod (gaussianReal (-z.2) (‖w‖^2).toNNReal),
          inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)))) ∧
      ∀ z : ℝ × ℝ, ∀ᶠ k in atTop,
        let A := fun x => (W k z x).1-(W k (0,0) x).1+z.1
        let B := fun x => (W k z x).1+(W k z x).2-((W k (0,0) x).1+(W k (0,0) x).2)+(z.1+z.2)
        Integrable (fun x => (A x)^2) (ζ k) ∧ Integrable (fun x => (B x)^2) (ζ k) ∧
        (∫ x, (A x)^2 ∂ζ k) ≤ 48*τ k*|z.1|+(582/c)*(τ k)^2*z.1^2 ∧
        (∫ x, (B x)^2 ∂ζ k) ≤ 48*τ k*|z.1+z.2|+(582/c)*(τ k)^2*(z.1+z.2)^2 := by
  intro I Ω wt V κ ν ζ baseA baseB hm X Y W order hzero
  haveI (k : ℕ) : Nonempty (P k ≃ Fin (N k)) := ⟨e k⟩
  have hd' (k) : 0 < (d k:ℝ) := by exact_mod_cast hd k
  have hn' (k) : (d k:ℝ)*(∑ i, (v k i)^2) = (Fintype.card (Fin (N k)):ℝ)-1 := by
    simpa using hn k
  have hN' (k) : 6 ≤ Fintype.card (Fin (N k)) := by simpa using hN k
  have hl' (k) : 0 < l k := (mul_pos hc (hd' k)).trans_le (hl k)
  have hκ (k) : 0 ≤ κ k := div_nonneg (hd' k).le (hl' k).le
  have hw₀ (k) (j : I k) : 0 ≤ wt k j :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg _ (hl' k).le j.1.1) (by positivity)) (hcoin k _)
  have hsum (k) : ∑ j, wt k j = 1 := by
    exact private_reset_mass (J := P k ≃ Fin (N k)) (l k) (coin k) (hc₁ k)
  let q₀ (k) := Classical.choice (private_nonempty (coin k) (hc₁ k))
  haveI (k : ℕ) (j : I k) : IsProbabilityMeasure (ν k j) := by
    haveI (i : Fin (j.1.1.val+1)) :
        IsProbabilityMeasure (startOneTripleMeasure (V k j i) (κ k) (L k) (R k)) :=
      start_one_triple_probability _ _ _ _ ((h₀ k).trans (h₁ k)) (hκ k) (hm k j i)
    unfold ν; infer_instance
  haveI (k : ℕ) : IsProbabilityMeasure (ζ k) :=
    finite_path_mixture_prob (wt k) (ν k) (hw₀ k) (hsum k)
  let ρ (k) : ProbabilityMeasure (Sigma (Ω k)) := ⟨ζ k,inferInstance⟩
  let box (k) := Ioc (a k) (b k) ×ˢ Ioc (f k) (g k)
  have hWm (k) (z : ℝ × ℝ) : Measurable (W k z) :=
    (strict_slot_read_measurable (fun j : I k => j.1.1.val+1) z.1 z.2
      (fun j => slotScore (V k j) (baseA k j.1))).1.prodMk
        (strict_slot_read_measurable (fun j : I k => j.1.1.val+1) z.1 z.2
          (fun j => slotScore (V k j) (baseB k j.1))).2
  let π (x : EuclideanSpace ℝ (Fin q)) := (inner ℝ u x,inner ℝ w x)
  have hπ : Continuous π := (continuous_const.inner continuous_id).prodMk
    (continuous_const.inner continuous_id)
  have hlaw (k) : (ρ k).map (W k (0,0)) = (disjointScoreLaw (hqd k) (v k)).map π := by
    have horder (F' : (P k ≃ Fin (N k)) → ℝ) : Measurable (F' ∘ order k) := by
      refine (measurable_sigma_path_iff _).mpr fun j => ?_
      let Z (σ : Fin j.1.1.val → StartLetters) := F' ((permuteMarkedPositions (slot k j.1.1) σ).trans j.1.2)
      exact (measurable_of_finite Z).comp (Measurable.of_eval fun i =>
        (strict_read_orientation_measurable 0 0).comp (measurable_pi_apply i.succ))
    let Z (x : Sigma (Ω k)) := (WithLp.toLp 2 (fun i => Window.score (v k)
      ((rows k i).image ((e k).symm.trans (order k x)))) : EuclideanSpace ℝ (Fin q))
    have hZm : Measurable Z := by
      refine (measurable_sigma_path_iff _).mpr fun j => ?_
      let Z' (σ : Fin j.1.1.val → StartLetters) := (WithLp.toLp 2 (fun i => Window.score (v k)
        ((rows k i).image ((e k).symm.trans ((permuteMarkedPositions (slot k j.1.1) σ).trans j.1.2)))) :
          EuclideanSpace ℝ (Fin q))
      exact (measurable_of_finite Z').comp (Measurable.of_eval fun i =>
        (strict_read_orientation_measurable 0 0).comp (measurable_pi_apply i.succ))
    have hZ : (ρ k).map Z = disjointScoreLaw (hqd k) (v k) :=
      uniform_order_score_law (hqd k) (v k) (ρ k) (order k) (e k) (rows k) (hrow k)
        (reset_zero_order_uniform (coin k) (hcoin k) (hc₁ k) (v k) (l k) (κ k) (L k) (R k) (hl' k) (hκ k)
          (slot k) (h₀ k) (h₁ k) (fun n p => hm k ((n,p),q₀ k))) horder
    have hW : W k (0,0) = π ∘ Z := funext (hzero k)
    rw [← hZ,hW]
    apply Subtype.ext
    exact (Measure.map_map hπ.measurable hZm).symm
  have hlim₀ : Tendsto (fun k => (ρ k).map (W k (0,0))) atTop
      (𝓝 (⟨(gaussianReal 0 (‖u‖^2).toNNReal).prod (gaussianReal 0 (‖w‖^2).toNNReal),
        inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
    simp_rw [hlaw]
    refine disjoint_row_scores_orthogonal_limit q N d v hqd (fun k => by have := hN k; omega) hd hv
      ?_ hratio (normalized_max_limit N v τ hτ hmax ht) u w huw
    intro k
    have h₂ : (1:ℝ) < N k := by exact_mod_cast (show 1 < N k by have := hN k; omega)
    rw [hn k,div_self (by linarith)]
  have hinside (k) (z : ℝ × ℝ) (hz : z ∈ box k) :
      z.1 ∈ Icc (L k) (R k) ∧ z.1+z.2 ∈ Icc (L k) (R k) :=
    ⟨⟨(hbox k).1.trans hz.1.1.le,hz.1.2.trans (hbox k).2.1⟩,
      ⟨(hbox k).2.2.1.trans (add_le_add hz.1.1.le hz.2.1.le),
        (add_le_add hz.1.2 hz.2.2).trans (hbox k).2.2.2⟩⟩
  have hest : ∀ z : ℝ × ℝ, ∀ᶠ k in atTop,
        let A := fun x => (W k z x).1-(W k (0,0) x).1+z.1
        let B := fun x => (W k z x).1+(W k z x).2-((W k (0,0) x).1+(W k (0,0) x).2)+(z.1+z.2)
        Integrable (fun x => (A x)^2) (ζ k) ∧ Integrable (fun x => (B x)^2) (ζ k) ∧
        (∫ x, (A x)^2 ∂ζ k) ≤ 48*τ k*|z.1|+(582/c)*(τ k)^2*z.1^2 ∧
        (∫ x, (B x)^2 ∂ζ k) ≤ 48*τ k*|z.1+z.2|+(582/c)*(τ k)^2*(z.1+z.2)^2 := by
    intro z
    filter_upwards [hex z.1 z.2] with k hk
    let E (b : Bool) (s : ℝ) (x : Sigma (Ω k)) :=
      ∑ i, edgeReading (V k x.1 i) b s (x.2 i)
    let Δ (b : Bool) (s : ℝ) (x : Sigma (Ω k)) := (E b s x-E b 0 x+s)^2
    have hE (p : Bool) (s : ℝ) (hs : s ∈ Icc (L k) (R k)) :
        Integrable (Δ p s) (ζ k) ∧
        (∫ x, Δ p s x ∂ζ k) ≤ 48*τ k*|s|+(582/c)*(τ k)^2*s^2 := by
      have he (t : ℝ) : ClipBound univ (E p t) :=
        sigma_clip_bound _ (fun j => edge_sum_regular (V k j) p t)
      have hs' : ClipBound univ (fun _ : Sigma (Ω k) => -s) :=
        ⟨measurable_const,|-s|,abs_nonneg _,fun _ _ => le_rfl⟩
      have he' := ((he s).sub (he 0)).sub hs'
      refine ⟨?_,reset_edge_translation (coin k) (hcoin k) (hc₁ k) (v k) (τ k) (d k) (l k) c (L k) (R k) s p
        (hτ k).le (hd' k) hc (hl k) (hmax k) (hv k) (hn' k) (hN' k) (slot k)
        (h₀ k) (h₁ k) hs (fun n p => hm k ((n,p),q₀ k))⟩
      simpa only [Δ,sub_neg_eq_add,sq] using (he'.mul he').all_integrable (ζ k)
    have hfirst (s : ℝ × ℝ) (x) : (W k s x).1 = baseA k x.1.1+E false s.1 x := by
      simp [W,X,slotScore,E,edgeReading]
    have hboth (s : ℝ × ℝ) (x) : (W k s x).1+(W k s x).2 =
        baseA k x.1.1+baseB k x.1.1+E true (s.1+s.2) x :=
      edge_pair_sum (V k x.1) _ _ _ _ x.2
    have h1 (x) : ((W k z x).1-(W k (0,0) x).1+z.1)^2 = Δ false z.1 x := by
      rw [hfirst,hfirst,add_sub_add_left_eq_sub]
    have h2 (x) : ((W k z x).1+(W k z x).2-((W k (0,0) x).1+(W k (0,0) x).2)+
        (z.1+z.2))^2 = Δ true (z.1+z.2) x := by
      rw [hboth,hboth,add_sub_add_left_eq_sub,show (0:ℝ)+0 = 0 by ring]
    have ha' := hE false z.1 (hinside k z hk).1
    have hb' := hE true (z.1+z.2) (hinside k z hk).2
    dsimp only
    simp_rw [h1,h2]
    exact ⟨ha'.1,hb'.1,ha'.2,hb'.2⟩
  refine ⟨fun k => inferInstance,hWm,?_,hest⟩
  intro z
  exact translated_edge_pair_limit ρ (fun k => W k z) (fun k => W k (0,0))
    (fun k => hWm k z) (fun k => hWm k (0,0)) _ _ z.1 z.2 c τ ht hlim₀ (hest z)
end
end WindowMerge
