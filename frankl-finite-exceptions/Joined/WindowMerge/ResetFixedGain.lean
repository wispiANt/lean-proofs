module

public import Joined.WindowMerge.EdgePairLimit
public import Joined.WindowMerge.GainCorrection
public import Joined.WindowMerge.GaussianGain
public import Joined.WindowMerge.OrthogonalGaussian
public import Joined.WindowMerge.ResetPairLaw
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

private theorem cubic_limit_transfer (N : ℕ → ℕ) (τ D C J : ℕ → ℝ)
    (hN : ∀ k, 0 < (N k:ℝ)) (ht : ∀ k, 0 < τ k)
    (hi : Tendsto (fun k => 1/(N k:ℝ)) atTop (𝓝 0))
    (hb : ∀ k, |C k-J k| ≤ 6*τ k/(N k:ℝ))
    (hl : Tendsto (fun k => (D k-C k)/τ k) atTop (𝓝 0)) :
    Tendsto (fun k => (D k-J k)/τ k) atTop (𝓝 0) := by
  have he : Tendsto (fun k => (C k-J k)/τ k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) ?_
      (show Tendsto (fun k => 6*(1/(N k:ℝ))) atTop (𝓝 0) by simpa using hi.const_mul 6)
    intro k
    rw [abs_div,abs_of_pos (ht k)]
    refine (div_le_div_of_nonneg_right (hb k) (ht k).le).trans ?_
    have := ht k
    have := hN k
    apply le_of_eq
    field_simp
  simpa only [← add_div,sub_add_sub_cancel,add_zero] using hl.add he

private theorem binary_disagreement (p q : Prop) [Decidable p] [Decidable q] :
    (¬(p ↔ q)) ↔ (if p then (1:ℝ) else 0) ≠ (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

set_option maxHeartbeats 4800000 in
open scoped Classical InnerProductSpace in
open Filter Topology ProbabilityTheory in
theorem reset_fixed_gain {P : ℕ → Type*} [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)]
    {Coin : ℕ → Type*} [∀ k, Fintype (Coin k)] (coin : ∀ k, Coin k → ℝ)
    (hcoin : ∀ k x, 0 ≤ coin k x) (hc₁ : ∀ k, ∑ x, coin k x = 1)
    (q : ℕ) (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (e : ∀ k, P k ≃ Fin (N k)) (rows : ∀ k, Fin q → Window.Row (N k))
    (hrow : ∀ k, rows k ∈ Window.disjointRows (N k) (d k) q)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 6 ≤ N k) (hd : ∀ k, 0 < d k)
    (r τ l L R a b f g : ℕ → ℝ) (c h M : ℝ)
    (hc : 0 < c) (hh : 2 < h) (hM : 0 ≤ M)
    (hr : ∀ k, 0 < r k) (hrd : ∀ k, (N k : ℝ) = r k * d k)
    (hv : ∀ k, Window.Centered (v k))
    (hn : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2) = (N k:ℝ)-1)
    (hratio : Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0))
    (hτ : ∀ k, 0 < τ k) (hmax : ∀ k i, |v k i| ≤ τ k)
    (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ k, c*d k ≤ l k)
    (slot : ∀ k (n : Fin (⌊l k+l k⌋₊+1)), Fin n.val × Fin 3 ↪ P k)
    (h₀ : ∀ k, L k ≤ 0) (h₁ : ∀ k, 0 ≤ R k)
    (ha : ∀ k, a k ≤ b k) (hf : ∀ k, f k ≤ g k)
    (hbox : ∀ k, L k ≤ a k ∧ b k ≤ R k ∧ L k ≤ a k+f k ∧ b k+g k ≤ R k)
    (hex : ∀ s t : ℝ, ∀ᶠ k in atTop, s ∈ Ioc (a k) (b k) ∧ t ∈ Ioc (f k) (g k))
    (hclip : ∀ k, ∀ s ∈ Ioc (a k) (b k), ∀ t ∈ Ioc (f k) (g k),
      (d k:ℝ)/l k*(|s|+|t|)*(2*τ k) ≤ 3/100)
    (u w : EuclideanSpace ℝ (Fin q)) (huw : inner ℝ u w = 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    let I (k : ℕ) := (Fin (⌊l k+l k⌋₊+1) × (P k ≃ Fin (N k))) × Coin k
    let Ω (k : ℕ) (j : I k) := Fin (j.1.1.val+1) → StartOneTriple
    let wt (k : ℕ) (j : I k) := resetCountMass (l k) j.1.1 / Fintype.card (P k ≃ Fin (N k)) * coin k j.2
    let V (k : ℕ) (j : I k) := paddedScores (slot k j.1.1) j.1.2 (v k)
    let κ (k : ℕ) := (d k:ℝ)/l k
    let ν (k : ℕ) (j : I k) := Measure.pi (fun i => startOneTripleMeasure (V k j i) (κ k) (L k) (R k))
    let ζ (k : ℕ) := finitePathMixture (wt k) (ν k)
    ∀ (A B : ∀ k (j : I k), (Fin (j.1.1.val+1) → Fin 3) → Prop)
      (baseA baseB : ∀ k, Fin (⌊l k+l k⌋₊+1) × (P k ≃ Fin (N k)) → ℝ),
    (∀ k j i, ∀ o : StartLetters,
      0 ≤ startUnmarkedMass (V k j i) (κ k) (L k) (R k) (o 0) (o 1) (o 2)) →
    (∀ k (j : I k), ∀ x y : Fin (j.1.1.val+1) → Fin 3,
      (∀ i, x i = y i ∨ V k j i (x i) < V k j i (y i)) → A k j x → A k j y) →
    (∀ k (j : I k), ∀ x y : Fin (j.1.1.val+1) → Fin 3,
      (∀ i, x i = y i ∨ V k j i (x i) < V k j i (y i)) → B k j x → B k j y) →
    let T (k : ℕ) (x : Sigma (Ω k)) := actualStartCutoff (A k x.1) x.2 (a k) (b k)
    let H (k : ℕ) (x : Sigma (Ω k)) (s : ℝ) := parentClipCutoff
      (fun t => B k x.1 (fun i => startOneTripleBStrict s (x.2 i) t)) (f k) (g k)
    let Q (k : ℕ) (x : Sigma (Ω k)) := H k x (a k)
    let S (k : ℕ) (x : Sigma (Ω k)) := T k x + H k x (T k x)
    let X (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleAStrict (x.2 i) z.1
    let Y (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleBStrict z.1 (x.2 i) z.2
    let W (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) :=
      (slotScore (V k x.1) (baseA k x.1.1) (X k z x),slotScore (V k x.1) (baseB k x.1.1) (Y k z x))
    let order (k : ℕ) (x : Sigma (Ω k)) := (permuteMarkedPositions (slot k x.1.1.1)
      (fun i => strictReadOrientation 0 0 (x.2 i.succ))).trans x.1.1.2
    (∀ k x, let Z := (WithLp.toLp 2 (fun i => Window.score (v k)
      ((rows k i).image ((e k).symm.trans (order k x)))) : EuclideanSpace ℝ (Fin q))
      W k (0,0) x = (inner ℝ u Z,inner ℝ w Z)) →
    (∀ k, (∫ x, |T k x|^h ∂ζ k) ≤ M) →
    (∀ k, (∫ x, |Q k x|^h ∂ζ k) ≤ M) →
    (∀ z, Tendsto (fun k => (ζ k).real {x | ¬(A k x.1 (X k z x) ↔ 0 ≤ (W k z x).1)})
      atTop (𝓝 0)) →
    (∀ z, Tendsto (fun k => (ζ k).real {x | ¬(B k x.1 (Y k z x) ↔ 0 ≤ (W k z x).2)})
      atTop (𝓝 0)) →
    Tendsto (fun k => ((∫ x, S k x ∂ζ k)-(∫ x, T k x ∂ζ k)-(∫ x, Q k x ∂ζ k)-
      (scoreM (r k) (v k)-scoreJ (r k) (v k))/2)/τ k) atTop (𝓝 0) := by
  intro I Ω wt V κ ν ζ A B baseA baseB hm hA hB T H Q S X Y W order hzero hT hQ hAX hBY
  haveI (k : ℕ) : Nonempty (P k ≃ Fin (N k)) := ⟨e k⟩
  have hd' (k) : 0 < (d k:ℝ) := by exact_mod_cast hd k
  have hn' (k) : (d k:ℝ)*(∑ i, (v k i)^2) = (Fintype.card (Fin (N k)):ℝ)-1 := by
    simpa using hn k
  have hN' (k) : 6 ≤ Fintype.card (Fin (N k)) := by simpa using hN k
  have hN₀ (k) : 0 < (N k:ℝ) := by exact_mod_cast (show 0 < N k by have := hN k; omega)
  have hl' (k) : 0 < l k := (mul_pos hc (hd' k)).trans_le (hl k)
  have hκ (k) : 0 ≤ κ k := div_nonneg (hd' k).le (hl' k).le
  have hκ' (k) : κ k ≤ 1/c := by
    rw [show κ k = (d k:ℝ)/l k by rfl,div_le_div_iff₀ (hl' k) hc]
    linarith [hl k]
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
  let m (k) (j : I k) := j.1.1.val
  let F (k) (j : I k) (x : Fin (j.1.1.val+1) → Fin 3) : ℝ := if A k j x then 1 else 0
  let G (k) (j : I k) (x : Fin (j.1.1.val+1) → Fin 3) : ℝ := if B k j x then 1 else 0
  let box (k) := Ioc (a k) (b k) ×ˢ Ioc (f k) (g k)
  let D (k) := (box k).indicator (fun z =>
    ∑ j, wt k j*slotBilinear (V k j) (κ k) z.1 z.2 (F k j) (G k j))
  let C (k) := (d k:ℝ)*tripleMean (v k)
  let J (k) := (scoreM (r k) (v k)-scoreJ (r k) (v k))/2
  have hV (k) (j : I k) i p : |V k j i p| ≤ τ k := by
    cases i using Fin.cases with
    | zero => simpa [V,paddedScores] using (hτ k).le
    | succ i => simpa [V,paddedScores] using hmax k (j.1.2 (slot k j.1.1 (i,p)))
  have hdata (k) : Measurable (D k) ∧
      (∀ z, |D k z| ≤ 320*κ k*τ k*measuredCutoffSpread (ζ k) (T k) z.1*
        measuredCutoffSpread (ζ k) (Q k) z.2) ∧
      (∫ x, S k x ∂ζ k)-(∫ x, T k x ∂ζ k)-(∫ x, Q k x ∂ζ k) =
        ∫ z, D k z ∂(volume.prod volume) :=
    (shifted_gain_integral (m k) (wt k) (hsum k) (V k) (κ k) (L k) (R k) (a k) (b k)
      (f k) (g k) (A k) (B k) (τ k) h (hw₀ k) hh (hτ k).le (hV k) (hclip k)
      ((h₀ k).trans (h₁ k)) (hκ k) (ha k) (hf k) (hbox k).1 (hbox k).2.1 (hbox k).2.2.1
      (hbox k).2.2.2 (hm k) (hA k) (hB k)).2
  have hcor (k) : |C k-J k| ≤ 6*τ k/(N k:ℝ) := by
    have hn₄ : 4 ≤ (Fintype.card (Fin (N k)):ℝ) := by
      exact_mod_cast (show 4 ≤ Fintype.card (Fin (N k)) by have := hN' k; omega)
    simpa only [Fintype.card_fin] using (gain_cubic_correction (r k) (d k) (τ k) (v k)
      hn₄ (by simpa using hrd k) (hr k) (hd' k) (hv k) (hn' k) (hτ k).le (hmax k)).2.2
  have hC (k) : |C k| ≤ 4*τ k := by
    let emb : Fin 3 ↪ Fin (N k) := Fin.castLEEmb (by have := hN k; omega)
    have hi := (orientation_cubic_moments emb (v k) (τ k) (d k) (hτ k).le (hd' k)
      (hmax k) (hv k) (hn' k)).2.1
    rw [show C k = (d k:ℝ)*tripleMean (v k) by rfl,abs_mul,abs_of_pos (hd' k),mul_comm]
    exact (le_div_iff₀ (hd' k)).mp hi
  have hi : Tendsto (fun k => 1/(N k:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => div_nonneg zero_le_one (hN₀ k).le)
      (fun k => div_le_div_of_nonneg_right (by exact_mod_cast hd k) (hN₀ k).le) hratio
  have hcut k j := actual_clip_pair_measurable (A k j) (B k j) (a k) (b k) (f k) (g k)
    (ha k) (hf k)
  have hTm (k) : Measurable (T k) := (measurable_sigma_path_iff _).mpr (fun j => (hcut k j).1)
  have hQm (k) : Measurable (Q k) := (measurable_sigma_path_iff _).mpr
    (fun j => ((hcut k j).2 (fun _ => a k) measurable_const).2)
  have hp : Continuous (fun x : ℝ => |x|^h) := continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  obtain ⟨_,hWm,hlim,_⟩ := reset_pair_law coin hcoin hc₁ q N d v e rows hrow hqd hN hd τ l L R a b f g c hc
    hv hn hratio hτ hmax ht hl slot h₀ h₁ hbox hex u w huw hu hw baseA baseB hm hzero
  have hinside (k) (z : ℝ × ℝ) (hz : z ∈ box k) :
      z.1 ∈ Icc (L k) (R k) ∧ z.1+z.2 ∈ Icc (L k) (R k) :=
    ⟨⟨(hbox k).1.trans hz.1.1.le,hz.1.2.trans (hbox k).2.1⟩,
      ⟨(hbox k).2.2.1.trans (add_le_add hz.1.1.le hz.2.1.le),
        (add_le_add hz.1.2 hz.2.2).trans (hbox k).2.2.2⟩⟩
  let F' (k) (z : ℝ × ℝ) (x : Sigma (Ω k)) := F k x.1 (X k z x)
  let G' (k) (z : ℝ × ℝ) (x : Sigma (Ω k)) := G k x.1 (Y k z x)
  have hga : Tendsto (fun k => ((∫ z, D k z ∂(volume.prod volume))-C k)/τ k) atTop (𝓝 0) := by
    refine measured_gaussian_gain ζ ζ T Q hTm hQm h M (320*(1/c)) hh hM (by positivity)
      τ hτ ?_ ?_ D (fun k => (hdata k).1) ?_ C 4 (by norm_num) hC
      (fun k _ => ρ k) W F' G' hWm ?_ ?_ ?_ ?_ (‖u‖^2).toNNReal (‖w‖^2).toNNReal
      (by positivity) (by positivity) hlim ht (80*(1/c)) (by positivity) ?_
    · intro k
      exact ⟨(ClipBound.continuous_read univ (a k) (b k) _ hp _ (hTm k)
        (fun _ _ => parent_clip_cutoff_mem _ _ _ (ha k))).all_integrable _,hT k⟩
    · intro k
      exact ⟨(ClipBound.continuous_read univ (f k) (g k) _ hp _ (hQm k)
        (fun _ _ => parent_clip_cutoff_mem _ _ _ (hf k))).all_integrable _,hQ k⟩
    · intro k z
      refine ((hdata k).2.1 z).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hκ' k) (by norm_num)) (hτ k).le) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    · intro k z x
      unfold F' F
      split <;> simp
    · intro k z x
      unfold G' G
      split <;> simp
    · intro z
      refine (hAX z).congr' (Eventually.of_forall fun k => ?_)
      change (ζ k).real _ = (ζ k).real _
      congr 1
      ext x
      simp only [mem_ofPred,F',F]
      exact binary_disagreement _ _
    · intro z
      refine (hBY z).congr' (Eventually.of_forall fun k => ?_)
      change (ζ k).real _ = (ζ k).real _
      congr 1
      ext x
      simp only [mem_ofPred,G',G]
      exact binary_disagreement _ _
    · intro φ M' D' hφ hφ' hm' hd₁ hder hlip
      refine ⟨192*D'*M'+Real.sqrt (9312/c)*M'^2,fun z => ?_⟩
      filter_upwards [hex z.1 z.2] with k hk
      obtain ⟨hs,hz⟩ := hinside k z hk
      unfold D
      rw [indicator_of_mem (show z ∈ box k from hk)]
      have htest := reset_test_kernel (coin k) (hcoin k) (hc₁ k) (v k) (τ k) (d k) (l k) c (L k) (R k) z.1 z.2
        (hτ k).le (hd' k) hc (hl k) (hmax k) (hv k) (hn' k) (hN' k) (slot k)
        hs.1 hs.2 hz.1 hz.2 (hclip k z.1 hk.1 z.2 hk.2) (fun n p => hm k ((n,p),q₀ k))
        φ hφ M' D' hder hlip hm' hd₁ (fun x => by rw [abs_of_nonneg (hφ' x).1]; exact (hφ' x).2)
        (baseA k) (baseB k) (F k) (G k) (by intros; unfold F; split <;> simp)
        (by intros; unfold G; split <;> simp)
      exact htest.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hκ' k) (by norm_num)) (hτ k).le)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) le_rfl)
  simp_rw [fun k => (hdata k).2.2]
  exact cubic_limit_transfer N τ _ C J hN₀ hτ hi hcor hga
end
end WindowMerge
