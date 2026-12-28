module

public import Joined.WindowMerge.ChildScoreCap
public import Joined.WindowMerge.ResetSupport
public import Joined.WindowMerge.TiltedControls

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology InnerProductSpace
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

set_option maxHeartbeats 5200000 in
open scoped Classical InnerProductSpace in
open Filter Topology ProbabilityTheory in
theorem reset_score_cap {P : ℕ → Type*} [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)]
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
    (ha : ∀ k, a k = -b k) (hf : ∀ k, f k = -g k)
    (hb : ∀ k, 0 ≤ b k) (hg : ∀ k, 0 ≤ g k)
    (p m : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hm : 1 ≤ m)
    (gain err : ℕ → ℝ → ℝ) (scores : ℕ → Finset ℝ)
    (he : ∀ k, Measurable (err k)) (he₀ : ∀ k z, 0 ≤ err k z) (hg₀ : ∀ k z, 0 ≤ gain k z)
    (hi : ∀ k, Integrable (fun z => (1+|z|^p)*(gain k z+err k z)))
    (hgain : ∀ k, Measurable (gain k))
    (hcost : Tendsto (fun k => ∫ z, (1+|z|^p)*(gain k z+err k z)) atTop (𝓝 0))
    (u w : EuclideanSpace ℝ (Fin q)) (huw : inner ℝ u w = 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (hm' : m.toNNReal = (‖u‖^2).toNNReal+(‖w‖^2).toNNReal) :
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
      (fun t => B k x.1 (fun i => startOneTripleBStrict (max (a k) (min s (b k))) (x.2 i) t))
        (f k) (g k)
    let S (k : ℕ) (x : Sigma (Ω k)) := T k x+H k x (T k x)
    let X (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleAStrict (x.2 i) z.1
    let Y (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) := fun i => startOneTripleBStrict z.1 (x.2 i) z.2
    let W (k : ℕ) (z : ℝ × ℝ) (x : Sigma (Ω k)) :=
      (slotScore (V k x.1) (baseA k x.1.1) (X k z x),slotScore (V k x.1) (baseB k x.1.1) (Y k z x))
    let order (k : ℕ) (x : Sigma (Ω k)) := (permuteMarkedPositions (slot k x.1.1.1)
      (fun i => strictReadOrientation 0 0 (x.2 i.succ))).trans x.1.1.2
    (∀ k x, let Z := (WithLp.toLp 2 (fun i => Window.score (v k)
      ((rows k i).image ((e k).symm.trans (order k x)))) : EuclideanSpace ℝ (Fin q))
      W k (0,0) x = (inner ℝ u Z,inner ℝ w Z)) →
    (∀ z, Tendsto (fun k => (ζ k).real {x | ¬(A k x.1 (X k z x) ↔ 0 ≤ (W k z x).1)})
      atTop (𝓝 0)) →
    (∀ z, Tendsto (fun k => (ζ k).real {x | ¬(B k x.1 (Y k z x) ↔ 0 ≤ (W k z x).2)})
      atTop (𝓝 0)) →
    (∀ ε > 0, ∀ᶠ D : ℝ in atTop, ∀ᶠ k in atTop,
      (∫ x, if D < |T k x| then |T k x|^p else 0 ∂ζ k) ≤ ε) →
    (∀ ε > 0, ∀ᶠ D : ℝ in atTop, ∀ᶠ k in atTop,
      (∫ x, if D < |H k x 0| then |H k x 0|^p else 0 ∂ζ k) ≤ ε) →
    let U (k) := b k+g k
    let Z (k) (x : Sigma (Ω k)) := (W k (0,0) x).1+(W k (0,0) x).2
    let target (k) := (∫ x, S k x ∂ζ k)+(∫ z in -U k..U k, gain k z-err k z)
    ∀ (J₀ : ∀ k, Sigma (Ω k) → ℝ → Prop) (D : ∀ k, Sigma (Ω k) → ℝ → ℝ),
    (∀ k z, Measurable (fun x => D k x z)) →
    (∀ k x, Antitone (J₀ k x)) → (∀ k x, Antitone (D k x)) →
    (∀ k z, MeasurableSet {x | J₀ k x z}) → (∀ k x z, D k x z ∈ scores k) →
    (∀ k x z, J₀ k x z → -m ≤ D k x z) →
    (∀ k z, ∀ᵐ x ∂ζ k, D k x z = (W k (z,0) x).1+(W k (z,0) x).2) →
    (∀ k, ∃ K i o : ℕ, ∃ H cl : ℝ,
      Nonempty (PoolPositions K (Fin i) (Fin o) ≃ Fin (N k)) ∧
      12 ≤ N k ∧ 0 ≤ H ∧ 0 < cl ∧ l k = cl*m*d k ∧ ((K+i : ℕ) : ℝ) = m*d k ∧
      m*d k < N k ∧ 4*τ k ≤ 1 ∧ ⌊l k+l k⌋₊ ≤ K ∧ 4*⌊l k+l k⌋₊ ≤ N k ∧
      U k ≤ 4*m*H ∧ H*τ k ≤ cl/64 ∧ H*τ k ≤ 1 ∧ 16*H^2 ≤ cl*d k ∧
      ∀ z, |z| ≤ U k → ∀ F : ℝ → ℝ, (∫ x, F (D k x z) ∂ζ k) =
        tiltedPoolExpect (K := K) (I := Fin i) (O := Fin o) (v k) (l k) (-z*d k)
          (fun S => F (∑ j ∈ S, v k j))) →
    (∀ k z, |z| ≤ U k → measuredCutoffTail (ζ k) (S k) z+(gain k z-err k z) ≤
      measuredCutoffTail (ζ k) (fun x => parentClipCutoff (J₀ k x) (-U k) (U k)) z) →
    (∀ k z, |z| ≤ U k → (ζ k).real {x | z ≤ S k x ∧ ¬ J₀ k x z} ≤ err k z) →
    ∃ (θ : ℕ → ℝ) (coin : ℕ → unitInterval),
      let η (n : ℕ) := (ζ n).prod (bernoulliMeasure true false (coin n))
      let F (n : ℕ) (x : Sigma (Ω n) × Bool) := scoreTieTest (J₀ n x.1) (D n x.1) (-θ n) x.2
      let J (n : ℕ) (x : Sigma (Ω n) × Bool) := parentClipCutoff (F n x) (-U n) (U n)
      let C := (32*(3+48*Real.exp 4))^2
      (∀ n, θ n ≤ m ∧ Measurable (J n) ∧ (∀ x, Antitone (F n x)) ∧
        (∀ x y c z, (J₀ n x z → J₀ n y z) → D n x z ≤ D n y z → F n (x,c) z → F n (y,c) z)) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
      Tendsto (fun n => ∫ x, |J n x-Z n x.1|^p ∂η n) atTop (𝓝 0) ∧
      (∀ z, Tendsto (fun n => (η n).real {x | ¬ (F n x z ↔ 0 ≤ D n x.1 z)}) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, (∫ x, J n x ∂η n) = target n ∧
        (∫ x, (J n x-target n)^2 ∂η n) ≤ C*m ∧
        (∫ x, |J n x-target n|^p ∂η n)^(2/p) ≤ C*m := by
  intro I Ω wt V κ ν ζ A B baseA baseB hmass hA hB T H S X Y W order hzero hAX hBY
    huiX huiY U Z target J₀ D hDm hJ hD hJm hscore hpass heq hpool hdiff hfail
  obtain ⟨hprob,hWm,hlim,hest⟩ := reset_pair_law coin hcoin hc₁ q N d v e rows hrow hqd hN hd τ l L R a b f g c hc
    hv hn hratio hτ hmax ht hl slot h₀ h₁ hbox hex u w huw hu hw baseA baseB hmass hzero
  haveI (k : ℕ) : IsProbabilityMeasure (ζ k) := hprob k
  let ρ (k) : ProbabilityMeasure (Sigma (Ω k)) := ⟨ζ k,hprob k⟩
  let M (k) (j : I k) := j.1.1.val
  haveI (k : ℕ) : Nonempty (P k ≃ Fin (N k)) := ⟨e k⟩
  have hd' (k) : 0 < (d k:ℝ) := by exact_mod_cast hd k
  have hl' (k) : 0 < l k := (mul_pos hc (hd' k)).trans_le (hl k)
  have hκ (k) : 0 ≤ κ k := div_nonneg (hd' k).le (hl' k).le
  have hw₀ (k) (j : I k) : 0 ≤ wt k j :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg _ (hl' k).le j.1.1) (by positivity)) (hcoin k _)
  have hsum (k) : ∑ j, wt k j = 1 := by
    exact private_reset_mass (J := P k ≃ Fin (N k)) (l k) (coin k) (hc₁ k)
  let q₀ (k) := Classical.choice (private_nonempty (coin k) (hc₁ k))
  have hab (k) : a k ≤ b k := by rw [ha]; exact neg_le_self (hb k)
  have hfg (k) : f k ≤ g k := by rw [hf]; exact neg_le_self (hg k)
  have hcut k j := actual_clip_pair_measurable (A k j) (B k j) (a k) (b k) (f k) (g k)
    (hab k) (hfg k)
  have hT (k) : Measurable (T k) := (measurable_sigma_path_iff _).mpr (fun j => (hcut k j).1)
  have hS (k) : Measurable (S k) := by
    apply (measurable_sigma_path_iff _).2
    intro j
    have hx := (hcut k j).1
    exact hx.add ((hcut k j).2 _
      (measurable_const.max (hx.min measurable_const))).2
  have hrel (k) := relative_cutoff_law (M k) (wt k) (hsum k) (hw₀ k) (V k) (κ k) (L k) (R k)
    (a k) (b k) (f k) (g k) (B k) (hbox k).1 (hbox k).2.1 (hbox k).2.2.1 (hbox k).2.2.2
    (by rw [ha]; exact neg_nonpos.mpr (hb k)) (hb k) (hfg k) (hκ k) (hmass k) (hB k)
  have hU : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hex z 0] with k hk
    exact hk.1.2.trans (le_add_of_nonneg_right (hg k))
  have hsize (k) : ∀ᵐ x ∂ζ k, ∀ s, |T k x|+|H k x s| ≤ U k := by
    apply ae_of_all
    intro x s
    have hx : T k x ∈ Icc (a k) (b k) := parent_clip_cutoff_mem _ _ _ (hab k)
    have hy : H k x s ∈ Icc (f k) (g k) := parent_clip_cutoff_mem _ _ _ (hfg k)
    rw [ha] at hx
    rw [hf] at hy
    exact add_le_add (abs_le.mpr hx) (abs_le.mpr hy)
  have hbound (k) : ∃ C : ℝ, ∀ᵐ x ∂ζ k, |Z k x| ≤ C := by
    refine ⟨∑ r ∈ scores k, |r|,?_⟩
    filter_upwards [heq k 0] with x hx
    change D k x 0 = Z k x at hx
    rw [← hx]
    exact Finset.single_le_sum (f := fun r : ℝ => |r|) (fun _ _ => abs_nonneg _) (hscore k x 0)
  have hcontrols (k) : (∫ x, (Z k x)^4 ∂ζ k) ≤ 48*Real.exp 4*m^2 ∧
      ∀ z, |z| ≤ U k → (ζ k).real {x | |z|/2 ≤ |D k x z+z|} ≤
        4*Real.exp (-((|z|/2)^2)/(144*m)) := by
    obtain ⟨K,i,o,H₀,cl,hne,hN',hH,hcl,hcl',hsize,hsm,ht',hK,hcap,hU',hs,hs',hv',hlaw⟩ := hpool k
    haveI := hne
    have h := tilted_score_controls (K := K) (I := Fin i) (O := Fin o)
      (ζ k) (D k) (v k) (l k) m (d k) (τ k) H₀ cl (U k) hN' hm (hd' k) (hτ k).le hH
      hcl hcl' (by simpa using hsize) hsm (hmax k) (hv k) (hn k) ht' hK hcap (add_nonneg (hb k) (hg k))
      hU' hs hs' hv' (hDm k) hlaw
    refine ⟨le_trans (le_of_eq (integral_congr_ae ?_)) h.1,h.2⟩
    filter_upwards [heq k 0] with x hx
    exact congrArg (fun y : ℝ => y^4) hx.symm
  have hlim₀ := hlim (0,0)
  simp only [neg_zero] at hlim₀
  have hpos : (‖u‖^2).toNNReal+(‖w‖^2).toNNReal ≠ 0 := by
    rw [← hm']
    exact ne_of_gt (Real.toNNReal_pos.mpr (by linarith))
  let F (k) (x : Sigma (Ω k)) (s : ℝ) := (W k (s,0) x).1
  have hsur (k) (s t) (hs : s ∈ Ioc (a k) (b k)) (ht : t ∈ Ioc (f k) (g k)) :=
    mixture_cutoff_survival (M k) (wt k) (V k) (κ k) (L k) (R k) (a k) (b k) (f k) (g k)
      (A k) (B k) ((h₀ k).trans (h₁ k)) (hκ k) (hmass k) (hA k) (hB k) s t hs ht
  refine child_score_cap ρ _ _ hpos (fun k x => (W k (0,0) x).1) (fun k x => (W k (0,0) x).2)
    T H D F U J₀ scores gain err p m hp hp' hm hm' (fun k => hWm k (0,0)) hlim₀ hT
    (fun k => (hrel k).2.1) hS hU (fun k => add_nonneg (hb k) (hg k))
    hDm hJ hD hJm hscore hpass he he₀ hg₀ hi hgain hcost hsize (fun k => (hrel k).1)
    (fun k => (hrel k).2.2) hbound (fun k => (hcontrols k).1) hdiff ?_ ?_ ?_ hfail ?_ (fun k => (hcontrols k).2) huiX huiY
  · intro s δ hδ
    have h := square_loss_probability ζ (fun k x => (W k (s,0) x).1-(W k (0,0) x).1+s)
      τ s c ht ((hest (s,0)).mono fun _ h => ⟨h.1,h.2.2.1⟩) δ hδ
    simpa only [F,sub_sub_eq_add_sub,sub_add_eq_add_sub] using! h
  · intro s
    refine (hAX (s,0)).congr' ?_
    filter_upwards [hex s 0] with k hk
    apply measureReal_congr
    filter_upwards [hsur k s 0 hk.1 hk.2] with x hx
    have hh : s ≤ T k x ↔ A k x.1 (X k (s,0) x) := hx.1
    change (¬(A k x.1 (X k (s,0) x) ↔ 0 ≤ (W k (s,0) x).1)) ↔ ¬(s ≤ T k x ↔ 0 ≤ F k x s)
    rw [hh]
  · intro s t
    refine (hBY (s,t)).congr' ?_
    filter_upwards [hex s t] with k hk
    apply measureReal_congr
    filter_upwards [hsur k s t hk.1 hk.2,heq k (s+t)] with x hx he
    have hh : t ≤ H k x s ↔ B k x.1 (Y k (s,t) x) := by
      unfold H
      rw [min_eq_left hk.1.2,max_eq_right hk.1.1.le]
      exact hx.2
    have he' (s t : ℝ) : (W k (s,t) x).1+(W k (s,t) x).2 =
        baseA k x.1.1+baseB k x.1.1+∑ i, edgeReading (V k x.1 i) true (s+t) (x.2 i) :=
      edge_pair_sum (V k x.1) _ _ _ _ x.2
    have hD' : D k x (s+t)-F k x s = (W k (s,t) x).2 := by
      change D k x (s+t)-(W k (s,t) x).1 = _
      rw [he,he',add_zero,← he' s t,add_sub_cancel_left]
    change (¬(B k x.1 (Y k (s,t) x) ↔ 0 ≤ (W k (s,t) x).2)) ↔ ¬(t ≤ H k x s ↔ 0 ≤ D k x (s+t)-F k x s)
    rw [hh,hD']
  intro z δ hδ
  have h := square_loss_probability ζ (fun k x => (W k (z,0) x).1+(W k (z,0) x).2-
      ((W k (0,0) x).1+(W k (0,0) x).2)+(z+0)) τ (z+0) c ht
    ((hest (z,0)).mono fun _ h => ⟨h.2.1,h.2.2.2⟩) δ hδ
  refine h.congr' (Eventually.of_forall fun k => measureReal_congr ?_)
  filter_upwards [heq k z] with x hx
  simp only [hx,add_zero,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  rfl
end
end WindowMerge
