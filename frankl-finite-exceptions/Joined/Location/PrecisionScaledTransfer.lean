module

public import Joined.Location.LocationRefinedAuxiliary
public import Joined.Location.PrecisionBoundAssembly
public import Joined.Location.PrecisionTransferGeometry

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

theorem precision_expectation_mono {α : Type*} (S : Finset α) {F G : α → ℝ}
    (h : ∀ X ∈ S,F X ≤ G X) : expectation S F ≤ expectation S G := by
  unfold expectation
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem precision_expectation_congr {α : Type*} (S : Finset α) {F G : α → ℝ}
    (h : ∀ X ∈ S,F X = G X) : expectation S F = expectation S G :=
  le_antisymm (precision_expectation_mono S fun X hX => (h X hX).le)
    (precision_expectation_mono S fun X hX => (h X hX).ge)

theorem precision_rank_mean_congr {a : Parameters} (b : Split a) (j : ℤ) {F G : Test a.n}
    (h : ∀ X ∈ slice a.n a.d,F X = G X) : rankTestMean b F j = rankTestMean b G j :=
  precision_expectation_congr _ (fun X hX => h X (mem_filter.mp hX).1)

theorem precision_density_indicator {n d : ℕ} (G : Row n → Prop) [DecidablePred G] :
    expectation (slice n d) (fun X => if G X then 1 else 0) = density (slice n d) G := by
  unfold expectation density
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem precision_family_bool {n : ℕ} (D : Family n) (X : Row n) :
    (if decide (X ∈ D) then (1:ℝ) else 0) = familyTest D X := by
  unfold familyTest
  by_cases h : X ∈ D <;> simp [h]

set_option maxHeartbeats 2200000 in
/-- The joint precision transfer supplies the central clipped loss and
negative tail in the homogeneous score scale. -/
theorem location_central_precision_transfer (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ) (hB : 0 < B)
    (hS : (locationClipped hs ε v).Valid ε)
    (hVar : Tendsto (fun i => precisionPartVariance
      (width (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i))
      (s.params i).r (v i)) atTop (𝓝 0))
    (hV : ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
      Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ maxAbs (v i) ≤ B/b'.P ∧
      (1/2:ℝ)/b'.P ≤ precisionPartSlope b'.m (v i) ∧ precisionPartSlope b'.m (v i) ≤ 2/b'.P)
    (hAuxLoss : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
      let V := precisionPartVariance b'.m a.r (v i)
      let S := locationClipped hs ε v
      S.average i (fun X => |locationAuxiliaryTest s ε (K i) i X-S.threshold i X| *min 1 |S.V i X|) ≤
        C*((1+a.lam*V)/b'.P))
    (hAuxTail : ∀ δ : ℝ, 0 < δ → LittleO (fun i => let S := locationClipped hs ε v
      S.average i (fun X => if S.V i X < -δ then locationAuxiliaryTest s ε (K i) i X else 0))
      (fun i => let a := s.params i
        let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
        (1+a.lam*precisionPartVariance b'.m a.r (v i))/b'.P))
    (hCoarse : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      testDistance (s.params i).d (locationAuxiliaryTest s ε (K i) i) (halfspaceScore (v i)) ≤
        C*√((s.params i).lam/(Split.pure (s.params i) (K i)).P)) :
    let b i := Split.pure (s.params i) (K i)
    let b' i := Split.pure (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i)
    let q i := precisionOriginalWitness (s.params i) (K i) (locationEndSteps (s.params i) ε) (v i)
    let D i := precisionPartSlope (b' i).m (v i)
    let σ i := precisionPartVariance (b' i).m (s.params i).r (v i)
    let Q i := (1+(s.params i).lam*σ i)/(b i).P
    let c i := precisionHomogeneousFactor (s.params i)*D i*(b i).P
    let J i := rankBand (locationBandRadius (K i))
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∑ j ∈ J i,(b' i).W j*rankTestMean (b i)
      (fun X => _root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*(q i).normalized (b i) X)) j ≤ C*Q i) ∧
    ∀ δ : ℝ, 0 < δ → LittleO (fun i => ∑ j ∈ J i,(b' i).W j*rankTestMean (b i)
      (fun X => if c i*(q i).normalized (b i) X < -δ then familyTest (s.family i) X else 0) j) Q := by
  classical
  intro b b' q D σ Q c J
  let a i := s.params i
  let h i := locationEndSteps (a i) ε
  let P i := (b i).P
  let ρ i := precisionHomogeneousFactor (a i)
  let S := locationClipped hs ε v
  let g i := locationAuxiliaryTest s ε (K i) i
  let R i := precisionActualFiber (a i) (K i) (h i)
  let Ω i := Σ _ : ℤ, LocationJointPoint (a i) (K i) (h i)
  let T (i : ℕ) : Finset (Ω i) := (J i).sigma (R i)
  let p (i : ℕ) (z : Ω i) : ℝ := (b' i).W z.1/((R i z.1).card:ℝ)
  let X i := precisionActualOriginal (a i) (K i) (h i)
  let Y i := precisionActualAuxiliary (a i) (K i) (h i)
  let f (i : ℕ) (z : Ω i) : Bool := decide (X i z.2 ∈ s.family i)
  let x (i : ℕ) (z : Ω i) : ℝ := S.V i (Y i z.2)
  let y (i : ℕ) (z : Ω i) : ℝ := c i*(q i).normalized (b i) (X i z.2)
  obtain ⟨A,hA,hGeo⟩ := precision_fixed_rank_data hs hCase hLoc ε hε hε₁
  have hPt : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hP := hPt.eventually_gt_atTop 0
  have hρ : ∀ᶠ i in atTop, 1/2 ≤ ρ i ∧ ρ i ≤ 1 := by
    filter_upwards [hs.2.1.eventually_ge_atTop 2,(parameter_growth hs).2.eventually_gt_atTop 0] with i hr hd
    exact precision_homogeneous_factor_bounds _ (hr.trans (Nat.le_mul_of_pos_right _ hd))
  have hQ : ∀ᶠ i in atTop, (P i)⁻¹ ≤ Q i := by
    filter_upwards [hP] with i hp
    have hΛ : 0 ≤ (a i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hσ : 0 ≤ σ i := precision_part_variance_nonneg _ _ _ (Nat.cast_nonneg _)
    change (P i)⁻¹ ≤ (1+(a i).lam*σ i)/P i
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hΛ hσ)) hp.le
  have hQpos : ∀ᶠ i in atTop, 0 < Q i :=
    (hP.and hQ).mono fun _ hh => (inv_pos.mpr hh.1).trans_le hh.2
  have hp : ∀ᶠ i in atTop, ∀ z ∈ T i, 0 ≤ p i z :=
    .of_forall fun _ _ _ => by unfold p Split.W; positivity
  have hMix (i : ℕ) (F : ℤ → LocationJointPoint (a i) (K i) (h i) → ℝ) :
      (∑ z ∈ T i,p i z*F z.1 z.2) =
        ∑ j ∈ J i,(b' i).W j*expectation (R i j) (F j) :=
    precision_mixture_sum (J i) (R i) (b' i).W F
  have hLaws : ∀ᶠ i in atTop, ∀ j ∈ J i,
      (∀ F : Test (a i).n, expectation (R i j) (fun z => F (X i z)) = rankTestMean (b i) F j) ∧
      (∀ G : Test ((a i).r*(a i).d), expectation (R i j) (fun z => G (Y i z)) = rankTestMean (b' i) G j) ∧
      (∀ G : Test ((a i).r*(a i).d), expectation (R i j) (fun z => familyTest (s.family i) (X i z)*G (Y i z)) =
        rankTestMean (b' i) (fun Z => g i Z*G Z) j) := by
    filter_upwards [hGeo] with i hi
    intro j hj
    obtain ⟨hm,hm',_,_,hM,hN,_,_,_,_,hRank⟩ := hi
    obtain ⟨_,hk,_,hl,hd,hj',_,_⟩ := hRank j hj
    exact precision_actual_fiber_laws s ε i (K i) j hm hm' ⟨hM,hN,hk.le,hl.le,hd,hj'⟩
  have hAuxMix : ∀ᶠ i in atTop, ∀ G₀ G₁ : Test ((a i).r*(a i).d),
      (∑ z ∈ T i,p i z*(G₀ (Y i z.2)+familyTest (s.family i) (X i z.2)*G₁ (Y i z.2))) =
        ∑ j ∈ J i,(b' i).W j*rankTestMean (b' i) (fun X => G₀ X+g i X*G₁ X) j := by
    filter_upwards [hLaws] with i hi
    intro G₀ G₁
    calc
      _ = ∑ j ∈ J i,(b' i).W j*expectation (R i j) (fun z =>
          G₀ (Y i z)+familyTest (s.family i) (X i z)*G₁ (Y i z)) :=
        hMix i (fun _ z => G₀ (Y i z)+familyTest (s.family i) (X i z)*G₁ (Y i z))
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨_,ha,hf⟩ := hi j hj
        have hh := precision_expectation_bin_linear (R i j) (fun z => familyTest (s.family i) (X i z))
          (fun z => G₀ (Y i z)) (fun z => G₁ (Y i z))
        have hPair := congrArg₂ (fun u v : ℝ => u+v) (ha G₀) (hf G₁)
        have hPair' : expectation (R i j) (fun z => G₀ (Y i z))+
            expectation (R i j) (fun z => familyTest (s.family i) (X i z)*G₁ (Y i z)) =
          expectation ((b' i).rank j) G₀+
            expectation ((b' i).rank j) (fun Z => g i Z*G₁ Z) := hPair
        have he := hh.trans (hPair'.trans (precision_expectation_bin_linear ((b' i).rank j) (g i) G₀ G₁).symm)
        exact congrArg (fun z : ℝ => (b' i).W j*z) he
  have hOrigMix : ∀ᶠ i in atTop, ∀ F : Test (a i).n,
      (∑ z ∈ T i,p i z*F (X i z.2)) = ∑ j ∈ J i,(b' i).W j*rankTestMean (b i) F j := by
    filter_upwards [hLaws] with i hi
    intro F
    calc
      _ = ∑ j ∈ J i,(b' i).W j*expectation (R i j) (fun z => F (X i z)) :=
        hMix i (fun _ z => F (X i z))
      _ = _ := sum_congr rfl (fun j hj => congrArg (fun z : ℝ => (b' i).W j*z) ((hi j hj).1 F))
  have hMoment : ∀ᶠ i in atTop, (∑ z ∈ T i,p i z*(x i z-y i z)^2) ≤ 112*A*(a i).lam/(K i:ℝ) := by
    filter_upwards [hGeo,hVar.eventually_lt_const one_pos,hV,hP,hρ,
      (parameter_growth hs).2.eventually_gt_atTop 0] with i hi hσ hV hp hρ hd
    obtain ⟨hm,hm',_,_,hM,hN,hMesh,_,_,_,hR⟩ := hi
    have hr : 0 < (a i).r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
    have hD : 0 < D i := (div_pos (by norm_num) hp).trans_le hV.2.2.2.1
    have hBound (j : ℤ) (hj : j ∈ J i) : expectation (R i j) (fun z => (x i ⟨j,z⟩-y i ⟨j,z⟩)^2) ≤
        112*A*(a i).lam/(K i:ℝ) := by
      obtain ⟨hk,hkm,hl,hlN,hkl,_,hkr,hlr⟩ := hR j hj
      have hError := precision_actual_fiber_moment (a i) (K i) (h i) j (v i) hV.1 hV.2.1 hr hd hm hm'
        ⟨hM,hN,hk,hkm,hl,hlN,hkl,hkr,hlr⟩ hD
      let F (z : LocationJointPoint (a i) (K i) (h i)) :=
        (score (v i) (Y i z)-D i*(q i).residual (b i) (X i z))^2
      have hPt (z : LocationJointPoint (a i) (K i) (h i)) :
          (x i ⟨j,z⟩-y i ⟨j,z⟩)^2 ≤ F z := by
        let u₀ := score (v i) (Y i z)
        let u₁ := D i*(q i).residual (b i) (X i z)
        have hx : x i ⟨j,z⟩ = ρ i*u₀ := precision_homogeneous_score_eq hs ε v i (Y i z)
        have hy : y i ⟨j,z⟩ = ρ i*u₁ := by
          have hP' : (P i) ≠ 0 := hp.ne'
          change (ρ i*D i*P i)*((q i).residual (b i) (X i z)/P i) = ρ i*u₁
          have he : P i*((q i).residual (b i) (X i z)/P i) = (q i).residual (b i) (X i z) :=
            (mul_comm _ _).trans (div_mul_cancel₀ _ hP')
          rw [mul_assoc,he]
          unfold u₁
          ring
        rw [hx,hy]
        change (ρ i*u₀-ρ i*u₁)^2 ≤ (u₀-u₁)^2
        rw [← mul_sub,mul_pow]
        have hρ₂ : (ρ i)^2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (show 0 ≤ ρ i by linarith only [hρ.1]) hρ.2 2
        exact mul_le_of_le_one_left (sq_nonneg (u₀-u₁)) hρ₂
      have hh₁ : expectation (R i j) (fun z => (x i ⟨j,z⟩-y i ⟨j,z⟩)^2) ≤ expectation (R i j) F :=
        precision_expectation_mono (R i j) (fun z _ => hPt z)
      refine hh₁.trans (hError.trans ?_)
      let η₁ := (((b i).m-(b' i).m:ℕ):ℝ)/(b' i).m
      let η₂ := (((b' i).N-(b i).N:ℕ):ℝ)/(b i).N
      change 112*(η₁+η₂)*σ i ≤ _
      refine (mul_le_of_le_one_right (show 0 ≤ 112*(η₁+η₂) by unfold η₁ η₂; positivity)
        (show σ i ≤ 1 from hσ.le)).trans ?_
      exact (mul_le_mul_of_nonneg_left hMesh (by norm_num : (0:ℝ) ≤ 112)).trans_eq (by ring)
    let M := 112*A*(a i).lam/(K i:ℝ)
    have hΛ : 0 ≤ (a i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hdn : (a i).d ≤ (a i).r*(a i).d :=
      Nat.le_mul_of_pos_left _ hr
    calc
      _ = ∑ j ∈ J i,(b' i).W j*expectation (R i j) (fun z => (x i ⟨j,z⟩-y i ⟨j,z⟩)^2) :=
        hMix i (fun j z => (x i ⟨j,z⟩-y i ⟨j,z⟩)^2)
      _ ≤ ∑ j ∈ J i,(b' i).W j*M := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hBound j hj) (by unfold Split.W; positivity)
      _ = (∑ j ∈ J i,(b' i).W j)*M := by rw [sum_mul]
      _ ≤ _ := mul_le_of_le_one_left (show 0 ≤ M by unfold M; positivity)
        (precision_central_weight_le_one (b' i) (J i) hdn)
  have hRange := location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc
  obtain ⟨C,hC,hCoarse⟩ := hCoarse
  have hSign : ∀ᶠ i in atTop,
      (∑ z ∈ T i,p i z*|(if f i z then (1:ℝ) else 0)-(if 0 ≤ x i z then 1 else 0)|) ≤ C*√((a i).lam/P i) := by
    filter_upwards [hAuxMix,hRange,hCoarse,hρ] with i hi hRange hCoarse hρ
    let G₀ (Z : Row ((a i).r*(a i).d)) : ℝ := if 0 ≤ S.V i Z then 1 else 0
    let G₁ (Z : Row ((a i).r*(a i).d)) : ℝ := if 0 ≤ S.V i Z then -1 else 1
    have he (z : Ω i) : |(if f i z then (1:ℝ) else 0)-(if 0 ≤ x i z then 1 else 0)| =
        G₀ (Y i z.2)+familyTest (s.family i) (X i z.2)*G₁ (Y i z.2) := by
      rw [precision_bin_sign_affine]
      unfold f x G₀ G₁
      rw [precision_family_bool]
    simp_rw [he,hi G₀ G₁]
    have hEq (j : ℤ) : rankTestMean (b' i) (fun X => G₀ X+g i X*G₁ X) j =
        rankTestMean (b' i) (fun X => |g i X-halfspaceScore (v i) X|) j := by
      apply precision_rank_mean_congr
      intro Z hZ
      unfold G₀ G₁
      rw [← precision_abs_binary_affine false (g i Z) (hRange.2.1 Z hZ) (S.V i Z),
        precision_homogeneous_score_eq hs ε v i Z]
      have hh : 0 < ρ i := (by norm_num : (0:ℝ) < 1/2).trans_le hρ.1
      have hEq : (0 ≤ precisionHomogeneousFactor (s.params i)*score (v i) Z) ↔ 0 ≤ score (v i) Z :=
        mul_nonneg_iff_of_pos_left hh
      unfold halfspaceScore
      simp only [hEq]
    simp_rw [hEq]
    exact (precision_central_mean_le_total (b' i) (J i) _ (fun _ _ => abs_nonneg _)).trans hCoarse
  have hSmall : ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      (∑ z ∈ T i,p i z*(if |x i z| ≤ t then 1 else 0)) ≤ (6+80*B)*(t+(P i)⁻¹) := by
    filter_upwards [hAuxMix,hV,hS.2.2.1,hP,hρ,hs.2.1.eventually_ge_atTop 2,
      (parameter_growth hs).2.eventually_gt_atTop 0] with i hi hv hValid hp hρ hr hd
    intro t ht
    let G (Z : Row ((a i).r*(a i).d)) : ℝ := if |S.V i Z| ≤ t then 1 else 0
    have he := hi G (fun _ => 0)
    simp only [mul_zero,add_zero] at he
    change (∑ z ∈ T i,p i z*G (Y i z.2)) ≤ _
    rw [he]
    refine (precision_central_mean_le_total (b' i) (J i) G (by intro Z _; unfold G; split <;> norm_num)).trans ?_
    change expectation (slice ((a i).r*(a i).d) (a i).d)
      (fun Z => if |S.V i Z| ≤ t then 1 else 0) ≤ _
    rw [precision_density_indicator (fun Z : Row ((a i).r*(a i).d) => |S.V i Z| ≤ t)]
    have hB' : 0 ≤ B/P i := div_nonneg hB.le hp.le
    have hMax (u : Fin ((a i).r*(a i).d)) : |S.coeff i u| ≤ B/P i := by
      change |ρ i*v i u| ≤ _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ ρ i by linarith only [hρ.1])]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans ((precision_coeff_le_maxAbs (v i) u).trans hv.2.2.1)
    have hSmall₁ := homogeneous_score_small_ball_finite hr hd (S.coeff i) hValid.2.2 _ hB' hMax
    refine (hSmall₁ t ht).trans ?_
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hB.le ht.le,inv_nonneg.mpr hp.le]
  have hTail₀ (δ : ℝ) (hδ : 0 < δ) : LittleO
      (fun i => ∑ z ∈ T i,p i z*(if x i z < -δ then if f i z then 1 else 0 else 0)) Q := by
    intro e he
    filter_upwards [hAuxMix,hRange,hAuxTail δ hδ e he,hp] with i hi hRange hTail hp
    let G (Z : Row ((a i).r*(a i).d)) : ℝ := if S.V i Z < -δ then 1 else 0
    have heq (z : Ω i) :
        (if x i z < -δ then (if f i z then (1:ℝ) else 0) else 0) =
          (0:ℝ)+familyTest (s.family i) (X i z.2)*G (Y i z.2) := by
      unfold x f G
      rw [precision_family_bool]
      split <;> simp_all
    have hh := hi (fun _ => 0) G
    have hEq (j : ℤ) : rankTestMean (b' i) (fun X => 0+g i X*G X) j =
        rankTestMean (b' i) (fun Z => if S.V i Z < -δ then g i Z else 0) j := by
      apply precision_rank_mean_congr
      intro Z _
      unfold G
      split <;> simp_all
    simp_rw [heq,hh,hEq,abs_of_nonneg (show 0 ≤ ∑ j ∈ J i,(b' i).W j*
      rankTestMean (b' i) (fun Z => if S.V i Z < -δ then g i Z else 0) j from sum_nonneg fun j _ =>
      mul_nonneg (by unfold Split.W; positivity) (precision_rank_mean_nonneg (b' i) _ (by
        intro Z hZ; split; exact (hRange.2.1 Z hZ).1; exact le_rfl) j))]
    exact (precision_central_mean_le_total (b' i) (J i) _ (by
      intro Z hZ; split; exact (hRange.2.1 Z hZ).1; exact le_rfl)).trans ((le_abs_self _).trans hTail)
  let C' := 112*A+C+6+80*B
  have hC' : 0 < C' := by unfold C'; positivity
  have hM' : ∀ᶠ i in atTop, (∑ z ∈ T i,p i z*(x i z-y i z)^2) ≤ C'*(a i).lam/(K i:ℝ) := by
    filter_upwards [hMoment] with i hi
    have hΛ : 0 ≤ (a i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    exact hi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C'; linarith only [hC,hB]) hΛ) (Nat.cast_nonneg _))
  have hS' : ∀ᶠ i in atTop, (∑ z ∈ T i,p i z*|(if f i z then (1:ℝ) else 0)-(if 0 ≤ x i z then 1 else 0)|) ≤
      C'*√((a i).lam/P i) := hSign.mono fun _ hi => hi.trans
      (mul_le_mul_of_nonneg_right (by unfold C'; linarith only [hA,hB]) (Real.sqrt_nonneg _))
  have hB' : ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      (∑ z ∈ T i,p i z*(if |x i z| ≤ t then 1 else 0)) ≤ C'*(t+(P i)⁻¹) :=
    hSmall.mono fun _ hi t ht => (hi t ht).trans (mul_le_mul_of_nonneg_right
      (by unfold C'; linarith only [hA,hC]) (add_nonneg ht.le (by unfold P Split.P; positivity)))
  obtain ⟨hTransfer,hTail⟩ := location_precision_joint_limits hs hCase hLoc T p f x y Q C' hC'
    hQ hp hM' hS' hB' hTail₀
  obtain ⟨E,hE,hAuxLoss⟩ := hAuxLoss
  have hTransfer' := hTransfer 1 one_pos
  refine ⟨⟨E+1,by positivity,?_⟩,?_⟩
  · filter_upwards [hTransfer',hOrigMix,hAuxMix,hAuxLoss,hRange,hQpos] with i hTr hOrig hAux hAuxLoss hRange hQ
    let G₀ (Z : Row ((a i).r*(a i).d)) := _root_.Location.clippedLoss false (S.V i Z)
    let G₁ (Z : Row ((a i).r*(a i).d)) := _root_.Location.clippedLoss true (S.V i Z)-G₀ Z
    have hAuxEq (z : Ω i) : _root_.Location.clippedLoss (f i z) (x i z) =
        G₀ (Y i z.2)+familyTest (s.family i) (X i z.2)*G₁ (Y i z.2) := by
      rw [precision_loss_affine]
      unfold f x G₀ G₁
      rw [precision_family_bool]
    have hRank (j : ℤ) : rankTestMean (b' i) (fun Z => G₀ Z+g i Z*G₁ Z) j =
        rankTestMean (b' i) (fun Z => |g i Z-S.threshold i Z| *min 1 |S.V i Z|) j := by
      apply precision_rank_mean_congr
      intro Z hZ
      exact precision_loss_affine_aux _ _ (hRange.2.1 Z hZ)
    have hX : (∑ z ∈ T i,p i z*_root_.Location.clippedLoss (f i z) (x i z)) ≤ E*Q i := by
      simp_rw [hAuxEq,hAux G₀ G₁,hRank]
      exact (precision_central_mean_le_total (b' i) (J i) _ (fun _ _ =>
        mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _)))).trans hAuxLoss
    have hTr' := (neg_le_abs _).trans hTr
    rw [abs_of_pos hQ,one_mul] at hTr'
    simp_rw [mul_sub,sum_sub_distrib] at hTr'
    let F (Z : Row (a i).n) := _root_.Location.clippedLoss (decide (Z ∈ s.family i)) (c i*(q i).normalized (b i) Z)
    rw [← hOrig F]
    change (∑ z ∈ T i,p i z*_root_.Location.clippedLoss (f i z) (y i z)) ≤ _
    linarith only [hTr',hX]
  · intro δ hδ e he
    filter_upwards [hTail δ hδ e he,hOrigMix] with i hi hOrig
    let F (Z : Row (a i).n) := if c i*(q i).normalized (b i) Z < -δ then familyTest (s.family i) Z else 0
    rw [← hOrig F]
    simpa only [F,f,y,precision_family_bool] using hi

end Window.Location
