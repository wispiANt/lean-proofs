module

public import Joined.Location.HomogeneousScoreAgreement
public import Joined.Location.LocationPrefixFit
public import Joined.Location.PartVariance

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The canonical score has the homogeneous unit energy at a
nontrivial prefix. -/
theorem normalized_negative_prefix_energy {L m : ℕ} (hm : 0 < m) (hmL : m < L) (r : ℝ) (hr : 0 ≤ r) :
    ∑ x,(normalizedNegativePrefix L m r x)^2 = r := by
  have hL : (0:ℝ) < L := by exact_mod_cast (hm.trans hmL)
  let V := (m:ℝ)*(1-(m:ℝ)/L)
  have hV : 0 < V := mul_pos (by exact_mod_cast hm)
    (sub_pos.mpr ((div_lt_one hL).2 (by exact_mod_cast hmL)))
  unfold normalizedNegativePrefix
  simp only [mul_pow,neg_pow_two,div_pow,← mul_sum,Real.sq_sqrt hr]
  rw [prefix_coeff_second_moment (n := L) (m := m) (hm.trans hmL) hmL.le]
  change r/(√V)^2*V = r
  rw [Real.sq_sqrt hV.le,div_mul_cancel₀ _ hV.ne']

theorem normalized_negative_prefix_abs {L m : ℕ} (hm : 0 < m) (hmL : m < L)
    (r : ℝ) (x : Fin L) :
    |normalizedNegativePrefix L m r x| ≤ √r/√((m:ℝ)*(1-(m:ℝ)/L)) := by
  unfold normalizedNegativePrefix
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ √r/√((m:ℝ)*(1-(m:ℝ)/L)))]
  refine mul_le_of_le_one_right (by positivity) ?_
  have hL : (0:ℝ) < L := by exact_mod_cast (hm.trans hmL)
  have hm' : (m:ℝ)/(L:ℝ) ≤ 1 := (div_le_one hL).2 (by exact_mod_cast hmL.le)
  have h₀ : 0 ≤ (m:ℝ)/(L:ℝ) := by positivity
  apply abs_le.mpr
  unfold prefixCoeff
  split <;> constructor <;> linarith only [hm',h₀]

/-- The canonical block direction is diffuse and centered on the
homogeneous mesh. -/
theorem location_canonical_score_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    let e i := normalizedNegativePrefix ((s.params i).r*(s.params i).d)
      (width (s.params i) (K i)) (s.params i).r
    (∀ᶠ i in atTop, (∑ x,e i x) = 0 ∧ (∑ x,(e i x)^2) = (s.params i).r) ∧
    Tendsto (fun i => maxAbs (e i)) atTop (𝓝 0) := by
  intro e
  let P i := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hGeom : ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let m := width a (K i)
      0 < m ∧ m < L ∧ (m:ℝ) ≤ 3*L/4 ∧ (a.r:ℝ)*(K i:ℝ) ≤ m := by
    filter_upwards [location_original_rank_geometry hs hCase hLoc,location_prefix_mean hs hCase hLoc] with i hi hm
    intro a L m
    have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
    have hn' : (a.n:ℝ) ≤ L := by exact_mod_cast hn
    have hM : (m:ℝ) ≤ 3*a.n/4 := hm.1
    refine ⟨hi.2.2.1,hi.2.2.2.1.trans_le hn,by linarith only [hM,hn'],?_⟩
    have h : a.r*K i ≤ m := Nat.le_add_left _ _
    exact_mod_cast h
  refine ⟨hGeom.mono (fun i hi => ⟨normalized_negative_prefix_centered
    (hi.1.trans hi.2.1) hi.2.1.le _,normalized_negative_prefix_energy hi.1 hi.2.1 _ (Nat.cast_nonneg _)⟩),?_⟩
  have hInv := (tendsto_inv_atTop_zero.comp hP).const_mul 2
  refine squeeze_zero' (.of_forall fun _ => by unfold maxAbs; positivity) ?_
    (by simpa only [mul_zero] using hInv)
  filter_upwards [hGeom,hP.eventually_gt_atTop 0] with i hi hp
  let a := s.params i
  let L := a.r*a.d
  let m := width a (K i)
  have hp' : 0 < P i := hp
  obtain ⟨hm,hmL,hQ,hKm⟩ := hi
  have hL : (0:ℝ) < L := by exact_mod_cast hm.trans hmL
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  let V := (m:ℝ)*(1-(m:ℝ)/L)
  have hQ' : (m:ℝ)/L ≤ 3/4 := (div_le_iff₀ hL).2 (by linarith only [hQ])
  have hV : (a.r:ℝ)*(K i:ℝ)/4 ≤ V := by
    unfold V
    have h := mul_le_mul hKm (show (1/4:ℝ) ≤ 1-(m:ℝ)/L by linarith only [hQ'])
      (by norm_num) (Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))
    linarith only [h]
  have heS : √(a.r:ℝ)*(P i/2) ≤ √V := by
    have hk : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have h := Real.sqrt_le_sqrt hV
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul hr.le,
      show √(K i:ℝ) = P i from rfl,show √(4:ℝ) = 2 by norm_num] at h
    linarith only [h]
  have hComp : √(a.r:ℝ)/√V ≤ 2*(P i)⁻¹ := by
    have hP' : 0 < √(a.r:ℝ)*(P i/2) := mul_pos (Real.sqrt_pos.mpr hr) (by positivity)
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hP' heS).trans_eq (by
      field_simp [(Real.sqrt_pos.mpr hr).ne',hp'.ne'])
  change maxAbs (e i) ≤ 2*(P i)⁻¹
  unfold maxAbs
  rw [← Real.coe_toNNReal _ (show 0 ≤ 2*(P i)⁻¹ by positivity)]
  apply NNReal.coe_le_coe.mpr
  exact Finset.sup_le fun x _ => Real.toNNReal_mono ((normalized_negative_prefix_abs hm hmL a.r x).trans hComp)

/-- Any diffuse homogeneous score whose uniform pullback fits the
family is close to the canonical prefix score in unit energy. -/
theorem location_score_aligned_to_prefix (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hV : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => testDistance (s.params i).d (familyTest (s.family i))
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0)) :
    let e i := normalizedNegativePrefix ((s.params i).r*(s.params i).d)
      (width (s.params i) (K i)) (s.params i).r
    Tendsto (fun i => (∑ x,(v i x-e i x)^2)/(s.params i).r) atTop (𝓝 0) := by
  intro e
  obtain ⟨hE,hEmax⟩ := location_canonical_score_properties hs hCase hLoc
  let f i := familyTest (s.family i)
  let g i := deletionTest (L := (s.params i).r*(s.params i).d) (s.params i).d (f i)
  have hd i : (s.params i).d ≤ (s.params i).n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  have hn i : (s.params i).n ≤ (s.params i).r*(s.params i).d := by
    exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hfBin i (X : Row (s.params i).n) : f i X = 0 ∨ f i X = 1 := by
    unfold f familyTest
    split <;> simp
  have HBin {n : ℕ} (u : Fin n → ℝ) (X : Row n) :
      halfspaceScore u X = 0 ∨ halfspaceScore u X = 1 := by
    unfold halfspaceScore
    split <;> simp
  have hFitV : Tendsto (fun i => testDistance (s.params i).d (g i) (halfspaceScore (v i))) atTop (𝓝 0) :=
    hFit.congr' (.of_forall fun i =>
      (binary_kernel_distance_adjoint (hd i) (hn i) (f i) (halfspaceScore (v i))
        (fun X _ => hfBin i X) (fun X _ => HBin _ X)).symm)
  have hFitE : Tendsto (fun i => testDistance (s.params i).d (g i) (halfspaceScore (e i))) atTop (𝓝 0) :=
    (location_canonical_score_fit H hs hCase hf K hLoc).congr' (.of_forall fun i =>
      (binary_kernel_distance_adjoint (hd i) (hn i) (f i) (halfspaceScore (e i))
        (fun X _ => hfBin i X) (fun X _ => HBin _ X)).symm)
  exact homogeneous_score_agreement hs.2.1 (parameter_growth hs).2 v e g
    ((hV.and hE).mono fun i hi => ⟨hi.1.1,hi.2.1,hi.1.2,hi.2.2,
      (deletion_test_shifted (hd i) (hn i) (f i) (hf.1 i)).1⟩) hMax hEmax hFitV hFitE

end Window.Location
