module

public import Joined.Location.DiffuseSmallBall
public import Joined.Location.LocationClipIntervals

@[expose] public section

namespace Window.Location

open Finset LastTools Filter
open scoped Topology

noncomputable def locationClipped {s : Sequence} (hs : s.Base) (ε : ℝ)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) : HomogeneousSequence where
  r := fun i => (s.params i).r
  d := fun i => (s.params i).d
  test := locationG0 s hs ε
  coeff := fun i x =>
    √((((s.params i).r*(s.params i).d-1:ℕ):ℝ)/((s.params i).r*(s.params i).d:ℕ))*v i x

private theorem score_pair_squared_mean {L d : ℕ} (h : d ≤ L)
    (u v : Fin L → ℝ) (hu : Centered u) (hv : Centered v) :
    expectation (slice L d) (fun X => (score u X-score v X)^2) =
      vfac (univ : Row L) d*(∑ x,(u x-v x)^2) := by
  let w (x : Fin L) := u x-v x
  have hw : ∑ x,w x = 0 := by
    change (∑ x,(u x-v x)) = 0
    rw [sum_sub_distrib,show ∑ x,u x = 0 from hu,show ∑ x,v x = 0 from hv,sub_zero]
  have he (X : Row L) : score u X-score v X = ∑ x ∈ X,w x := by
    unfold score
    exact (sum_sub_distrib (s := X) (f := u) (g := v)).symm
  simp_rw [he]
  have h' := smean_sq' (M := (univ : Row L)) (by simpa using h) hw
  simpa only [smean_eq,expectation,slice,card_powersetCard] using h'

set_option maxHeartbeats 450000 in
/-- Replacing the original regression direction by a nearby normalized
clip gives valid exact data for H on the concrete capped test. -/
theorem location_clipped_valid {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hE : Tendsto (fun i => (∑ x,(v i x-locationReference s ε i x)^2)/(s.params i).r) atTop (𝓝 0))
    (hY : Tendsto (locationGain hs ε) atTop (𝓝 0)) :
    (locationClipped hs ε v).Valid ε := by
  let S := locationClipped hs ε v
  let L i := S.N i
  let u i := locationReference s ε i
  let t i := √(((L i-1:ℕ):ℝ)/(L i:ℝ))
  let D i := (∑ x,(v i x-u i x)^2)/(S.r i:ℝ)
  obtain ⟨_,hU,hUMax,hFit⟩ := location_reference_properties hs hCase hf ε hε hε₁
  have hG := location_end_tests_valid hs hCase hf ε hε hε₁
  have hD := (parameter_growth hs).2
  have hR := hs.2.1
  have hP : ∀ᶠ i in atTop, 0 < S.d i ∧ 2 ≤ S.r i ∧ 1 < L i ∧ 2*S.d i ≤ L i := by
    filter_upwards [hR.eventually_ge_atTop 2,hD.eventually_gt_atTop 0] with i hr hd
    exact ⟨hd,hr,lt_of_lt_of_le (show 1 < S.r i from hr) (Nat.le_mul_of_pos_right _ hd),
      Nat.mul_le_mul_right _ hr⟩
  have ht₀ (i : ℕ) (hi : 1 < L i) : 0 < t i :=
    Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < L i-1 by omega))
      (by exact_mod_cast (show 0 < L i by omega)))
  have ht₁ (i : ℕ) : t i ≤ 1 := by
    unfold t
    exact (Real.sqrt_le_sqrt (div_le_one_of_le₀
      (by exact_mod_cast Nat.sub_le (L i) 1) (by positivity))).trans_eq Real.sqrt_one
  have hRate (i : ℕ) (hd : 0 < S.d i) (hr : 2 ≤ S.r i) :
      (S.d i:ℝ)/L i = 1/(S.r i:ℝ) := by
    have hd' : (0:ℝ) < S.d i := by exact_mod_cast hd
    have hr' : (0:ℝ) < S.r i := by exact_mod_cast (show 0 < S.r i by omega)
    change (S.d i:ℝ)/((S.r i*S.d i:ℕ):ℝ) = _
    push_cast
    field_simp
  have hUNorm : ∀ᶠ i in atTop, (S.d i:ℝ)/L i*(∑ x,(u i x)^2) = 1 := by
    filter_upwards [hP,hU] with i hpi hui
    rw [hRate i hpi.1 hpi.2.1,show (∑ x,(u i x)^2) = S.r i from hui.2.2.1]
    exact one_div_mul_cancel (by exact_mod_cast (show S.r i ≠ 0 by omega))
  have hValid : ∀ᶠ i in atTop, 2*S.d i ≤ L i ∧ Centered (u i) := by
    filter_upwards [hP,hU] with i hp hu
    exact ⟨hp.2.2.2,hu.2.1⟩
  have hBall := diffuse_small_ball u hValid
    (tendsto_const_nhds.congr' (hUNorm.mono fun _ hi => hi.symm)) hUMax
  have hMoment : Tendsto (fun i => expectation (slice (L i) (S.d i))
      (fun X => (score (u i) X-score (v i) X)^2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold expectation
      exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_ hE
    filter_upwards [hP,hU,hV] with i hp hu hv
    have hN : S.d i ≤ L i := by omega
    have hVfac : vfac (univ : Row (L i)) (S.d i) ≤ (S.d i:ℝ)/L i := by
      simp only [vfac,card_univ,Fintype.card_fin]
      have hL : (1:ℝ) < L i := by exact_mod_cast hp.2.2.1
      have hd₁ : (1:ℝ) ≤ S.d i := by exact_mod_cast hp.1
      have hd₀ : (0:ℝ) ≤ S.d i := Nat.cast_nonneg _
      have he : ((S.d i:ℝ)*(L i-S.d i))/((L i:ℝ)*(L i-1)) =
          ((S.d i:ℝ)/L i)*(((L i:ℝ)-S.d i)/(L i-1)) := by
        field_simp [show (L i:ℝ) ≠ 0 by linarith,show (L i:ℝ)-1 ≠ 0 by linarith]
      rw [he]
      apply mul_le_of_le_one_right (div_nonneg hd₀ (Nat.cast_nonneg _))
      exact (div_le_one (sub_pos.mpr hL)).2 (by linarith only [hd₁])
    rw [hRate i hp.1 hp.2.1] at hVfac
    change _ ≤ D i
    calc
      _ = vfac (univ : Row (L i)) (S.d i)*(∑ x,(u i x-v i x)^2) :=
        score_pair_squared_mean hN (u i) (v i) hu.2.1 hv.2.1
      _ ≤ (1/(S.r i:ℝ))*(∑ x,(u i x-v i x)^2) :=
        mul_le_mul_of_nonneg_right hVfac (sum_nonneg fun _ _ => sq_nonneg _)
      _ = D i := by
        unfold D
        rw [one_div_mul_eq_div]
        congr 1
        exact sum_congr rfl fun x _ => by ring
  have hHalf := halfspace_l1_transfer_tendsto (fun i => slice (L i) (S.d i))
    (fun i => score (u i)) (fun i => score (v i)) ⟨8,by norm_num,hBall⟩ hMoment
  refine ⟨hR,hD,?_,?_,?_⟩
  · filter_upwards [hP,hG,hV] with i hp hg hv
    have ht := ht₀ i hp.2.2.1
    refine ⟨hg.2.1,hg.2.2.2.1,fun x y hxy => mul_le_mul_of_nonneg_left (hv.1 hxy) ht.le,?_,?_⟩
    · change ∑ x,t i*v i x = 0
      rw [← mul_sum,hv.2.1,mul_zero]
    · change (S.d i:ℝ)*(∑ x,(t i*v i x)^2)/((L i-1:ℕ):ℝ) = 1
      have hL' : (((L i-1:ℕ):ℝ)) ≠ 0 := by
        have h := hp.2.2.1
        exact_mod_cast (show L i-1 ≠ 0 by omega)
      have hR' : (S.r i:ℝ) ≠ 0 := by have h := hp.2.1; exact_mod_cast (show S.r i ≠ 0 by omega)
      have hD' : (S.d i:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
      have he : (t i)^2 = ((L i-1:ℕ):ℝ)/(L i:ℝ) := Real.sq_sqrt (by positivity)
      have hv₂ : (∑ x,(v i x)^2) = (S.r i:ℝ) := hv.2.2
      have hSize : (L i:ℝ) = (S.r i:ℝ)*(S.d i:ℝ) := Nat.cast_mul _ _
      simp only [mul_pow,← mul_sum,hv₂,he,hSize]
      field_simp
  · refine squeeze_zero' (Eventually.of_forall fun _ => by unfold HomogeneousSequence.tau maxAbs; positivity)
       (Eventually.of_forall fun i => ?_) hMax
    change maxAbs (fun x => t i*v i x) ≤ maxAbs (v i)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro x _
    apply le_trans _ (le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x))
    apply Real.toNNReal_mono
    rw [abs_mul,abs_of_nonneg (by unfold t; positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (ht₁ i)
  · have hAll := (hY.add hFit).add hHalf
    rw [add_zero,add_zero] at hAll
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold HomogeneousSequence.average expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_ hAll
    filter_upwards [hP,hG] with i hp hg
    have hh : halfspaceScore (S.coeff i) = halfspaceScore (v i) :=
      halfspace_score_pos_scale (v i) (ht₀ i hp.2.2.1)
    let A := slice ((s.params i).r*(s.params i).d) (s.params i).d
    let G := locationG0 s hs ε i
    let F := locationF0 s ε i
    change expectation A (fun X => |G X-halfspaceScore (S.coeff i) X|) ≤
      expectation A G-expectation A F+
      expectation A (fun X => |F X-halfspaceScore (u i) X|)+
      expectation A (fun X => |halfspaceScore (u i) X-halfspaceScore (v i) X|)
    rw [hh]
    unfold expectation
    rw [← sub_div,← add_div,← add_div,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun X hX => ?_) (Nat.cast_nonneg A.card)
    have h₀ : F X ≤ G X := hg.2.2.1 X hX
    have h₁ := abs_sub_le (G X) (F X) (halfspaceScore (v i) X)
    have h₂ := abs_sub_le (F X) (halfspaceScore (u i) X) (halfspaceScore (v i) X)
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at h₁
    exact h₁.trans (by linarith only [h₂])

end Window.Location
