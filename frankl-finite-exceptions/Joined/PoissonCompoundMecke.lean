module

public import Joined.PoissonFiniteMecke

@[expose] public section

/-! The finite-intensity Mecke identity for a bounded measurable test
of a compound Poisson sum. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

private theorem poisson_count_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply (summable_nat_add_iff 1).mp
  have he (n : ℕ) : Real.exp (-(r : ℝ))*(r:ℝ)^(n+1)/(n+1).factorial*((n+1:ℕ):ℝ) =
      (Real.exp (-(r:ℝ))*(r:ℝ))*((r:ℝ)^n/n.factorial) := by
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    field_simp [hn.ne',show (n:ℝ)+1 ≠ 0 by positivity]
  simp_rw [he]
  exact (NormedSpace.expSeries_div_hasSum_exp (r:ℝ)).summable.mul_left _

private theorem poisson_mecke_first_coordinates (Q : ProbabilityMeasure ℝ) (n : ℕ) :
    MeasurePreserving (fun (w : ℕ → ℝ) (i : Fin n) => w i.val)
      (Measure.infinitePi (fun _ : ℕ => (Q : Measure ℝ))) (Measure.pi (fun _ : Fin n => (Q : Measure ℝ))) := by
  refine ⟨Measurable.of_eval (fun (i : Fin n) => measurable_pi_apply i.val),?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]

set_option maxHeartbeats 1300000 in
theorem poisson_compound_mecke (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    (∫ x, x*f x ∂(poissonCompound r Q : Measure ℝ)) =
      (r:ℝ)*∫ z, z*(∫ x, f (z+x) ∂(poissonCompound r Q : Measure ℝ)) ∂(Q : Measure ℝ) := by
  let ν : Measure ℝ := Q
  let I := Measure.infinitePi (fun _ : ℕ => ν)
  let P := poissonMeasure r
  let S := poissonMarkSum
  let F (z : ℕ × (ℕ → ℝ)) := S z*f (S z)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hS : Measurable S := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun w : ℕ → ℝ => ∑ i : Fin n, w i.val)
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i.val
  have hb (n : ℕ) : ∀ᵐ w : ℕ → ℝ ∂I, |S (n,w)| ≤ n := by
    have hi (i : Fin n) : ∀ᵐ w : ℕ → ℝ ∂I, |w i.val| ≤ 1 := by
      have hh : ∀ᵐ z ∂ν, |z| ≤ 1 := by
        filter_upwards [mem_ae_iff.mpr hQ] with z hz
        exact abs_le.mpr hz
      exact (show MeasurePreserving (fun w : ℕ → ℝ => w i.val) I ν from
        ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩).quasiMeasurePreserving.ae hh
    filter_upwards [ae_all_iff.mpr hi] with w hw
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hw i)).trans_eq (by simp))
  have hFmeas : Measurable F := hS.mul (hf.comp hS)
  have hFbound (n : ℕ) : ∀ᵐ w : ℕ → ℝ ∂I, ‖F (n,w)‖ ≤ (n:ℝ)*B := by
    filter_upwards [hb n] with w hw
    change ‖S (n,w)*f (S (n,w))‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul hw (hB _) (abs_nonneg _) (Nat.cast_nonneg _)
  have hi (n : ℕ) : Integrable (fun w : ℕ → ℝ => F (n,w)) I :=
    (integrable_const ((n:ℝ)*B)).mono' (hFmeas.comp (by fun_prop)).aestronglyMeasurable (hFbound n)
  have hIF : Integrable F (P.prod I) := by
    apply (integrable_prod_iff hFmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hi,?_⟩
    apply ((poisson_count_integrable r).const_mul B).mono'
      (hFmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    exact ae_of_all _ fun n => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (integral_mono_ae (hi n).norm (integrable_const _) (hFbound n)).trans_eq (by simp [mul_comm])
  let J (n : ℕ) := ∫ z, z*(∫ w : Fin n → ℝ, f (z+∑ i, w i) ∂Measure.pi (fun _ => ν)) ∂ν
  have hJ (n : ℕ) : |J n| ≤ B := by
    change ‖J n‖ ≤ B
    have hb₀ : ∀ᵐ z ∂ν, |z| ≤ 1 := by
      filter_upwards [mem_ae_iff.mpr hQ] with z hz
      exact abs_le.mpr hz
    have hi₀ (z : ℝ) : ‖∫ w : Fin n → ℝ, f (z+∑ i, w i) ∂Measure.pi (fun _ => ν)‖ ≤ B := by
      have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Fin n => ν))
        (f := fun w => f (z+∑ i,w i)) (ae_of_all _ fun w => hB _)
      simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using h
    have hb₁ : ∀ᵐ z ∂ν, ‖z*(∫ w : Fin n → ℝ, f (z+∑ i, w i) ∂Measure.pi (fun _ => ν))‖ ≤ B := by
      filter_upwards [hb₀] with z hz
      rw [norm_mul,Real.norm_eq_abs z]
      exact (mul_le_mul hz (hi₀ z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [J,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using norm_integral_le_of_norm_le_const hb₁
  let g : ℕ → ℝ
    | 0 => 0
    | n+1 => J n
  have hgb (n : ℕ) : |g n| ≤ B := by cases n with
    | zero => exact abs_zero.le.trans hB₀
    | succ n => exact hJ n
  have hcond (n : ℕ) : (∫ w : ℕ → ℝ, F (n,w) ∂I) = (n:ℝ)*g n := by
    cases n with
    | zero => simp [F,S,poissonMarkSum]
    | succ n =>
      have hm := poisson_mecke_first_coordinates Q (n+1)
      have hm' : Measurable (fun w : Fin (n+1) → ℝ => (∑ i, w i)*f (∑ i,w i)) :=
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).mul
          (hf.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
      change (∫ w : ℕ → ℝ, (∑ i : Fin (n+1), w i.val)*f (∑ i : Fin (n+1), w i.val) ∂I) = _
      rw [← integral_map hm.measurable.aemeasurable hm'.aestronglyMeasurable,hm.map_eq]
      exact poisson_mark_mecke_fixed_count n Q hQ f hf B hB
  change (∫ x, x*f x ∂(P.prod I).map S) = _
  have hm : Measurable (fun x : ℝ => x*f x) := measurable_id.mul hf
  rw [integral_map hS.aemeasurable hm.aestronglyMeasurable]
  change (∫ z, F z ∂P.prod I) = _
  rw [integral_prod F hIF]
  simp_rw [hcond]
  rw [poisson_count_shift_integral r g B hgb]
  congr 1
  change (∫ n, J n ∂P) = _
  -- The two orders integrate the same mark, followed by the independent count and original marks.
  let H (z : ℝ × (ℕ × (ℕ → ℝ))) := z.1*f (z.1+S z.2)
  have hHm : Measurable H :=
    measurable_fst.mul (hf.comp (measurable_fst.add (hS.comp measurable_snd)))
  have hHI : Integrable H (ν.prod (P.prod I)) := by
    have hz : ∀ᵐ x ∂ν, |x| ≤ 1 := by
      filter_upwards [mem_ae_iff.mpr hQ] with x hx
      exact abs_le.mpr hx
    apply (integrable_const B).mono' hHm.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P.prod I)).ae hz] with z h
    rw [show H z = z.1*f (z.1+S z.2) from rfl,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul h (hB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he₁ : (∫ z, z*(∫ x, f (z+x) ∂(poissonCompound r Q : Measure ℝ)) ∂ν) =
      ∫ x, H x ∂ν.prod (P.prod I) := by
    rw [integral_prod H hHI]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      have hm : Measurable (fun x : ℝ => f (z+x)) := hf.comp (by fun_prop)
      change z*(∫ x, f (z+x) ∂(P.prod I).map S) = ∫ p, z*f (z+S p) ∂P.prod I
      rw [integral_map hS.aemeasurable hm.aestronglyMeasurable,integral_const_mul]
  rw [he₁,integral_prod_symm H hHI]
  change (∫ n, J n ∂P) = ∫ z, (∫ x, (H ∘ Prod.swap) (z,x) ∂ν) ∂P.prod I
  rw [integral_prod _ hHI.swap.integral_prod_left]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    change J n = ∫ w, (∫ z, z * f (z+S (n,w)) ∂ν) ∂I
    have hi₁ : Integrable (fun z : ℝ × (ℕ → ℝ) => z.1*f (z.1+S (n,z.2))) (ν.prod I) := by
      have hm : Measurable (fun z : ℝ × (ℕ → ℝ) => z.1*f (z.1+S (n,z.2))) :=
        measurable_fst.mul (hf.comp (measurable_fst.add (hS.comp (measurable_const.prodMk measurable_snd))))
      have hz : ∀ᵐ x ∂ν, |x| ≤ 1 := by
        filter_upwards [mem_ae_iff.mpr hQ] with x hx
        exact abs_le.mpr hx
      apply (integrable_const B).mono' hm.aestronglyMeasurable
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := I)).ae hz] with z h
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul h (hB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← integral_prod_symm _ hi₁,integral_prod _ hi₁]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change z*(∫ w : Fin n → ℝ, f (z+∑ i,w i) ∂Measure.pi (fun _ => ν)) =
        ∫ w : ℕ → ℝ, z*f (z+S (n,w)) ∂I
      rw [integral_const_mul]
      have hf' : Measurable (fun w : Fin n → ℝ => f (z+∑ i,w i)) :=
        hf.comp ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).const_add z)
      have hm := poisson_mecke_first_coordinates Q n
      rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hf'.aestronglyMeasurable]
      rfl

end Diffuse
