module

public import Joined.G4Half.NearPi
public import Joined.PriceNoisePair

@[expose] public section

/-! Jointly Gaussian families of vectors with scalar covariances. The joint law depends only on
the covariances. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `X i` are jointly Gaussian with covariances `Γ i j • I`. -/
structure IsFam {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) (X : ι → Ω → E)
    (Γ : ι → ι → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  cf : ∀ u : ι → E, ∫ ω, Complex.exp (((∑ i, ⟪X i ω, u i⟫ : ℝ) : ℂ) * Complex.I) ∂μ =
    Complex.exp (-((∑ i, ∑ j, Γ i j * ⟪u i, u j⟫ : ℝ) : ℂ) / 2)

section
variable {ι κ Ω Ω' : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {X : ι → Ω → E} {Γ : ι → ι → ℝ}

lemma IsFam.map_eq (h : IsFam μ X Γ) {X' : ι → Ω' → E} (h' : IsFam μ' X' Γ) :
    μ.map (fun ω i ↦ X i ω) = μ'.map (fun ω i ↦ X' i ω) := by
  classical
  have hm : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval h.meas
  have hm' : Measurable (fun ω i ↦ X' i ω) := Measurable.of_eval h'.meas
  have : IsProbabilityMeasure (μ.map (fun ω i ↦ X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ'.map (fun ω i ↦ X' i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFunDual
  ext L
  set u : ι → E := fun i ↦ (InnerProductSpace.toDual ℝ E).symm (L.comp (.single ℝ (fun _ ↦ E) i))
    with hu
  have e : ∀ p : ι → E, L p = ∑ i, ⟪p i, u i⟫ := by
    intro p
    conv_lhs => rw [← Finset.univ_sum_single p, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, hu, InnerProductSpace.toDual_symm_apply]; rfl
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_map hm'.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [e]
  rw [h.cf, h'.cf]

lemma IsFam.integral_eq (h : IsFam μ X Γ) {X' : ι → Ω' → E} (h' : IsFam μ' X' Γ)
    {F : (ι → E) → ℝ} (hF : Measurable F) :
    ∫ ω, F (fun i ↦ X i ω) ∂μ = ∫ ω, F (fun i ↦ X' i ω) ∂μ' := by
  rw [← integral_map (Measurable.of_eval h.meas).aemeasurable hF.aestronglyMeasurable,
    h.map_eq h', integral_map (Measurable.of_eval h'.meas).aemeasurable hF.aestronglyMeasurable]

/-- Linear combinations. -/
lemma IsFam.comb (h : IsFam μ X Γ) (c : κ → ι → ℝ) {Y : κ → Ω → E}
    (hY : ∀ k ω, Y k ω = ∑ i, c k i • X i ω) {Γ' : κ → κ → ℝ}
    (hΓ : ∀ k l, Γ' k l = ∑ i, ∑ j, c k i * c l j * Γ i j) : IsFam μ Y Γ' := by
  refine ⟨fun k ↦ ?_, fun u ↦ ?_⟩
  · have : Y k = fun ω ↦ ∑ i, c k i • X i ω := funext (hY k)
    rw [this]
    exact Finset.measurable_sum _ fun i _ ↦ (h.meas i).const_smul (c k i)
  · have e : ∀ ω, ∑ k, ⟪Y k ω, u k⟫ = ∑ i, ⟪X i ω, ∑ k, c k i • u k⟫ := by
      intro ω
      simp only [hY, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_comm
    simp only [e]
    rw [h.cf]
    congr 4
    have e2 : ∀ i j, Γ i j * ⟪∑ k, c k i • u k, ∑ k, c k j • u k⟫ =
        ∑ k, ∑ l, Γ i j * (c k i * (c l j * ⟪u k, u l⟫)) := by
      intro i j
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
    simp only [e2, hΓ, Finset.sum_mul]
    calc _ = ∑ i, ∑ k, ∑ j, ∑ l, Γ i j * (c k i * (c l j * ⟪u k, u l⟫)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, Γ i j * (c k i * (c l j * ⟪u k, u l⟫)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, Γ i j * (c k i * (c l j * ⟪u k, u l⟫)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Independent families side by side. -/
lemma IsFam.prod (h : IsFam μ X Γ) {X' : κ → Ω' → E} {Γ' : κ → κ → ℝ} (h' : IsFam μ' X' Γ') :
    IsFam (μ.prod μ') (fun o : ι ⊕ κ ↦ Sum.elim (fun i ω ↦ X i ω.1) (fun k ω ↦ X' k ω.2) o)
      (fun o o' ↦ Sum.elim (fun i ↦ Sum.elim (Γ i) (fun _ ↦ 0) o')
        (fun k ↦ Sum.elim (fun _ ↦ 0) (Γ' k) o') o) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro (i | k)
    · exact (h.meas i).comp measurable_fst
    · exact (h'.meas k).comp measurable_snd
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    have e : ∀ ω : Ω × Ω', Complex.exp (((∑ i, ⟪X i ω.1, u (.inl i)⟫ +
        ∑ k, ⟪X' k ω.2, u (.inr k)⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((∑ i, ⟪X i ω.1, u (.inl i)⟫ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((∑ k, ⟪X' k ω.2, u (.inr k)⟫ : ℝ) : ℂ) * Complex.I) := by
      intro ω; rw [← Complex.exp_add]; push_cast; ring_nf
    simp only [e]
    rw [integral_prod_mul (fun ω ↦ Complex.exp (((∑ i, ⟪X i ω, u (.inl i)⟫ : ℝ) : ℂ) * Complex.I))
      (fun ω ↦ Complex.exp (((∑ k, ⟪X' k ω, u (.inr k)⟫ : ℝ) : ℂ) * Complex.I)),
      h.cf (fun i ↦ u (.inl i)), h'.cf (fun k ↦ u (.inr k)), ← Complex.exp_add]
    push_cast; ring_nf

/-- Two members of a family. -/
lemma IsFam.pair (h : IsFam μ X Γ) {i j : ι} (hij : i ≠ j) (hi : Γ i i = 1) (hj : Γ j j = 1)
    (hs : Γ j i = Γ i j) : IsPair μ (X i) (X j) (Γ i j) := by
  classical
  refine ⟨h.meas i, h.meas j, fun u v ↦ ?_⟩
  have h1 := h.cf (fun k ↦ if k = i then u else if k = j then v else 0)
  have e : ∀ f : ι → E → ℝ, (∀ k, f k 0 = 0) →
      ∑ k, f k (if k = i then u else if k = j then v else 0) = f i u + f j v := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
    · rw [Finset.sum_pair hij]; simp [hij.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2, hf]
  have e1 : ∀ ω, ∑ k, ⟪X k ω, if k = i then u else if k = j then v else 0⟫ =
      ⟪X i ω, u⟫ + ⟪X j ω, v⟫ := fun ω ↦ e (fun k w ↦ ⟪X k ω, w⟫) (by simp)
  simp only [e1] at h1
  rw [h1]
  congr 4
  rw [e (fun k w ↦ ∑ l, Γ k l * ⟪w, if l = i then u else if l = j then v else 0⟫) (by simp),
    e (fun l w ↦ Γ i l * ⟪u, w⟫) (by simp), e (fun l w ↦ Γ j l * ⟪v, w⟫) (by simp), hi, hj, hs,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

end

/-- Independent standard vectors. -/
lemma isFam_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsFam (Measure.pi fun _ : ι ↦ stdGaussian E) (fun i z ↦ z i)
      (fun i j ↦ if i = j then 1 else 0) := by
  refine ⟨fun i ↦ measurable_pi_apply i, fun u ↦ ?_⟩
  have h := charFun_stdGaussian (E := Rows ι E) (WithLp.toLp 2 u)
  have hm : Measurable (WithLp.toLp 2 : (ι → E) → Rows ι E) := by fun_prop
  rw [charFun_apply, ← map_rows, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))] at h
  simp only [PiLp.inner_apply] at h
  rw [h]
  congr 1
  rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp

/-- One standard vector. -/
lemma isFam_one : IsFam (stdGaussian E) (fun (_ : Unit) (x : E) ↦ x) (fun _ _ ↦ 1) := by
  refine ⟨fun _ ↦ measurable_id, fun u ↦ ?_⟩
  have h := charFun_stdGaussian (E := E) (u ())
  rw [charFun_apply] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, real_inner_self_eq_norm_sq]
  rw [show (default : Unit) = () from rfl, h]; push_cast; rfl

/-- Covariances of the rows. -/
noncomputable def eq (r : ℕ) (i j : Fin r) : ℝ := if i = j then 1 else -(1 / ((r : ℝ) - 1))

lemma isFam_rows {r : ℕ} (hr : 2 ≤ r) :
    IsFam (Measure.pi fun _ : Fin r ↦ stdGaussian E) (fun i z ↦ rows z i) (eq r) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  refine isFam_pi.comb (fun i k ↦ √((r : ℝ) / (r - 1)) * ((if k = i then 1 else 0) - 1 / (r : ℝ)))
    (fun i z ↦ ?_) (fun i j ↦ ?_)
  · unfold rows
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_sub, smul_smul,
      ← Finset.smul_sum]
  · have e : ∀ k l : Fin r, √((r : ℝ) / (r - 1)) * ((if k = i then 1 else 0) - 1 / (r : ℝ)) *
        (√((r : ℝ) / (r - 1)) * ((if l = j then 1 else 0) - 1 / (r : ℝ))) * (if k = l then 1 else 0)
        = if k = l then (r : ℝ) / (r - 1) * (((if k = i then 1 else 0) - 1 / (r : ℝ)) *
          ((if k = j then 1 else 0) - 1 / (r : ℝ))) else 0 := by
      intro k l
      have hs : √((r : ℝ) / (r - 1)) * √((r : ℝ) / (r - 1)) = r / (r - 1) :=
        mul_self_sqrt (by positivity)
      by_cases hkl : k = l
      · subst hkl
        simp only [ite_true, mul_one]
        linear_combination (((if k = i then 1 else 0) - 1 / (r : ℝ)) *
          ((if k = j then 1 else 0) - 1 / (r : ℝ))) * hs
      · simp [hkl]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have e2 : ∑ k : Fin r, (((if k = i then 1 else 0) - 1 / (r : ℝ)) *
        ((if k = j then 1 else 0) - 1 / (r : ℝ))) = (if i = j then 1 else 0) - 1 / (r : ℝ) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases h : i = j
      · simp only [h, ite_true]; field_simp; ring
      · simp only [h, Ne.symm h, ite_false]; field_simp; ring
    rw [e2, eq]
    split_ifs <;> field_simp <;> ring

/-- The covariance form of the rows. -/
lemma eq_quad {r : ℕ} (a b : Fin r → ℝ) : ∑ k, ∑ l, a k * b l * eq r k l =
    (1 + 1 / ((r : ℝ) - 1)) * ∑ k, a k * b k - 1 / ((r : ℝ) - 1) * ((∑ k, a k) * ∑ k, b k) := by
  have e : ∀ k l, a k * b l * eq r k l = (if k = l then (1 + 1 / ((r : ℝ) - 1)) * (a k * b k) else 0)
      - 1 / ((r : ℝ) - 1) * (a k * b l) := by
    intro k l; unfold eq; split_ifs with h
    · subst h; ring
    · ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, Finset.sum_mul_sum]

end HalfBound
