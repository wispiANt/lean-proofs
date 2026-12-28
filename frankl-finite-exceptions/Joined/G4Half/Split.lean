module

public import Joined.G4Half.Family
public import Joined.PriceNoiseDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ}

/-- `1/(r-1)`. -/
noncomputable def rho (r : ℕ) : ℝ := 1 / ((r : ℝ) - 1)

lemma rho_pos (hr : 2 ≤ r) : 0 < rho r := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold rho
  have : (0 : ℝ) < r - 1 := by linarith
  positivity

lemma rho_le (hr : 3 ≤ r) : rho r ≤ 1 / 2 := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold rho
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

/-- Mean of a pair of rows. -/
noncomputable def mid (i j : Fin r) (z : Fin r → E) : E := (1 / 2 : ℝ) • (rows z i + rows z j)

/-- Noise size. -/
noncomputable def nd (r : ℕ) : ℝ := √((1 + rho r) / 2)

/-- The rows with the difference of rows `i`, `j` replaced by an independent vector. -/
noncomputable def spl (i j l : Fin r) (ω : (Fin r → E) × E) : E :=
  if l = i then mid i j ω.1 + nd r • ω.2 else if l = j then mid i j ω.1 - nd r • ω.2
    else rows ω.1 l

omit [FiniteDimensional ℝ E] in
lemma measurable_rows [FiniteDimensional ℝ E] (i : Fin r) :
    Measurable fun z : Fin r → E ↦ rows z i := by unfold rows; fun_prop

lemma measurable_mid (i j : Fin r) : Measurable (mid (E := E) i j) :=
  ((measurable_rows i).add (measurable_rows j)).const_smul _

/-- Coefficient of the mean. -/
noncomputable def mc (i j k : Fin r) : ℝ := ((if k = i then 1 else 0) + if k = j then 1 else 0) / 2

lemma sum_mc (i j : Fin r) : ∑ k, mc i j k = 1 := by
  simp [mc, ← Finset.sum_div, Finset.sum_add_distrib]

lemma sum_mc_smul (i j : Fin r) (z : Fin r → E) : ∑ k, mc i j k • rows z k = mid i j z := by
  simp only [mc, add_div, add_smul, Finset.sum_add_distrib, ite_div, zero_div, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mid, smul_add]

lemma sum_mc_sq {i j : Fin r} (hij : i ≠ j) : ∑ k, mc i j k * mc i j k = 1 / 2 := by
  have : ∀ k, mc i j k * mc i j k = mc i j k / 2 := by
    intro k; unfold mc
    by_cases h1 : k = i
    · subst h1; simp [hij]; norm_num
    · by_cases h2 : k = j
      · subst h2; simp only [h1, ite_true, ite_false]; norm_num
      · simp only [h1, h2, ite_false]; norm_num
  simp only [this, ← Finset.sum_div, sum_mc]

lemma sum_mc_single (i j l : Fin r) (hi : l ≠ i) (hj : l ≠ j) :
    ∑ k, mc i j k * (if k = l then 1 else 0) = 0 := by simp [mc, hi, hj]

lemma isFam_mid (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    IsFam (Measure.pi fun _ : Fin r ↦ stdGaussian E) (fun (_ : Unit) z ↦ mid i j z)
      (fun _ _ ↦ (1 - rho r) / 2) := by
  refine (isFam_rows hr).comb (fun _ k ↦ mc i j k) (fun _ z ↦ (sum_mc_smul i j z).symm)
    fun _ _ ↦ ?_
  rw [eq_quad, sum_mc, sum_mc_sq hij, rho]; ring

lemma isFam_scale {s : ℝ} (hs : 0 ≤ s) :
    IsFam (stdGaussian E) (fun (_ : Unit) x ↦ √s • x) (fun _ _ ↦ s) :=
  isFam_one.comb (fun _ _ ↦ √s) (fun _ x ↦ by simp) fun _ _ ↦ by simp [mul_self_sqrt hs]

lemma isFam_spl (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    IsFam ((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E)) (spl i j) (eq r) := by
  have hρ := rho_pos hr
  have hd : nd r * nd r = (1 + rho r) / 2 := mul_self_sqrt (by positivity)
  refine ((isFam_rows hr).prod isFam_one).comb
    (fun l o ↦ Sum.elim (fun k ↦ if l = i ∨ l = j then mc i j k else if k = l then 1 else 0)
      (fun _ ↦ if l = i then nd r else if l = j then -nd r else 0) o) (fun l ω ↦ ?_)
    (fun l l' ↦ ?_)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, spl]
    by_cases h1 : l = i
    · simp only [h1, true_or, ite_true, sum_mc_smul]
    · by_cases h2 : l = j
      · simp only [h2, hij.symm, or_true, ite_true, ite_false, sum_mc_smul, neg_smul,
          sub_eq_add_neg]
      · simp [h1, h2]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one]
    rw [eq_quad]
    have e0 : ∀ l : Fin r, ∑ k, (if l = i ∨ l = j then mc i j k else if k = l then 1 else 0) = 1 := by
      intro l; split_ifs
      · exact sum_mc i j
      · simp
    rw [e0, e0]
    have c1 : ∀ l, l ≠ i → l ≠ j → ∑ k, (if k = l then (1 : ℝ) else 0) * mc i j k = 0 :=
      fun l h1 h2 ↦ by simp only [mul_comm _ (mc i j _), sum_mc_single i j l h1 h2]
    change eq r l l' = _
    unfold eq
    rw [show 1 / ((r : ℝ) - 1) = rho r from rfl]
    by_cases h1 : l = i <;> by_cases h2 : l = j <;> by_cases h1' : l' = i <;>
      by_cases h2' : l' = j
    all_goals first
      | (exfalso; exact hij (by rw [← h1, ← h2]))
      | (exfalso; exact hij (by rw [← h1', ← h2']))
      | skip
    · simp only [h1, h1', true_or, ite_true, sum_mc_sq hij, hd]; ring
    · simp only [h1, h2', true_or, or_true, ite_true, ite_false, sum_mc_sq hij, hij, hij.symm,
        mul_neg, hd]; ring
    · simp only [h1, h1', h2', Ne.symm h1', true_or, or_self, ite_true, ite_false,
        sum_mc_single i j l' h1' h2']; ring
    · simp only [h2, h1', true_or, or_true, ite_true, ite_false, sum_mc_sq hij, hij, hij.symm,
        neg_mul, hd]; ring
    · simp only [h2, h2', or_true, ite_true, ite_false, sum_mc_sq hij, hij.symm,
        neg_mul, mul_neg, hd]; ring
    · simp only [h2, h1', h2', hij.symm, Ne.symm h2', or_true, or_self, ite_true, ite_false,
        sum_mc_single i j l' h1' h2']; ring
    · simp only [h1, h2, h1', true_or, or_self, ite_true, ite_false, c1 l h1 h2]; ring
    · simp only [h1, h2, h2', or_true, or_self, ite_true, ite_false, c1 l h1 h2]; ring
    · simp only [h1, h2, h1', h2', or_self, ite_false]
      by_cases h : l = l'
      · subst h; simp
      · simp [h, Ne.symm h]

/-- The noise average. -/
noncomputable def sm (r : ℕ) (F : E → ℝ) (y : E) : ℝ := ∫ x, F (y + nd r • x) ∂(stdGaussian E)


noncomputable def tau (r : ℕ) (F : E → ℝ) : ℝ :=
  ∫ x, |sm r F (√((1 - rho r) / 2) • x)| ∂(stdGaussian E)

variable {F : E → ℝ}

lemma measurable_sm (hF : Measurable F) : Measurable (sm r F) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : E ↦ F (x + nd r • y)) :=
    (hF.comp (by fun_prop : Measurable fun p : E × E ↦ p.1 + nd r • p.2)).stronglyMeasurable
  exact h.integral_prod_right.measurable

lemma abs_sign {a : ℝ} (h : a = 1 ∨ a = -1) : |a| = 1 := by rcases h with h | h <;> simp [h]

lemma prod_sign {ι : Type*} (S : Finset ι) {f : ι → ℝ} (h : ∀ i, f i = 1 ∨ f i = -1) :
    ∏ i ∈ S, f i = 1 ∨ ∏ i ∈ S, f i = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

lemma integrable_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ h ω)

lemma abs_sm_le (h : ∀ x, F x = 1 ∨ F x = -1) (y : E) : |sm r F y| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (f := fun x ↦ F (y + nd r • x))
    (C := 1) (Eventually.of_forall fun x ↦ (abs_sign (h _)).le)
  simpa [sm] using this

lemma tau_nonneg : 0 ≤ tau r F := integral_nonneg fun _ ↦ abs_nonneg _

lemma tau_le_one (hF : Measurable F) (h : ∀ x, F x = 1 ∨ F x = -1) : tau r F ≤ 1 := by
  have h1 : Measurable fun x : E ↦ |sm r F (√((1 - rho r) / 2) • x)| :=
    continuous_abs.measurable.comp ((measurable_sm hF).comp (measurable_id.const_smul _))
  have := integral_mono (μ := stdGaussian E) (integrable_sign h1 fun x ↦ by
    rw [abs_abs]; exact abs_sm_le h _) (integrable_const 1) fun x ↦ abs_sm_le (r := r) h _
  simpa [tau] using this

lemma integral_mid (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) {f : E → ℝ} (hf : Measurable f) :
    ∫ z, f (mid i j z) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) =
      ∫ x, f (√((1 - rho r) / 2) • x) ∂(stdGaussian E) := by
  have h : 0 ≤ (1 - rho r) / 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : rho r ≤ 1 := by unfold rho; rw [div_le_one (by linarith)]; linarith
    linarith
  exact (isFam_mid (E := E) hr hij).integral_eq (isFam_scale h) (F := fun p ↦ f (p ()))
    (hf.comp (measurable_pi_apply ()))

/-- Products over a proper part of the rows. -/
lemma abs_prod_le (hr : 2 ≤ r) (hF : Measurable F) (h : ∀ x, F x = 1 ∨ F x = -1)
    {S : Finset (Fin r)} {i j : Fin r} (hi : i ∈ S) (hj : j ∉ S) :
    |∫ z, ∏ l ∈ S, F (rows z l) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E)| ≤ tau r F := by
  have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
  have hm : Measurable fun p : Fin r → E ↦ ∏ l ∈ S, F (p l) :=
    Finset.measurable_prod _ fun l _ ↦ hF.comp (measurable_pi_apply l)
  rw [(isFam_rows hr).integral_eq (isFam_spl hr hij) hm]
  set P : (Fin r → E) → ℝ := fun z ↦ ∏ l ∈ S.erase i, F (rows z l) with hP
  have hPm : Measurable P := Finset.measurable_prod _ fun l _ ↦ hF.comp (measurable_rows l)
  have hP1 : ∀ z, |P z| = 1 := fun z ↦ abs_sign (prod_sign _ fun l ↦ h _)
  have e : ∀ ω : (Fin r → E) × E, ∏ l ∈ S, F (spl i j l ω) =
      P ω.1 * F (mid i j ω.1 + nd r • ω.2) := by
    intro ω
    rw [← Finset.prod_erase_mul _ _ hi]
    congr 1
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      have h1 := Finset.ne_of_mem_erase hl
      have h2 : l ≠ j := fun e ↦ hj (e ▸ Finset.mem_of_mem_erase hl)
      simp [spl, h1, h2]
    · simp [spl]
  simp only [e]
  have hmm : Measurable fun ω : (Fin r → E) × E ↦ mid i j ω.1 + nd r • ω.2 :=
    ((measurable_mid i j).comp measurable_fst).add (measurable_snd.const_smul _)
  have hi1 : Integrable (fun ω : (Fin r → E) × E ↦ P ω.1 * F (mid i j ω.1 + nd r • ω.2))
      ((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E)) :=
    integrable_sign ((hPm.comp measurable_fst).mul (hF.comp hmm)) fun ω ↦ by
      rw [abs_mul, hP1, abs_sign (h _), one_mul]
  rw [integral_prod _ hi1]
  simp only [integral_const_mul]
  rw [tau, ← integral_mid hr hij (f := fun y ↦ |sm r F y|) (continuous_abs.measurable.comp (measurable_sm hF))]
  refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun z ↦ ?_)))
  simp only [abs_mul, hP1, one_mul]; rfl

/-- The full product. -/
lemma full_prod_le (hr : 2 ≤ r) (hF : Measurable F) (h : ∀ x, F x = 1 ∨ F x = -1)
    (hno : ∀ x : Fin r → E, ∑ i, x i = 0 → ∃ i, F (x i) = -1) :
    1 + ∫ z, ∏ l, F (rows z l) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) ≤ 2 ^ r * tau r F := by
  set I : Finset (Fin r) → ℝ := fun S ↦
    ∫ z, ∏ l ∈ S, F (rows z l) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) with hI
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hint : ∀ S : Finset (Fin r), Integrable (fun z : Fin r → E ↦ ∏ l ∈ S, F (rows z l))
      (Measure.pi fun _ : Fin r ↦ stdGaussian E) := fun S ↦
    integrable_sign (Finset.measurable_prod _ fun l _ ↦ hF.comp (measurable_rows l)) fun z ↦
      (abs_sign (prod_sign _ fun l ↦ h _)).le
  have h0 : ∑ S : Finset (Fin r), I S = 0 := by
    rw [hI, ← integral_finsetSum _ fun S _ ↦ hint S]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    have h1 : ∑ i, rows z i = 0 := by
      have := sum_rot (√((r : ℝ) / (r - 1))) (WithLp.toLp 2 z : Rows (Fin r) E)
      simpa only [← rows_eq] using this
    obtain ⟨i, hi⟩ := hno _ h1
    have h2 := Finset.prod_one_add (f := fun l ↦ F (rows z l)) (s := (Finset.univ : Finset (Fin r)))
    rw [Finset.powerset_univ] at h2
    simp only [Pi.zero_apply]
    rw [← h2]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; norm_num)
  have h1 : ∀ S, (if S = ∅ then 1 else 0) + (if S = Finset.univ then I Finset.univ else 0) -
      tau r F ≤ I S := by
    intro S
    have hτ := tau_nonneg (r := r) (F := F)
    by_cases hS : S = ∅
    · subst hS
      simp [hI, Finset.univ_nonempty.ne_empty.symm, hτ]
    · by_cases hU : S = Finset.univ
      · subst hU; simp [hS, hτ]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
        obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
          by_contra hc; push Not at hc; exact hU (Finset.eq_univ_iff_forall.2 hc)
        have := (abs_le.1 (abs_prod_le hr hF h hi hj)).1
        simp only [hS, hU, ite_false]; linarith
  have h2 := Finset.sum_le_sum fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin r)))) ↦ h1 S
  rw [h0, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  linarith

/-- The mean of the product of a pair at given sum. -/
noncomputable def pm (r : ℕ) (F : E → ℝ) (y : E) : ℝ :=
  ∫ x, F (y + nd r • x) * F (y - nd r • x) ∂(stdGaussian E)

/-- Its sign. -/
noncomputable def ka (r : ℕ) (F : E → ℝ) (y : E) : ℝ := if 0 ≤ pm r F y then 1 else -1

lemma ka_sign (y : E) : ka r F y = 1 ∨ ka r F y = -1 := by unfold ka; split_ifs <;> simp

lemma measurable_ka (hF : Measurable F) : Measurable (ka r F) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : E ↦
      F (x + nd r • y) * F (x - nd r • y)) :=
    ((hF.comp (by fun_prop : Measurable fun p : E × E ↦ p.1 + nd r • p.2)).mul
      (hF.comp (by fun_prop : Measurable fun p : E × E ↦ p.1 - nd r • p.2))).stronglyMeasurable
  exact Measurable.ite (measurableSet_le measurable_const h.integral_prod_right.measurable)
    measurable_const measurable_const

/-- One function `ka` works for all pairs. -/
lemma pair_le (hr : 2 ≤ r) (hF : Measurable F) (h : ∀ x, F x = 1 ∨ F x = -1)
    (hno : ∀ x : Fin r → E, ∑ i, x i = 0 → ∃ i, F (x i) = -1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hXY : IsPair μ X Y (-rho r)) :
    ∫ ω, (1 - ka r F ((1 / 2 : ℝ) • (X ω + Y ω)) * (F (X ω) * F (Y ω))) ∂μ ≤ 2 ^ r * tau r F := by
  refine le_trans ?_ (full_prod_le hr hF h hno)
  set i : Fin r := ⟨0, by omega⟩
  set j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hfam := isFam_spl (E := E) hr hij
  have hp : IsPair ((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E))
      (spl (E := E) i j i) (spl i j j) (-rho r) := by
    have := hfam.pair hij (by simp [eq]) (by simp [eq]) (by simp [eq, hij, hij.symm])
    simpa [eq, hij, rho] using this
  have hka := measurable_ka (r := r) hF
  rw [hXY.integral_eq hp (F := fun p ↦ 1 - ka r F ((1 / 2 : ℝ) • (p.1 + p.2)) *
    (F p.1 * F p.2)) (by fun_prop)]
  have hm : Measurable fun p : Fin r → E ↦ ∏ l, F (p l) :=
    Finset.measurable_prod _ fun l _ ↦ hF.comp (measurable_pi_apply l)
  rw [(isFam_rows hr).integral_eq hfam hm]
  set P : (Fin r → E) → ℝ := fun z ↦ ∏ l ∈ (Finset.univ.erase i).erase j, F (rows z l) with hP
  have hPm : Measurable P := Finset.measurable_prod _ fun l _ ↦ hF.comp (measurable_rows l)
  have hP1 : ∀ z, P z = 1 ∨ P z = -1 := fun z ↦ prod_sign _ fun l ↦ h _
  have hmp : Measurable fun ω : (Fin r → E) × E ↦ mid i j ω.1 + nd r • ω.2 :=
    ((measurable_mid i j).comp measurable_fst).add (measurable_snd.const_smul _)
  have hmm : Measurable fun ω : (Fin r → E) × E ↦ mid i j ω.1 - nd r • ω.2 :=
    ((measurable_mid i j).comp measurable_fst).sub (measurable_snd.const_smul _)
  have e : ∀ ω : (Fin r → E) × E, ∏ l, F (spl i j l ω) =
      P ω.1 * (F (mid i j ω.1 + nd r • ω.2) * F (mid i j ω.1 - nd r • ω.2)) := by
    intro ω
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
    congr 1
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      have h2 := Finset.ne_of_mem_erase hl
      have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      simp [spl, h1, h2]
    · simp only [spl, hij.symm, ite_true, ite_false]; ring
  have e2 : ∀ ω : (Fin r → E) × E, 1 - ka r F ((1 / 2 : ℝ) • (spl i j i ω + spl i j j ω)) *
      (F (spl i j i ω) * F (spl i j j ω)) = 1 - ka r F (mid i j ω.1) *
        (F (mid i j ω.1 + nd r • ω.2) * F (mid i j ω.1 - nd r • ω.2)) := by
    intro ω
    simp only [spl, hij.symm, ite_true, ite_false]
    rw [add_add_sub_cancel, ← two_smul ℝ (mid i j ω.1), smul_smul]; norm_num
  simp only [e, e2]
  have key : ∀ f : (Fin r → E) → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      Integrable (fun ω : (Fin r → E) × E ↦ f ω.1 *
        (F (mid i j ω.1 + nd r • ω.2) * F (mid i j ω.1 - nd r • ω.2)))
        ((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E)) ∧
      Integrable (fun z ↦ f z * pm r F (mid i j z)) (Measure.pi fun _ : Fin r ↦ stdGaussian E) ∧
      ∫ ω : (Fin r → E) × E, f ω.1 *
        (F (mid i j ω.1 + nd r • ω.2) * F (mid i j ω.1 - nd r • ω.2))
        ∂((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E)) =
      ∫ z, f z * pm r F (mid i j z) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) := by
    intro f hf hf1
    have h1 : Integrable (fun ω : (Fin r → E) × E ↦ f ω.1 *
        (F (mid i j ω.1 + nd r • ω.2) * F (mid i j ω.1 - nd r • ω.2)))
        ((Measure.pi fun _ : Fin r ↦ stdGaussian E).prod (stdGaussian E)) :=
      integrable_sign ((hf.comp measurable_fst).mul ((hF.comp hmp).mul (hF.comp hmm))) fun ω ↦ by
        rw [abs_mul, abs_mul, abs_sign (h _), abs_sign (h _), one_mul, mul_one]; exact hf1 _
    have h2 := h1.integral_prod_left
    simp only [integral_const_mul] at h2
    refine ⟨h1, h2, ?_⟩
    rw [integral_prod _ h1]
    simp only [integral_const_mul]; rfl
  obtain ⟨a1, a2, a3⟩ := key (fun z ↦ ka r F (mid i j z)) (hka.comp (measurable_mid i j))
    fun z ↦ (abs_sign (ka_sign _)).le
  obtain ⟨b1, b2, b3⟩ := key P hPm fun z ↦ (abs_sign (hP1 z)).le
  rw [integral_sub (integrable_const 1) a1, a3, b3]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have : -∫ z, ka r F (mid i j z) * pm r F (mid i j z)
      ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) ≤
      ∫ z, P z * pm r F (mid i j z) ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) := by
    rw [← integral_neg]
    refine integral_mono a2.neg b2 fun z ↦ ?_
    simp only
    have e3 : ka r F (mid i j z) * pm r F (mid i j z) = |pm r F (mid i j z)| := by
      unfold ka; split_ifs with h3
      · rw [one_mul, abs_of_nonneg h3]
      · rw [abs_of_neg (not_le.1 h3)]; ring
    rw [e3]
    rcases hP1 z with h3 | h3 <;> rw [h3]
    · linarith [neg_abs_le (pm r F (mid i j z))]
    · linarith [le_abs_self (pm r F (mid i j z))]
  linarith

end HalfBound
