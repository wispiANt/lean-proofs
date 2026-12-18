module
public import Krivine.TaylorSeries
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

noncomputable section
open PowerSeries TauCeti Krivine
namespace Probe
open Function Finset
-- Adapted from AnalyticGenerating.lean. Retained only composition and helpers.
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
private lemma constantCoeff_taylorSeries (f : ℂ → ℂ) : constantCoeff (taylorSeries f 0) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries, Function.iterate_zero_apply]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {b : PowerSeries R}
    (hb : constantCoeff b = 0) {d N : ℕ} (h : N < d) : coeff N (b ^ d) = 0 :=
  coeff_of_lt_order N ((Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero d hb))

private lemma taylorSeries_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) : AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) 0 ∧
      taylorSeries (fun z ↦ ∑ i ∈ s, f i z) 0 = ∑ i ∈ s, taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨analyticAt_const, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hs_an, hs_ts⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_an := hf i (Finset.mem_insert_self i s)
    rw [show (fun z ↦ ∑ j ∈ insert i s, f j z) = f i + fun z ↦ ∑ j ∈ s, f j z
      from funext fun _ ↦ Finset.sum_insert hi]
    exact ⟨hi_an.add hs_an, by rw [taylorSeries_add hi_an hs_an, hs_ts, Finset.sum_insert hi]⟩

private lemma taylorSeries_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0) := by
  have hg_const : constantCoeff (taylorSeries g 0) = 0 := (constantCoeff_taylorSeries g).trans hg0
  ext N
  let c : ℕ → ℂ := fun j ↦ (swap dslope 0)^[j] f 0
  let q : ℂ → ℂ := (swap dslope 0)^[N + 1] f
  have hq_an : AnalyticAt ℂ (q ∘ g) 0 := (hf.iterate_dslope (N + 1)).comp_of_eq hg hg0
  obtain ⟨hsum_an, hsum_ts⟩ := taylorSeries_sum (Finset.range (N + 1))
    (f := fun j z ↦ c j * g z ^ j) fun j _ ↦ analyticAt_const.mul (hg.pow j)
  have hfg_eq : f ∘ g = (fun z ↦ ∑ j ∈ Finset.range (N + 1), c j * g z ^ j) +
      g ^ (N + 1) * (q ∘ g) := funext fun z ↦ by
    have h := sum_add_pow_sub_smul_iterate_dslope f 0 (g z) (N + 1)
    simp only [sub_zero, smul_eq_mul] at h
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, c, q]
    rw [← h]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrem : coeff N (taylorSeries (g ^ (N + 1) * (q ∘ g)) 0) = 0 := by
    rw [taylorSeries_mul (hg.pow (N + 1)) hq_an, taylorSeries_pow hg (N + 1), coeff_mul]
    exact Finset.sum_eq_zero fun pq hpq ↦ by
      rw [coeff_pow_eq_zero_of_lt hg_const (by have := Finset.mem_antidiagonal.mp hpq; omega),
        zero_mul]
  rw [hfg_eq, taylorSeries_add hsum_an ((hg.pow (N + 1)).mul hq_an), map_add, hrem, add_zero,
    hsum_ts, map_sum, coeff_subst' (HasSubst.of_constantCoeff_zero' hg_const),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change coeff N (taylorSeries ((fun _ ↦ c j) * g ^ j) 0) = _
    rw [taylorSeries_mul analyticAt_const (hg.pow j), taylorSeries_const, taylorSeries_pow hg j,
      coeff_C_mul, coeff_taylorSeries, smul_eq_mul]
  · intro d hd; simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra hle; exact hd (by rw [coeff_pow_eq_zero_of_lt hg_const (by omega), smul_zero])
lemma taylorSeries_id : taylorSeries (fun z : ℂ => z) 0 = X := by
  simpa using (taylorSeries_sub_const (a := (0 : ℂ)))


theorem same {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jet f = taylorSeries f 0 := by
  ext n
  rw [jet, coeff_mk, hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

theorem comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    jet (f ∘ g) = subst (jet g) (jet f) := by
  have hf' : AnalyticAt ℂ f (g 0) := by rw [h0]; exact hf
  rw [same (hf'.comp hg), same hg, same hf, taylorSeries_comp hf hg h0]

def bin : PowerSeries ℂ := PowerSeries.mk fun n =>
  Ring.choose ((2 : ℂ)⁻¹ + n - 1) n

theorem binomial :
    jet (fun x : ℂ => 1 / Complex.sqrt (1-x)) = bin := by
  have hp := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
    (2 : ℂ)⁻¹).hasFPowerSeriesAt
  unfold Complex.sqrt
  rw [same hp.analyticAt]
  ext n
  rw [hp.coeff_taylorSeries, bin, coeff_mk, FormalMultilinearSeries.coeff_ofScalars]

theorem atom (t : ℂ) :
    jet (fun w => Complex.cos w / Complex.sqrt (1 - t * Complex.sin w ^ 2)) =
    subst (jet Complex.sin) (subst (C t * X ^ 2) bin) * jet Complex.cos := by
  let f : ℂ → ℂ := fun x => 1 / Complex.sqrt (1-x)
  let g : ℂ → ℂ := fun x => t * x ^ 2
  have hf : AnalyticAt ℂ f 0 :=
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (2 : ℂ)⁻¹).hasFPowerSeriesAt.analyticAt
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.mul (analyticAt_id.pow 2)
  have h0 : g 0 = 0 := by simp [g]
  have hfg := hf.comp_of_eq hg h0
  have ha := hfg.comp_of_eq Complex.analyticAt_sin Complex.sin_zero
  have hj : jet g = C t * X ^ 2 := by
    rw [same hg]
    change taylorSeries ((fun _ : ℂ => t) * (fun x : ℂ => x) ^ 2) 0 = _
    rw [taylorSeries_mul analyticAt_const (analyticAt_id.pow 2),
      taylorSeries_const, taylorSeries_pow analyticAt_id, taylorSeries_id]
  have he : (fun w => Complex.cos w / Complex.sqrt (1 - t * Complex.sin w ^ 2)) =
      ((f ∘ g) ∘ Complex.sin) * Complex.cos := by
    ext w
    simp [f, g, div_eq_mul_inv, mul_comm]
  rw [he, jet_mul ha Complex.analyticAt_cos, comp hfg Complex.analyticAt_sin Complex.sin_zero,
    comp hf hg h0, hj, show jet f = bin from binomial]

end Probe
