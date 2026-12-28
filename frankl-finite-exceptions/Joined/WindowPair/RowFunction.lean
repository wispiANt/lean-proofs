module

public import Joined.WindowPair.TrialIntegral

@[expose] public section

/-! The functions of 17.2 at a fixed count: `Z` of a row, averaged over the private variable,
and the functions of the union path. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable
attribute [local irreducible] pathAt

section Counts
variable {I : Type*} [Fintype I]

/-- The sum over the counts, by Cauchy–Schwarz. -/
theorem count_sum {w E h h' q : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i)
    (hh' : ∀ i, 0 ≤ h' i) (hq : ∀ i, 0 ≤ q i) {ρ r p H H' Q : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hE : ∀ i, |E i| ≤ (ρ*Real.sqrt (h i)+(Real.sqrt (q i+r^2*h i)+
      2*(Real.sqrt p*Real.sqrt (h i))))*Real.sqrt (h' i))
    (hH : ∑ i, w i*h i ≤ H) (hH' : ∑ i, w i*h' i ≤ H') (hQ : ∑ i, w i*q i ≤ Q) :
    |∑ i, w i*E i| ≤ ((ρ+r+2*Real.sqrt p)*Real.sqrt H+Real.sqrt Q)*Real.sqrt H' := by
  have cs {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {A B : ℝ}
      (hA : ∑ i, w i*a i ≤ A) (hB : ∑ i, w i*b i ≤ B) :
      ∑ i, w i*(Real.sqrt (a i)*Real.sqrt (b i)) ≤ Real.sqrt A*Real.sqrt B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i*a i))
      (fun i => Real.sqrt (w i*b i))
    have e₁ (i) : Real.sqrt (w i*a i)^2 = w i*a i := Real.sq_sqrt (mul_nonneg (hw i) (ha i))
    have e₂ (i) : Real.sqrt (w i*b i)^2 = w i*b i := Real.sq_sqrt (mul_nonneg (hw i) (hb i))
    have e₃ (i) : Real.sqrt (w i*a i)*Real.sqrt (w i*b i) =
        w i*(Real.sqrt (a i)*Real.sqrt (b i)) := by
      rw [Real.sqrt_mul (hw i),Real.sqrt_mul (hw i),mul_mul_mul_comm,Real.mul_self_sqrt (hw i)]
    simp only [e₁,e₂,e₃] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  have h₁ (i) : |w i*E i| ≤ (ρ+r+2*Real.sqrt p)*(w i*(Real.sqrt (h i)*Real.sqrt (h' i)))+
      w i*(Real.sqrt (q i)*Real.sqrt (h' i)) := by
    have h₂ : Real.sqrt (q i+r^2*h i) ≤ Real.sqrt (q i)+r*Real.sqrt (h i) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      have := Real.sq_sqrt (hq i)
      have := Real.sq_sqrt (hh i)
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (q i)) hr) (Real.sqrt_nonneg (h i))]
    rw [abs_mul,abs_of_nonneg (hw i)]
    refine (mul_le_mul_of_nonneg_left ((hE i).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (add_le_add_left h₂ _) _) (Real.sqrt_nonneg _))) (hw i)).trans_eq ?_
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h₁ i).trans ?_)
  rw [sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (cs hh hh' hH hH') (by positivity))
    (cs hq hh' hQ hH')).trans_eq ?_
  ring
end Counts

section Row
variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- `Z` of the row `S` with the private variable `θ`. -/
noncomputable def rowZ₀ (S : Finset P) (p q : ι → P) (R : ℝ) (f : Finset (Fin N) → ℝ)
    (v : Fin N → ℝ) (e : P ≃ Fin N) (x : ι → ℝ × ℝ) (θ : ℝ) : ℝ :=
  cutoff R f θ (pathAt S p q e x)-setScore v (pathAt S p q e x 0)

/-- The mean of `Z` over the private variable. -/
noncomputable def rowZ (S : Finset P) (p q : ι → P) (R : ℝ) (f : Finset (Fin N) → ℝ)
    (v : Fin N → ℝ) (e : P ≃ Fin N) (x : ι → ℝ × ℝ) : ℝ :=
  ∫ θ, rowZ₀ S p q R f v e x θ ∂coinLaw

variable {S : Finset P} {p q : ι → P} {R u τ : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem rowZ₀_measurable (hR : 0 ≤ R) (e : P ≃ Fin N) :
    Measurable fun z : (ι → ℝ × ℝ) × ℝ => rowZ₀ S p q R f v e z.1 z.2 := by
  refine Measurable.sub ?_ ((setScore_measurable v).comp
    (pathAt_measurable S p q e measurable_fst measurable_const))
  exact cutoff_measurable hR f measurable_snd
    (fun s => pathAt_measurable S p q e measurable_fst measurable_const)
    fun z => pathAt_left S p q e z.1

theorem rowZ₀_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (e : P ≃ Fin N)
    (x : ι → ℝ × ℝ) (θ : ℝ) : |rowZ₀ S p q R f v e x θ| ≤ R+N*τ :=
  (abs_sub _ _).trans (add_le_add (abs_le.mpr (cutoff_mem hR _ _ _)) (setScore_le hv hτ _))

theorem rowZ_measurable (hR : 0 ≤ R) (e : P ≃ Fin N) : Measurable (rowZ S p q R f v e) :=
  (rowZ₀_measurable hR e).stronglyMeasurable.integral_prod_right'.measurable

theorem mean_le_of_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {D : ℝ} (hg : ∀ x, |g x| ≤ D) : |∫ x, g x ∂μ| ≤ D := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const D) (Filter.Eventually.of_forall hg)).trans (by simp)

theorem rowZ_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (e : P ≃ Fin N)
    (x : ι → ℝ × ℝ) : |rowZ S p q R f v e x| ≤ R+N*τ :=
  mean_le_of_abs fun θ => rowZ₀_le hR hv hτ e x θ

theorem rowZ_sq_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (e : P ≃ Fin N)
    (x : ι → ℝ × ℝ) : rowZ S p q R f v e x^2 ≤ ∫ θ, rowZ₀ S p q R f v e x θ^2 ∂coinLaw :=
  mean_sq_le_of_abs ((rowZ₀_measurable hR e).comp measurable_prodMk_left)
    fun θ => rowZ₀_le hR hv hτ e x θ

theorem rowZ₀_local (hR : 0 ≤ R) (hu : R ≤ u) {e e' : P ≃ Fin N} {x : ι → ℝ × ℝ}
    (hS : S.map e.toEmbedding = S.map e'.toEmbedding)
    (h : ∀ i, x i ≠ noMark u → e (p i) = e' (p i) ∧ e (q i) = e' (q i)) (θ : ℝ) :
    rowZ₀ S p q R f v e x θ = rowZ₀ S p q R f v e' x θ := by
  unfold rowZ₀
  rw [cutoff_congr (Y := pathAt S p q e' x) fun s hs =>
      pathAt_local hS h ((abs_le.mpr hs).trans hu),
    pathAt_local hS h (by rw [abs_zero]; linarith)]

theorem rowZ_local (hR : 0 ≤ R) (hu : R ≤ u) :
    MarkLocal ∅ S p q (noMark u) (rowZ S p q R f v) := by
  intro e e' x _ hS h
  unfold rowZ
  simp only [rowZ₀_local hR hu hS h]

theorem rowZ₀_symm {σ : Equiv.Perm ι} {t : Equiv.Perm P} (hS : S.map t.toEmbedding = S)
    (hp : ∀ i, t (p i) = p (σ i)) (hq : ∀ i, t (q i) = q (σ i)) (e : P ≃ Fin N)
    (x : ι → ℝ × ℝ) (θ : ℝ) :
    rowZ₀ S p q R f v (t.trans e) (fun i => x (σ i)) θ = rowZ₀ S p q R f v e x θ := by
  unfold rowZ₀
  rw [funext (pathAt_symm hS hp hq e x)]

theorem rowB_symm {A : Finset P} {a : ι → P} (h : PairPos A S a p q) :
    MarkSymm p q (rowZ S p q R f v) := by
  intro σ s hs e y
  unfold rowZ
  simp only [rowZ₀_symm (hs.map_B h) hs.hb hs.ho]

/-- A function of the union path at a fixed count. -/
noncomputable def pathTest (S : Finset P) (p q : ι → P) (D : Set ℝ)
    (ψ : (D → Finset (Fin N)) → ℝ) (e : P ≃ Fin N) (x : ι → ℝ × ℝ) : ℝ :=
  ψ fun z => pathAt S p q e x z

theorem pathTest_measurable {D : Set ℝ} {ψ : (D → Finset (Fin N)) → ℝ} (hψ : Measurable ψ)
    (e : P ≃ Fin N) : Measurable (pathTest S p q D ψ e) :=
  hψ.comp (Measurable.of_eval fun _ => pathAt_measurable S p q e measurable_id measurable_const)

theorem pathTest_local {D : Set ℝ} (hD : ∀ z ∈ D, |z| ≤ u) (ψ : (D → Finset (Fin N)) → ℝ) :
    MarkLocal ∅ S p q (noMark u) (pathTest S p q D ψ) := by
  intro e e' x _ hS h
  unfold pathTest
  congr 1
  funext z
  exact pathAt_local hS h (hD z z.2)

theorem pathTest_symm {A B : Finset P} {a : ι → P} (h : PairPos A B a p q) {D : Set ℝ}
    (ψ : (D → Finset (Fin N)) → ℝ) : MarkSymm p q (pathTest (A ∪ B) p q D ψ) := by
  intro σ s hs e y
  unfold pathTest
  congr 1
  funext z
  exact pathAt_symm (hs.map_AB h) hs.hb hs.ho e y z
end Row
end WindowPair
