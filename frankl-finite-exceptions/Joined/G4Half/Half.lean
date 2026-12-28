module

public import Joined.G4Half.Sets
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The half bound for different sets: with distances, and for sets without a zero tuple. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

section directions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates minus their mean. -/
noncomputable def cen (k i : ι) : ℝ := (if k = i then 1 else 0) - 1 / (Fintype.card ι : ℝ)

lemma sum_cen [Nonempty ι] (k : ι) : ∑ i, cen k i = 0 := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  simp [cen, Finset.sum_sub_distrib, this]

lemma sum_cen_sq [Nonempty ι] (i : ι) : ∑ k, cen k i ^ 2 = 1 - 1 / (Fintype.card ι : ℝ) := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : ∀ k, cen k i ^ 2 = (if k = i then 1 - 2 / (Fintype.card ι : ℝ) else 0) +
      (1 / (Fintype.card ι : ℝ)) ^ 2 := by
    intro k; unfold cen; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

lemma exists_dirs_equal (h : 2 ≤ Fintype.card ι) :
    ∃ c : ι → ι → ℝ, (∀ k, ∑ i, (1 : ℝ) * c k i = 0) ∧ ∀ i, ∑ k, c k i ^ 2 = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hn : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
  have h1 : (0 : ℝ) < 1 - 1 / (Fintype.card ι : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  refine ⟨fun k i ↦ √(1 / (1 - 1 / (Fintype.card ι : ℝ))) * cen k i, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [one_mul, ← Finset.mul_sum, sum_cen, mul_zero]
  · simp only [mul_pow, ← Finset.mul_sum, sum_cen_sq]
    rw [sq_sqrt (by positivity), one_div_mul_cancel h1.ne']

lemma exists_dirs_option (h : 2 ≤ Fintype.card ι) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c : Option ι → Option ι → ℝ,
      (∀ k, ∑ i, (Option.elim i ε fun _ ↦ 1) * c k i = 0) ∧ ∀ i, ∑ k, c k i ^ 2 = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have hn : (2 : ℝ) ≤ n := by rw [hnd]; exact_mod_cast h
  have hn0 : n ≠ 0 := by linarith
  have h2 : (0 : ℝ) < 1 - 1 / n := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h3 : 0 ≤ 1 - (ε / n) ^ 2 := by
    have : ε / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 ≤ ε / n := by positivity
    nlinarith
  refine ⟨fun k i ↦ Option.elim k (Option.elim i 1 fun _ ↦ -(ε / n))
    (fun k ↦ Option.elim i 0 fun i ↦ √((1 - (ε / n) ^ 2) / (1 - 1 / n)) * cen k i), ?_, ?_⟩
  · rintro (_ | k)
    · simp only [Fintype.sum_option, Option.elim, one_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hnd]
      field_simp; ring
    · simp only [Fintype.sum_option, Option.elim, one_mul, ← Finset.mul_sum, sum_cen, mul_zero,
        add_zero]
  · rintro (_ | i)
    · simp [Fintype.sum_option]
    · simp only [Fintype.sum_option, Option.elim, mul_pow, ← Finset.mul_sum, sum_cen_sq, ← hnd]
      rw [sq_sqrt (div_nonneg h3 h2.le), div_mul_cancel₀ _ h2.ne']; ring

end directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Passing from strict to weak inequalities for the scores. -/
lemma sum_le_of_strict {p : ι → ℝ} {S : ℝ}
    (h : ∀ a : ι → ℝ, (∀ i, Phi (a i) < p i) → ∑ i, a i ≤ S)
    {a : ι → ℝ} (ha : ∀ i, Phi (a i) ≤ p i) : ∑ i, a i ≤ S := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set t := δ / ((Fintype.card ι : ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  have h1 := h (fun i ↦ a i - t) fun i ↦ (strictMono_Phi (by linarith)).trans_le (ha i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card ι : ℝ) * t ≤ δ := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **Distance form for different sets.** Every choice of scores `a i` below those of the
sets satisfies the bound. -/
theorem dist_sum_le (hcard : 2 ≤ Fintype.card ι) {A : ι → Set E} (hA : ∀ i, IsClosed (A i))
    {S : ℝ} (hS : 0 < S)
    (h : ∀ x : ι → E, ∑ i, x i = 0 → S ≤ ∑ i, Metric.infDist (x i) (A i))
    {a : ι → ℝ} (ha : ∀ i, Phi (a i) ≤ (stdGaussian E).real (A i)) : ∑ i, a i ≤ -S := by
  classical
  suffices H : ∀ a : ι → ℝ, (∀ i, Phi (a i) < (stdGaussian E).real (A i)) → ∑ i, a i ≤ -S from
    sum_le_of_strict H ha
  clear ha a
  intro a ha
  by_contra hcon
  push Not at hcon
  -- θ close to one
  have hlim : Tendsto (fun θ : ℝ ↦ θ * θ * S) (𝓝[<] 1) (𝓝 S) := by
    have : Continuous fun θ : ℝ ↦ θ * θ * S := by fun_prop
    have h1 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using h1
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := ((hlim.eventually (lt_mem_nhds (show -∑ i, a i < S by linarith))).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  choose K hKA hKc hKa using fun i ↦
    exists_compact_lt (hA i).measurableSet (Phi_pos (a i)).le (ha i)
  obtain ⟨R₀, hR₀, hball⟩ := ball_large (E := E) hθ0.le hθ1
  set ε := min 1 (θ * S / (R₀ + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hR : R₀ ≤ θ * S / ε := by
    rw [le_div_iff₀ hε0]
    have h1 : ε ≤ θ * S / (R₀ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨c, hc, hc1⟩ := exists_dirs_option hcard hε0 hε1
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < Fintype.card ι)
  have key := compact_sum_nonpos (E := E) (l := fun i : Option ι ↦ Option.elim i ε fun _ ↦ 1)
    (by rintro (_ | i) <;> simp [hε0]) hc hc1
    (K := fun i ↦ Option.elim i (Metric.closedBall 0 (θ * S / ε)) K)
    (by rintro (_ | i)
        · exact isCompact_closedBall _ _
        · exact hKc i)
    (by
      intro x hx hsum
      simp only [Fintype.sum_option, Option.elim, one_smul] at hsum
      have h1 := h (fun i ↦ x (some i) + (1 / n) • ε • x none) (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
          ← hn, smul_smul, mul_one_div_cancel hn0.ne', one_smul, add_comm]
        exact hsum)
      have h2 : ∀ i, Metric.infDist (x (some i) + (1 / n) • ε • x none) (A i) ≤
          1 / n * (ε * ‖x none‖) := by
        intro i
        refine (Metric.infDist_le_dist_of_mem (hKA i (hx (some i)))).trans (le_of_eq ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs,
          abs_of_pos hε0, abs_of_pos (by positivity)]
      have h3 := h1.trans (Finset.sum_le_sum fun i _ ↦ h2 i)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn, ← mul_assoc,
        mul_one_div_cancel hn0.ne', one_mul] at h3
      have h4 : ‖x none‖ ≤ θ * S / ε := by simpa using hx none
      rw [le_div_iff₀ hε0] at h4
      nlinarith)
    (a := fun i ↦ Option.elim i (θ * (θ * S / ε)) a)
    (by rintro (_ | i)
        · exact hball _ hR
        · exact hKa i)
  simp only [Fintype.sum_option, Option.elim, one_mul] at key
  have e : ε * (θ * (θ * S / ε)) = θ * θ * S := by field_simp
  rw [e] at key
  linarith

/-- **Different measurable sets without a zero tuple.** -/
theorem no_zero_sum_le (hcard : 2 ≤ Fintype.card ι) {A : ι → Set E}
    (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ x : ι → E, (∀ i, x i ∈ A i) → ∑ i, x i ≠ 0)
    {a : ι → ℝ} (ha : ∀ i, Phi (a i) ≤ (stdGaussian E).real (A i)) : ∑ i, a i ≤ 0 := by
  classical
  suffices H : ∀ a : ι → ℝ, (∀ i, Phi (a i) < (stdGaussian E).real (A i)) → ∑ i, a i ≤ 0 from
    sum_le_of_strict H ha
  clear ha a
  intro a ha
  choose K hKA hKc hKa using fun i ↦ exists_compact_lt (hA i) (Phi_pos (a i)).le (ha i)
  obtain ⟨c, hc, hc1⟩ := exists_dirs_equal hcard
  have := compact_sum_nonpos (E := E) (l := fun _ : ι ↦ 1) (fun _ ↦ one_pos) hc hc1 hKc
    (fun x hx ↦ by simpa using h x fun i ↦ hKA i (hx i)) hKa
  simpa using this

/-- Main form: the sum of the scores of different closed sets. -/
theorem sum_probit_le (hcard : 2 ≤ Fintype.card ι) {A : ι → Set E} (hA : ∀ i, IsClosed (A i))
    (hpos : ∀ i, 0 < (stdGaussian E).real (A i)) {S : ℝ} (hS : 0 < S)
    (h : ∀ x : ι → E, ∑ i, x i = 0 → S ≤ ∑ i, Metric.infDist (x i) (A i)) :
    (∀ i, (stdGaussian E).real (A i) < 1) ∧
      ∑ i, probit ((stdGaussian E).real (A i)) ≤ -S := by
  classical
  have h1 : ∀ i, (stdGaussian E).real (A i) < 1 := by
    intro i
    refine lt_of_le_of_ne measureReal_le_one fun hi ↦ ?_
    have h2 : ∀ j, ∃ a, Phi a ≤ (stdGaussian E).real (A j) := fun j ↦
      ((tendsto_Phi_atBot.eventually (gt_mem_nhds (hpos j))).exists).imp fun _ ↦ le_of_lt
    choose a ha using h2
    have h3 := dist_sum_le hcard hA hS h
      (a := Function.update a i (-∑ j ∈ Finset.univ.erase i, a j)) (by
        intro j
        by_cases hj : j = i
        · subst hj; rw [hi]; exact (Phi_lt_one _).le
        · rw [Function.update_of_ne hj]; exact ha j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _] at h3
    linarith
  exact ⟨h1, dist_sum_le hcard hA hS h fun i ↦ (Phi_probit (hpos i) (h1 i)).le⟩

/-- One closed set, distance form. -/
theorem half_bound_dist {r : ℕ} (hr : 2 ≤ r) {A : Set E} (hA : IsClosed A) {R : ℝ} (hR : 0 < R)
    (h : ∀ x : Fin r → E, ∑ i, x i = 0 → r * R ≤ ∑ i, Metric.infDist (x i) A) :
    (stdGaussian E).real A ≤ Phi (-R) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rcases (measureReal_nonneg (μ := stdGaussian E) (s := A)).eq_or_lt with h0 | h0
  · rw [← h0]; exact (Phi_pos _).le
  obtain ⟨h1, h2⟩ := sum_probit_le (ι := Fin r) (by simpa using hr) (A := fun _ ↦ A) (fun _ ↦ hA)
    (fun _ ↦ h0) (S := r * R) (by positivity) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have := h1 ⟨0, by omega⟩
  rw [← probit_le_iff h0 this]
  nlinarith

/-- **Half bound.** A measurable set without `r` points of sum zero has measure at most `1/2`. -/
theorem half_bound {r : ℕ} (hr : 2 ≤ r) {A : Set E} (hA : MeasurableSet A)
    (h : ∀ x : Fin r → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0) :
    (stdGaussian E).real A ≤ 1 / 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine le_of_forall_lt_imp_le_of_dense fun p hp ↦ ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := exists_Phi_eq (p := p) (by linarith) (hp.trans_le measureReal_le_one)
  have h1 := no_zero_sum_le (ι := Fin r) (by simpa using hr) (A := fun _ ↦ A) (fun _ ↦ hA) h
    (a := fun _ ↦ a) (fun _ ↦ by rw [ha]; exact hp.le)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : 0 < a := by
    rw [← strictMono_Phi.lt_iff_lt, ha, Phi_zero]; exact hcon
  nlinarith

end HalfBound
