module

public import FixedProof.Close.Prob
public import FixedProof.Close.Sections
public import FixedProof.Close.Scalar
public import FixedProof.Close.Expand

@[expose] public section

/-!
# Theorem 15: a family at least as large as the block is close to the block
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Pointwise

namespace LastClose

open HalfBound (Phi Phi_pos strictMono_Phi)

variable {r : ℕ}

/-- the constant `L` of Lemma 14 -/
noncomputable def cL (r : ℕ) : ℝ := 2 * √(r : ℝ)

/-- the constant in all error terms `M β` of the thresholds, `A` the one of step (1) -/
noncomputable def cM (r : ℕ) (A : ℝ) : ℝ := 2 * A + 4 * (r : ℝ) ^ 2 + 1 + cL r ^ 2 + cL r

/-- `Q = β z (1 + z) Φ(-z)`, the order of all errors of step (2) -/
noncomputable def cQ (β z : ℝ) : ℝ := β * z * (1 + z) * Phi (-z)

lemma cM_facts (hr : 3 ≤ r) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ cL r ∧ 36 ≤ cM r A ∧ 2 * A + 4 * (r : ℝ) ^ 2 ≤ cM r A ∧
    A + 1 + cL r ^ 2 + cL r ≤ cM r A := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hL : 0 ≤ cL r := by unfold cL; positivity
  have h1 := sq_nonneg (cL r)
  have h2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  unfold cM
  exact ⟨hL, by linarith, by linarith, by linarith⟩

lemma small_facts {M β z : ℝ} (hM : 36 ≤ M) (hβ : 0 < β) (hz : 0 < z) (h : 64 * M * (β * (1 + z) ^ 2) ≤ 1) :
    M * β ≤ 1 / 64 ∧ M * β * z ^ 2 ≤ 1 / 64 ∧ 16 * (M * cQ β z) ≤ Phi (-z) / 4 := by
  have hP := Phi_pos (-z)
  have h0 : 0 < M * β := by positivity
  have h1 : 0 < M * β * z := by positivity
  have h2 : 0 < M * β * z ^ 2 := by positivity
  have h3 : 64 * (M * β + 2 * (M * β * z) + M * β * z ^ 2) ≤ 1 := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have h4 : 64 * (M * β * z + M * β * z ^ 2) ≤ 1 := by linarith
  have := mul_le_mul_of_nonneg_right h4 hP.le
  unfold cQ; linarith

/-- step (2): the block -/
lemma core_block (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {K : ℕ}
    (hm : |(x.m K : ℝ) - x.w| ≤ r) {A β η : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hwβ : 1 / x.w ≤ β)
    (hs1 : cM r A * β ≤ 1 / 64) (hs2 : cM r A * β * x.z ^ 2 ≤ 1 / 64) {e : ℕ → ℝ}
    {μ : Measure (Finset (Fin x.n) × Eucl x.n)} (hc : IsCoup x μ e η)
    (he : ∀ j : ℕ, 1 ≤ j → j < x.n → e j ≤ A * β * (lam x j * x.z) * (sig x * ‖prefVec x.n j‖)) :
    Phi (-(x.z * (1 - cM r A * β))) ≤ dens x (Last.block x.n x.d (x.m K) K) + 16 * (cM r A * cQ β x.z) + η ∧
    Phi (-x.z) ≤ dens x (Last.block x.n x.d (x.m K) K) + 16 * (cM r A * cQ β x.z) + η ∧
    dens x (Last.block x.n x.d (x.m K) K) ≤ Phi (-x.z) + 16 * (cM r A * cQ β x.z) + η ∧
    Phi (-(x.z * (1 - cM r A * β))) ≤ Phi (-x.z) + 16 * (cM r A * cQ β x.z) ∧
    μ.real (symmDiff {ω | ω.1 ∈ Last.block x.n x.d (x.m K) K}
      {ω | ω.2 ∈ {g : Eucl x.n | ⟪unitPref x.n (x.m K), g⟫ ≤ -x.z}}) ≤ 16 * (cM r A * cQ β x.z) + η := by
  have hz := data_z_pos hr x hw
  have hw0 := data_w_pos x
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨-, hM1, hAM, -⟩ := cM_facts hr hA
  set M := cM r A with hM
  have hMβ0 : 0 < M * β := by positivity
  -- the block
  obtain ⟨hm0, hmn, -⟩ := data_m_bounds hr x hw hwr hm
  have hl1 := lam_ge_one hr x hw hm0 hmn
  have hl2 := lam_m_sub_one_le hr x hw hwr hm
  have hl3 : 4 * (r : ℝ) ^ 2 / x.w ^ 2 ≤ 4 * (r : ℝ) ^ 2 * β := by
    have hw1 : 1 ≤ x.w := by linarith
    have : 1 / x.w ^ 2 ≤ 1 / x.w := one_div_le_one_div_of_le hw0 (by nlinarith)
    calc 4 * (r : ℝ) ^ 2 / x.w ^ 2 = 4 * (r : ℝ) ^ 2 * (1 / x.w ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (this.trans hwβ) (by positivity)
  have hl4 : lam x (x.m K) ≤ 2 := by
    have : 4 * (r : ℝ) ^ 2 * β ≤ M * β := mul_le_mul_of_nonneg_right (by linarith) hβ.le
    linarith
  have hv := norm_prefVec_pos hm0 hmn
  have hsg := sig_pos hr x hw
  have hN : 0 < sig x * ‖prefVec x.n (x.m K)‖ := by positivity
  have hAβ : 0 ≤ A * β := by positivity
  have hem : e (x.m K) ≤ 2 * A * β * x.z * (sig x * ‖prefVec x.n (x.m K)‖) := by
    refine (he _ hm0 hmn).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl4 hz.le) hAβ
    linarith
  have hb1 : x.z * (1 - M * β) ≤ lam x (x.m K) * x.z - 2 * A * β * x.z := by
    have a1 : 2 * A * β * x.z ≤ M * β * x.z := by gcongr; nlinarith
    have a2 := mul_le_mul_of_nonneg_right hl1 hz.le
    linarith
  have hb2 : lam x (x.m K) * x.z + 2 * A * β * x.z ≤ x.z * (1 + M * β) := by
    have a1 : (lam x (x.m K) - 1 + 2 * A * β) * x.z ≤ M * β * x.z := by
      refine mul_le_mul_of_nonneg_right ?_ hz.le
      have := mul_le_mul_of_nonneg_right hAM hβ.le
      linarith
    linarith
  obtain ⟨hB1, hB2, hB3⟩ := block_bounds hr x hw hc hm0 hmn hem hb1 hb2
  have hMz : 0 < M * β * x.z := by positivity
  have hB3 := hB3 x.z (by linarith) (by linarith)
  have hdiff := Phi_neg_diff_le hz hMβ0.le (by linarith) (by linarith)
  have e1 : 16 * (M * β) * x.z * (1 + x.z) * Phi (-x.z) = 16 * (M * cQ β x.z) := by rw [cQ]; ring
  rw [e1] at hdiff
  have hmono1 : Phi (-x.z) ≤ Phi (-(x.z * (1 - M * β))) := strictMono_Phi.monotone (by linarith)
  have hmono2 : Phi (-(x.z * (1 + M * β))) ≤ Phi (-x.z) := strictMono_Phi.monotone (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma delta_facts {β z : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 0 < z) (h : β * z ^ 2 ≤ 1) :
    0 < β ^ (3 / 4 : ℝ) * z ∧ β ^ (3 / 4 : ℝ) * z ≤ 1 ∧
    cQ β z = β ^ (3 / 4 : ℝ) * z * (β ^ (1 / 4 : ℝ) * (1 + z) * Phi (-z)) := by
  have hδ0 : 0 < β ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hβ _
  refine ⟨by positivity, ?_, ?_⟩
  · have a1 : β ^ (3 / 4 : ℝ) ≤ √β := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by norm_num)
    have a2 : √β * z ≤ 1 := by
      rw [← abs_of_pos (by positivity : 0 < √β * z), ← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt hβ.le]
      exact h
    exact (mul_le_mul_of_nonneg_right a1 hz.le).trans a2
  · have : β ^ (3 / 4 : ℝ) * β ^ (1 / 4 : ℝ) = β := by rw [← Real.rpow_add hβ]; norm_num
    rw [cQ]; linear_combination (-(z * (1 + z) * Phi (-z))) * this

/-- Theorem 15 for a given coupling with explicit errors: `Q = β z (1 + z) Φ(-z)` bounds the failure probability. -/
theorem close_core (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {K : ℕ}
    (hm : |(x.m K : ℝ) - x.w| ≤ r) {A β η : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) (hwβ : 1 / x.w ≤ β)
    (hMβ : 64 * cM r A * (β * (1 + x.z) ^ 2) ≤ 1) {e : ℕ → ℝ} {μ : Measure (Finset (Fin x.n) × Eucl x.n)}
    (hc : IsCoup x μ e η) (hη : η ≤ cQ β x.z) (hη' : η ≤ Phi (-x.z) / 4)
    (he : ∀ j : ℕ, 1 ≤ j → j < x.n → e j ≤ A * β * (lam x j * x.z) * (sig x * ‖prefVec x.n j‖))
    {F : Finset (Finset (Fin x.n))} (h1 : Last.Sized x.d F) (h2 : Last.Feasible r x.t F) (h3 : Last.Shifted F)
    (hF : (Last.block x.n x.d (x.m K) K).card ≤ F.card) :
    dens x (symmDiff F (Last.block x.n x.d (x.m K) K)) ≤
      24 * (16 * cM r A + 2) * (β ^ (1 / 4 : ℝ) * (1 + x.z) * Phi (-x.z)) ∧
    1 / 4 * Phi (-x.z) ≤ dens x (Last.block x.n x.d (x.m K) K) ∧
    dens x (Last.block x.n x.d (x.m K) K) ≤ 4 * Phi (-x.z) := by
  have hz := data_z_pos hr x hw
  have hw0 := data_w_pos x
  have hP := Phi_pos (-x.z)
  obtain ⟨hL, hM1, hAM, hAM2⟩ := cM_facts hr hA
  obtain ⟨hs1, hs2, hMQ⟩ := small_facts hM1 hβ hz hMβ
  obtain ⟨hB0, hB1, hB2, hB4, hB3⟩ := core_block hr x hw hwr hm hA hβ hwβ hs1 hs2 hc he
  obtain ⟨hm0, hmn, -⟩ := data_m_bounds hr x hw hwr hm
  have hβz : β * x.z ^ 2 ≤ 1 := by
    have : 0 ≤ β * x.z ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hM1 this
    linarith
  obtain ⟨hδz0, hδz1, hQR⟩ := delta_facts hβ hβ1 hz hβz
  set M := cM r A with hM
  have hQ0 : 0 ≤ cQ β x.z := by unfold cQ; positivity
  set Q := cQ β x.z with hQ
  have hW : x.w ^ (-(1 / 2 : ℝ)) ≤ β ^ (1 / 4 : ℝ) := by
    calc x.w ^ (-(1 / 2 : ℝ)) = (1 / x.w) ^ (1 / 2 : ℝ) := by
          rw [one_div x.w, Real.inv_rpow hw0.le, ← Real.rpow_neg hw0.le]
      _ ≤ β ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hwβ (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by norm_num)
  have hAβ2 : A * β ≤ 1 / 2 := by
    have : A * β ≤ M * β := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (r : ℝ)]) hβ.le
    linarith
  have hE' := expand hr x hw hwr hm (κ := M * β) (δ := β ^ (3 / 4 : ℝ)) (by linarith) he (fun s hs => by
    refine le_trans ?_ (absorb (L := cL r) hL hβ hAβ2 hW hs)
    have : (A + 1 + cL r ^ 2 + cL r) * β ≤ M * β :=
      mul_le_mul_of_nonneg_right hAM2 hβ.le
    linarith) h1 h2 h3
  set δz := β ^ (3 / 4 : ℝ) * x.z with hδz
  set E := gaussSet x F e with hE
  set E' := E + disc (unitPref x.n (x.m K)) δz with hEE'
  have hEcl : IsClosed E := isClosed_gaussSet x F e
  have hEsub : E ⊆ E' := fun g hg => ⟨g, hg, 0, ⟨inner_zero_right _, by rw [norm_zero]; exact hδz0.le⟩, add_zero g⟩
  have hEm : (stdGaussian (Eucl x.n)).real E ≤ (stdGaussian (Eucl x.n)).real E' := measureReal_mono hEsub
  have hdF : dens x (Last.block x.n x.d (x.m K) K) ≤ dens x F := by
    unfold dens; gcongr
  have hFE := hc.family_le h1
  have hgap : (stdGaussian (Eucl x.n)).real E' - (stdGaussian (Eucl x.n)).real E ≤ (16 * M + 2) * Q := by linarith
  have habs : |(stdGaussian (Eucl x.n)).real E - Phi (-x.z)| ≤ (16 * M + 2) * Q := by
    rw [abs_le]; constructor <;> linarith
  have hsec := sections_close (norm_unitPref hm0 hmn) hEcl (isClosed_enlarged x F e _ _)
    hδz0 hδz1 (fun a ha g hg1 hg2 => Set.add_mem_add ha ⟨hg1, hg2⟩)
    (fun a ha s hs => gaussSet_inv_of_nonpos x F e (fun j _ hj => by
      rw [inner_neg_right, neg_nonpos, unitPref, real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (inner_prefVec_nonneg hj.le hmn.le)) ha hs) (-x.z)
  -- everything in terms of `R = β^{1/4} (1 + z) Φ(-z)`
  set R := β ^ (1 / 4 : ℝ) * (1 + x.z) * Phi (-x.z) with hR
  have hR0 : 0 < R := by positivity
  have hQR1 : Q ≤ R := by rw [hQR]; exact mul_le_of_le_one_left hR0.le hδz1
  have hsec2 : 20 / δz * ((stdGaussian (Eucl x.n)).real E' - (stdGaussian (Eucl x.n)).real E) ≤
      20 * ((16 * M + 2) * R) := by
    refine (mul_le_mul_of_nonneg_left hgap (by positivity)).trans_eq ?_
    rw [hQR]; field_simp
  have hMR : (16 * M + 2) * Q ≤ (16 * M + 2) * R := mul_le_mul_of_nonneg_left hQR1 (by linarith)
  have hp := hc.prob
  have t1 := hc.family_symm h1
  have t2 := hc.symm_gauss hEcl.measurableSet (isClosed_half (unitPref x.n (x.m K)) (-x.z)).measurableSet
  have t3 := hc.symm_family h1 (block_sized x K)
  have t4 : μ.real (symmDiff {ω | ω.1 ∈ F} {ω | ω.1 ∈ Last.block x.n x.d (x.m K) K}) ≤
      μ.real (symmDiff {ω | ω.1 ∈ F} {ω | ω.2 ∈ E}) +
      (μ.real (symmDiff {ω | ω.2 ∈ E} {ω | ω.2 ∈ {g : Eucl x.n | ⟪unitPref x.n (x.m K), g⟫ ≤ -x.z}}) +
       μ.real (symmDiff {ω | ω.1 ∈ Last.block x.n x.d (x.m K) K}
        {ω | ω.2 ∈ {g : Eucl x.n | ⟪unitPref x.n (x.m K), g⟫ ≤ -x.z}})) := by
    rw [symmDiff_comm {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ Last.block x.n x.d (x.m K) K}]
    refine (measureReal_mono (symmDiff_triangle _ {ω | ω.2 ∈ E} _)).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add le_rfl ((measureReal_mono (symmDiff_triangle _ _ _)).trans (measureReal_union_le _ _))
  rw [t2, t3] at t4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 15 (C1)**, with the coupling of Proposition 13 as hypothesis. -/
theorem close_of_coupling (hr : 3 ≤ r) {p₀ C₀ C₁ : ℝ} (hc : Coupling p₀ C₀) (hp₀ : p₀ ≤ 1 / (r : ℝ))
    (hC₁ : 0 < C₁) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (K : ℕ),
      x.z ^ 2 ≤ C₁ * Real.log x.t →
      Real.log (2 * x.w) / x.t * (1 + x.z) ^ 2 ≤ c → 1 / c ≤ x.w → 8 * (x.t : ℝ) ≤ x.w →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F → |(x.m K : ℝ) - x.w| ≤ r →
      (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      ((symmDiff F (Last.block x.n x.d (x.m K) K)).card : ℝ) ≤
        C * (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * (Last.block x.n x.d (x.m K) K).card ∧
      1 / 4 * Phi (-x.z) ≤ (Last.block x.n x.d (x.m K) K).card / (x.n.choose x.d : ℝ) ∧
      (Last.block x.n x.d (x.m K) K).card / (x.n.choose x.d : ℝ) ≤ 4 * Phi (-x.z) := by
  obtain ⟨hp0, -, hC₀, hcouple⟩ := hc
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set A := r * (2 * C₀ * (C₁ + 5 + 2)) with hA
  have hA0 : 0 < A := by positivity
  have hM : 0 < cM r A := by unfold cM cL; positivity
  set c := min (1 / (64 * cM r A)) (1 / (16 + C₀ + 4 * (r : ℝ) ^ 2)) with hcdef
  have hc0 : 0 < c := by positivity
  refine ⟨96 * (16 * cM r A + 2), c, by positivity, hc0, fun x F K hzt hβc hwc hw h1 h2 h3 hm hF => ?_⟩
  have hbig : 16 + C₀ + 4 * (r : ℝ) ^ 2 ≤ x.w := by
    refine le_trans ?_ hwc
    rw [le_one_div (by positivity) hc0]; exact min_le_right _ _
  have hw0 := data_w_pos x
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hz := data_z_pos hr x hw
  have hwr : 4 * (r : ℝ) ≤ x.w := by nlinarith
  have hw16 : 16 ≤ x.w := by nlinarith
  have hL1 : 1 ≤ Real.log (2 * x.w) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  set β := Real.log (2 * x.w) / x.t with hβ
  have hβ0 : 0 < β := by positivity
  have hMβ : 64 * cM r A * (β * (1 + x.z) ^ 2) ≤ 1 := by
    have := hβc.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hM1 : 1 ≤ cM r A := by linarith [(cM_facts hr hA0.le).2.1]
  have hβ1 : β ≤ 1 := by
    have h4 := (small_facts (cM_facts hr hA0.le).2.1 hβ0 hz hMβ).1
    have h5 := mul_le_mul_of_nonneg_right hM1 hβ0.le
    linarith
  have h1w : 1 / x.w ≤ β := by
    rw [hβ, div_le_div_iff₀ hw0 ht]; nlinarith
  -- the coupling
  have hp1 : p₀ ≤ (x.d : ℝ) / x.n := hp₀.trans (data_p_ge x)
  have hp2 : (x.d : ℝ) / x.n ≤ 1 - p₀ := by
    have h4 := data_p_le_three_eighths hr x hw
    have h5 : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3
    unfold Last.Data.p at h4; linarith
  obtain ⟨μ, hμ1, hμ2, hμ3, hμ4⟩ := hcouple x.n x.d (data_n_pos x) (by have := x.htd; omega) hp1 hp2
  have hcoup : IsCoup x μ (fun j => C₀ * ((C₁ + 5) * Real.log (2 * x.w) + Real.log (2 + min (j : ℝ) ((x.n : ℝ) - j))))
      (C₀ * rexp (-((C₁ + 5) * Real.log (2 * x.w)))) := ⟨hμ1, hμ2, hμ3, hμ4 _ (by nlinarith)⟩
  have hη := eta_le hC₁ hw16 (by nlinarith : C₀ ≤ x.w) ht hw hz.le hzt
  have hP := Phi_pos (-x.z)
  have hw3 : 1 / x.w ^ 3 ≤ β * x.z := by
    have hzg := data_z_ge hr x hw
    have h4 : 1 / x.w ^ 3 ≤ 2 / ((r : ℝ) * √x.w) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : √x.w ≤ x.w := by rw [Real.sqrt_le_left hw0.le]; nlinarith
      have h6 : (r : ℝ) * √x.w ≤ x.w * x.w := mul_le_mul (by linarith) h5 (Real.sqrt_nonneg _) hw0.le
      have h7 : x.w * x.w * 1 ≤ x.w * x.w * x.w := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    refine h4.trans ?_
    calc 2 / ((r : ℝ) * √x.w) = 1 / x.t * (2 * x.t / (r * √x.w)) := by field_simp
      _ ≤ β * x.z := mul_le_mul (div_le_div_of_nonneg_right hL1 ht.le) hzg (by positivity) hβ0.le
  have hη1 : C₀ * rexp (-((C₁ + 5) * Real.log (2 * x.w))) ≤ cQ β x.z := by
    refine hη.trans (mul_le_mul_of_nonneg_right (hw3.trans ?_) hP.le)
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hη2 : C₀ * rexp (-((C₁ + 5) * Real.log (2 * x.w))) ≤ Phi (-x.z) / 4 := by
    refine hη.trans ?_
    have h4 : 1 / x.w ^ 3 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by
      have : (16 : ℝ) ^ 3 ≤ x.w ^ 3 := pow_le_pow_left₀ (by norm_num) hw16 3
      linarith)
    have := mul_le_mul_of_nonneg_right h4 hP.le
    linarith
  obtain ⟨g1, g2, g3⟩ := close_core hr x hw hwr hm hA0.le hβ0 hβ1 h1w hMβ hcoup hη1 hη2 (fun j hj1 hjn => by
    have h4 := error_bound_all_cuts x hC₀ (by linarith : 0 < C₁ + 5) hw16 hjn
    rw [cut_real hr x hw hj1 hjn] at h4
    refine h4.trans_eq ?_
    rw [hA]; ring) h1 h2 h3 hF
  refine ⟨?_, g2, g3⟩
  have hch : (0 : ℝ) < x.n.choose x.d := by exact_mod_cast Nat.choose_pos (by have := x.htd; omega)
  have g4 : dens x (symmDiff F (Last.block x.n x.d (x.m K) K)) ≤
      96 * (16 * cM r A + 2) * β ^ (1 / 4 : ℝ) * (1 + x.z) * dens x (Last.block x.n x.d (x.m K) K) := by
    refine g1.trans ?_
    have := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 96 * (16 * cM r A + 2) * β ^ (1 / 4 : ℝ) * (1 + x.z))
    linarith
  unfold dens at g4
  rwa [← mul_div_assoc, div_le_div_iff_of_pos_right hch] at g4

end LastClose
