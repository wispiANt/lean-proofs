module

public import Gram.Model

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
variable {n d m : ℕ}

lemma sum_nonneg (A : Fin n → Mat d) (r : Bool) (m : ℕ) (s : Finset (Fin n)) :
    0 ≤ gramSum A r m s := by
  induction m generalizing s with
  | zero => simp [gramSum]
  | succ m ih =>
    rw [gramSum]
    exact Finset.sum_nonneg fun i _ => star_left_conjugate_nonneg (ih _) (A i)

lemma inclusion (A : Fin n → Mat d) (m : ℕ) (s : Finset (Fin n)) :
    gramSum A false m s ≤ gramSum A true m univ := by
  induction m generalizing s with
  | zero => simp [gramSum]
  | succ m ih =>
    simp only [gramSum, Bool.false_eq_true, ite_false, ite_true]
    refine le_trans (sum_le_sum (s := s) fun i _ =>
      star_left_conjugate_le_conjugate (ih (s.erase i)) (A i)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      star_left_conjugate_nonneg (sum_nonneg A true m univ) (A i)

lemma norm_iff {X : Mat d} (hx : 0 ≤ X) {t : ℝ} (ht : 0 ≤ t) :
    ‖X‖ ≤ t ↔ X ≤ algebraMap ℝ (Mat d) t := by
  have h := (nonneg_iff_posSemidef.mp hx).isHermitian
  have e : ‖X‖ = ‖(RCLike.ofReal ∘ h.eigenvalues : Fin d → ℝ)‖ := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [e, pi_norm_le_iff_of_nonneg ht, le_algebraMap_iff_spectrum_le
    (show IsSelfAdjoint X from h), h.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]
  apply forall_congr'
  intro i
  rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg
    (spectrum_nonneg_of_nonneg hx (h.eigenvalues_mem_spectrum_real i))]

def q (m n : ℕ) : ℝ := (n.descFactorial m : ℝ) / (n : ℝ)^m

lemma q_range (hm : 2 ≤ m) (hn : m ≤ n) : 0 < q m n ∧ q m n < 1 := by
  have h : 0 < n := by omega
  have hp := Nat.descFactorial_pos.mpr hn
  unfold q
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.descFactorial_lt_pow h.ne' hm

theorem universal (A : Fin n → Mat d) (hn : m ≤ n) :
    q m n * ‖distinct A m‖ ≤ ‖iid A m‖ := by
  have mono : ‖gramSum A false m univ‖ ≤ ‖gramSum A true m univ‖ :=
    (norm_iff (sum_nonneg _ _ _ _) (norm_nonneg _)).mpr <|
      (inclusion A m univ).trans ((norm_iff (sum_nonneg _ _ _ _) (norm_nonneg _)).mp le_rfl)
  have hp : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  rw [distinct, iid, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), q, div_eq_inv_mul, ← mul_assoc, mul_assoc _ _ (_⁻¹),
    mul_inv_cancel₀ hp.ne', mul_one]
  exact mul_le_mul_of_nonneg_left mono (by positivity)

/-- Supremum over all finite dimensions. A zero denominator contributes zero. -/
def ratios (m n : ℕ) : Set ℝ :=
  {x | ∃ d, ∃ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) ∧
    x = ‖distinct A m‖ / ‖iid A m‖}

def C (m n : ℕ) := sSup (ratios m n)

lemma upper (hm : 2 ≤ m) (hn : m ≤ n) : (q m n)⁻¹ ∈ upperBounds (ratios m n) := by
  rintro x ⟨d,A,_,rfl⟩
  have hq := (q_range hm hn).1
  rcases (norm_nonneg (iid A m)).eq_or_lt with h|h
  · rw [← h, div_zero]; positivity
  rw [div_le_iff₀ h, ← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]
  exact universal A hn

lemma ones (s : Finset (Fin n)) (r : Bool) (m : ℕ) (h : m ≤ s.card) :
    gramSum (fun _ : Fin n => (1 : Mat 1)) r m s =
    (if r then (s.card : ℝ)^m else (s.card.descFactorial m : ℝ)) • (1 : Mat 1) := by
  induction m generalizing s with
  | zero => simp [gramSum]
  | succ m ih =>
    rw [gramSum]
    cases r
    · have e : ∀ i ∈ s, gramSum (fun _ : Fin n => (1 : Mat 1)) false m (s.erase i) =
          ((s.card-1).descFactorial m : ℝ) • (1 : Mat 1) := by
        intro i hi
        rw [ih _ (by rw [card_erase_of_mem hi]; omega), card_erase_of_mem hi]
        rfl
      simp only [Bool.false_eq_true, ite_false, conjTranspose_one, one_mul, mul_one]
      rw [sum_congr rfl e, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← Nat.cast_mul]
      cases he : s.card with
      | zero => omega
      | succ t => rw [Nat.succ_descFactorial_succ]; rfl
    · simp only [ite_true, conjTranspose_one, one_mul, mul_one, ih s (by omega),
        sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, pow_succ']

lemma one_mem (hm : 2 ≤ m) (hn : m ≤ n) : 1 ∈ ratios m n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  refine ⟨1, fun _ => 1, fun _ => PosSemidef.one, ?_⟩
  have h : m ≤ (univ : Finset (Fin n)).card := by simpa
  rw [distinct, iid, ones _ _ _ h, ones _ _ _ h]
  simp [smul_smul, hp.ne', hn'.ne']

lemma range_C (hm : 2 ≤ m) (hn : m ≤ n) :
    1 ≤ C m n ∧ q m n * C m n ≤ 1 := by
  have hq := (q_range hm hn).1
  have hu := upper hm hn
  have hl := one_mem hm hn
  refine ⟨le_csSup ⟨_, hu⟩ hl, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hq, one_div]
  exact csSup_le ⟨_, hl⟩ hu

def delta (m n : ℕ) := (1 - q m n * C m n) / (1 - q m n)
def loss (m n : ℕ) := -Real.log (q m n * C m n)

theorem baseline (hm : 2 ≤ m) (hn : m ≤ n) :
    (0 ≤ delta m n ∧ delta m n ≤ 1) ∧
    (0 ≤ loss m n ∧ loss m n ≤ -Real.log (q m n)) := by
  obtain ⟨h0,h1⟩ := q_range hm hn
  obtain ⟨hl,hu⟩ := range_C hm hn
  have e := le_mul_of_one_le_right h0.le hl
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1.le),
    (div_le_one (sub_pos.mpr h1)).mpr (sub_le_sub_left e _)⟩,
    neg_nonneg.mpr (Real.log_nonpos (h0.le.trans e) hu),
    neg_le_neg (Real.log_le_log h0 e)⟩
end Gram
