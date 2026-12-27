module
public import OneEighth.Levels
public import OneEighth.Majorant

@[expose] public section
/-! The first-level bound, through the characteristic function of a sign form. -/
namespace FangHuang
open Finset Real
variable {n : ℕ}

/-- A linear form in the signs. -/
noncomputable def lin (b : Fin n → ℝ) (x : Vertex n) : ℝ := ∑ i, b i * chi {i} x

theorem chi_single (i : Fin n) (x : Vertex n) : chi {i} x = if x i then -1 else 1 := by
  simp [chi]

theorem lin_anti (b : Fin n → ℝ) (x : Vertex n) : lin b (anti x) = -lin b x := by
  unfold lin
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chi_anti]; simp

theorem sum_anti (g : Vertex n → ℝ) : ∑ x, g (anti x) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm (anti (n := n)) anti_anti) g

theorem sum_cos_lin (c : ℝ) (b : Fin n → ℝ) :
    ∑ x : Vertex n, cos (c * lin b x) = 2^n * ∏ i, cos (c * b i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun i s => Complex.exp (((c * (b i * if s then -1 else 1) : ℝ) : ℂ) * Complex.I))
  rw [Fintype.piFinset_univ] at h
  have l (i : Fin n) : ∑ s : Bool, Complex.exp (((c * (b i * if s then -1 else 1) : ℝ) : ℂ) *
      Complex.I) = ((2 * cos (c * b i) : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    push_cast
    rw [Complex.two_cos]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [add_comm]
    congr 2 <;> push_cast <;> ring
  rw [prod_congr rfl fun i _ => l i, ← Complex.ofReal_prod] at h
  have r (x : Vertex n) : ∏ i, Complex.exp (((c * (b i * if x i then -1 else 1) : ℝ) : ℂ) *
      Complex.I) = Complex.exp (((c * lin b x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum]
    simp only [lin, chi_single]
  simp_rw [r] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h'
  simp_rw [Complex.exp_ofReal_mul_I_re] at h'
  rw [← h', prod_mul_distrib]
  simp

theorem sum_chi_pair (i j : Fin n) :
    ∑ x : Vertex n, chi {i} x * chi {j} x = if i = j then 2^n else 0 := by
  split
  · next h =>
    subst h
    simp_rw [← sq, chi_sq]; simp
  · next h =>
    have := sum_toggle i (fun x => chi {i} x * chi {j} x)
    have e (x : Vertex n) : chi {i} (toggle i x) * chi {j} (toggle i x) =
        -(chi {i} x * chi {j} x) := by
      rw [chi_toggle (s := {j}) (by simpa using h), chi_single i, chi_single i, toggle_self]
      cases x i <;> simp
    simp_rw [e, sum_neg_distrib] at this
    linarith

theorem sum_lin_sq (b : Fin n → ℝ) : ∑ x, lin b x ^ 2 = 2^n * ∑ i, b i ^ 2 := by
  simp only [lin, sq, sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Vertex n)))]
  have (i j : Fin n) : ∑ x : Vertex n, b i * chi {i} x * (b j * chi {j} x) =
      if i = j then 2^n * (b i * b j) else 0 := by
    calc _ = b i * b j * ∑ x : Vertex n, chi {i} x * chi {j} x := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_chi_pair]; split <;> ring
  simp_rw [this, sum_ite_eq, mem_univ, ite_true, mul_sum]

theorem sum_lin (F : Finset (Vertex n)) (hF : 0 < F.card) (b : Fin n → ℝ) :
    ∑ x ∈ F, lin b x = F.card * ∑ i, b i * coe F {i} := by
  have h0 : (F.card : ℝ) ≠ 0 := by positivity
  unfold lin
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, coe]; field_simp

theorem first_level (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) (b : Fin n → ℝ) :
    ∑ i, b i * coe F {i} ≤ 2 - tau F / 4 + (1/2) * (∑ i, b i ^ 2 - 1 +
      4/π * ∏ i, cos (π * b i / 2) - 27/200 * (1 + ∏ i, cos (π * b i))) := by
  have h0 : (0 : ℝ) < F.card := by have : (0 : ℝ) < 2^n := by positivity
                                   linarith
  let D := F.filter fun x => anti x ∈ F
  have ht : tau F * F.card = 8 * D.card := by rw [tau_eq F hF]; field_simp; rfl
  have hD : ∑ x ∈ D, lin b x = 0 := by
    have : ∑ x ∈ D, lin b x = ∑ x ∈ D, -lin b x := by
      apply sum_bij' (fun x _ => anti x) (fun x _ => anti x)
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h2, by rwa [anti_anti]⟩
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h2, by rwa [anti_anti]⟩
      · intros; simp
      · intros; simp
      · intro x _; rw [lin_anti, neg_neg]
    rw [sum_neg_distrib] at this; linarith
  have sym : ∑ x : Vertex n, max (lin b x - 2) 0 = (1/2) * ∑ x : Vertex n, max (|lin b x| - 2) 0 := by
    have e (u : ℝ) : max (|u| - 2) 0 = max (u-2) 0 + max (-u-2) 0 := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h, max_eq_right (show -u-2 ≤ 0 by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right (show u-2 ≤ 0 by linarith), zero_add]
    have := sum_anti (fun x => max (lin b x - 2) 0)
    simp_rw [lin_anti] at this
    simp_rw [e, sum_add_distrib, this]; ring
  have big : ∑ x : Vertex n, 8 * max (|lin b x| - 2) 0 ≤ 8 * F.card * (∑ i, b i ^ 2 - 1 +
      4/π * ∏ i, cos (π * b i / 2) - 27/200 * (1 + ∏ i, cos (π * b i))) := by
    refine (sum_le_sum fun x _ => majorant (lin b x)).trans (le_of_eq ?_)
    have e (x : Vertex n) : Phi (lin b x) = lin b x ^ 2 - 1 + 4/π * cos (π/2 * lin b x) -
        27/200 * (1 + cos (π * lin b x)) := by
      unfold Phi; rw [show π * lin b x / 2 = π/2 * lin b x by ring]
    simp_rw [e, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      sum_cos_lin, sum_lin_sq]
    have c1 : ∑ _x : Vertex n, (1 : ℝ) = 2^n := by simp
    rw [c1, ← hF, prod_congr rfl fun i _ => show cos (π/2 * b i) = cos (π * b i / 2) by ring_nf]
    ring
  have split : ∑ x ∈ F, lin b x ≤ 2 * (F.card - D.card) + ∑ x : Vertex n, max (lin b x - 2) 0 := by
    rw [← sum_filter_add_sum_filter_not F (fun x => anti x ∈ F)]
    change ∑ x ∈ D, lin b x + _ ≤ _
    rw [hD, zero_add]
    have hc : ((F.filter fun x => ¬ anti x ∈ F).card : ℝ) = F.card - D.card := by
      have := card_filter_add_card_filter_not (s := F) (fun x => anti x ∈ F)
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    calc _ ≤ ∑ x ∈ F with ¬ anti x ∈ F, (2 + max (lin b x - 2) 0) :=
          sum_le_sum fun x _ => by linarith [le_max_left (lin b x - 2) 0]
      _ = 2 * (F.card - D.card) + ∑ x ∈ F with ¬ anti x ∈ F, max (lin b x - 2) 0 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc]; ring
      _ ≤ _ := by
          gcongr
          exact subset_univ _
  rw [sum_lin F (by exact_mod_cast h0), sym] at split
  rw [← mul_sum] at big
  refine le_of_mul_le_mul_left ?_ h0
  nlinarith

end FangHuang
