module

public import MCycles.Traces

@[expose] public section

/-!
# The trace and the part with loss one: upper bound and doubly regular value

There are `U` and `c > 0` with `phi ≤ U - c (X + Y / n)` for all large tournaments, and `phi = U`
for doubly regular ones.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

theorem alt_geom (z : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 1) (N : ℕ) :
    1 - z ≤ ∑ i ∈ range (N + 1), (-1) ^ i * z ^ i ∧ ∑ i ∈ range (N + 1), (-1) ^ i * z ^ i ≤ 1 := by
  induction N with
  | zero => simp [z0]
  | succ N ih =>
    have e : ∑ i ∈ range (N + 1 + 1), (-1) ^ i * z ^ i =
        1 - z * ∑ i ∈ range (N + 1), (-1) ^ i * z ^ i := by
      rw [sum_range_succ', mul_sum, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by ring
    rw [e]
    constructor <;> nlinarith [ih.1, ih.2]

theorem quarter_pow (h : ℕ) : ((h : ℝ) + 1) * (1 / 4) ^ (h + 1) ≤ 1 / 4 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have : (0 : ℝ) ≤ (1 / 4) ^ (h + 1) := by positivity
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    rw [pow_succ]; push_cast; nlinarith [mul_nonneg h0 this]

/-- Sums over the exponents, split by parity. -/
theorem sum_parity (F : ℕ → ℝ) (J : ℕ) :
    ∑ a ∈ range (2 * J), F a = ∑ j ∈ range J, (F (2 * j) + F (2 * j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih => rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

/-- Deviation of a trace from the doubly regular value. -/
noncomputable def dT (j : ℕ) : Fn := fun n A =>
  (pP A ^ (j + 2)).trace - (n - 1) * (1 / (n : ℝ)) ^ (j + 2)

section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n)
include hA hn

theorem sum_tr_B (J : ℕ) : ∑ a ∈ range (2 * J), (bB A ^ (a + 1)).trace =
    ∑ j ∈ range J, (-1) ^ (j + 1) * (pP A ^ (j + 1)).trace := by
  rw [sum_parity]
  refine sum_congr rfl fun j _ => ?_
  rw [tr_B_odd hA hn (2 * j + 1) (by simp), zero_add, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
    tr_B_even hA hn]

/-- The alternating sum in terms of the deviations. -/
theorem sum_alt (J : ℕ) : ∑ j ∈ range (J + 1), (-1) ^ (j + 1) * (pP A ^ (j + 1)).trace =
    ∑ j ∈ range (J + 1), (-1) ^ (j + 1) * ((n - 1) * (1 / (n : ℝ)) ^ (j + 1)) +
      ∑ i ∈ range J, (-1) ^ i * dT i n A := by
  have n0 := npos hA hn
  rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℝ) ^ (j + 1) * _)]
  have e : (pP A ^ (0 + 1)).trace = (n - 1) * (1 / (n : ℝ)) ^ (0 + 1) := by
    rw [zero_add, pow_one, pow_one, tr_P hA hn]; field_simp
  rw [e, add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [dT]; ring

/-- `phi0` with the traces of the powers of `B`. -/
theorem phi0_eq (k : ℕ) : phi0 k n A = (wW A ^ (k + 1)).trace - (k + 1) / 2 * (k * (1 / n) +
    2 * (1 / n) * ∑ a ∈ range k, (bB A ^ (a + 1)).trace +
    ∑ a ∈ range k, ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (k - a)) v v) := by
  have n0 := npos hA hn
  have refl : ∑ a ∈ range k, (bB A ^ (k - a)).trace = ∑ a ∈ range k, (bB A ^ (a + 1)).trace := by
    rw [← sum_range_reflect (fun a => (bB A ^ (a + 1)).trace)]
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.mp ha
    rw [show k - 1 - a + 1 = k - a by omega]
  have e : ∀ a, ∑ v, (1 / (n : ℝ) + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (k - a)) v v) =
      1 / n + 1 / n * (bB A ^ (a + 1)).trace + 1 / n * (bB A ^ (k - a)).trace +
      ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (k - a)) v v := by
    intro a
    have : ∀ v, (1 / (n : ℝ) + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (k - a)) v v) =
        1 / n * (1 / n) + 1 / n * (bB A ^ (a + 1)) v v + 1 / n * (bB A ^ (k - a)) v v +
        (bB A ^ (a + 1)) v v * (bB A ^ (k - a)) v v := fun v => by ring
    simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.trace, Matrix.diag, ← mul_sum]
    congr 3; field_simp
  rw [phi0]
  simp only [e, sum_add_distrib, ← mul_sum, refl, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Chebyshev's inequality for the diagonals. -/
theorem cheb (i j : ℕ) (v : Fin n) : (pP A ^ (i + 1)) v v * (pP A ^ (j + 1)) v v ≤
    (1 / n - (1 / n) ^ 2) * (pP A ^ (i + j + 1)) v v := by
  obtain ⟨z, u, -, hz, hu, -, -, hd, -⟩ := spec hA hn
  have e1 : (1 / (n : ℝ) - (1 / n) ^ 2) = ∑ i, z i ^ 1 * u i v := by
    rw [← hd, pow_one, pP_diag hA hn]
  rw [e1]
  simp only [hd, sum_mul_sum]
  set F : Fin n → Fin n → ℝ := fun a b =>
    z a ^ 1 * u a v * (z b ^ (i + j + 1) * u b v) - z a ^ (i + 1) * u a v * (z b ^ (j + 1) * u b v)
  have key : 0 ≤ ∑ a, ∑ b, (F a b + F b a) := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    have : F a b + F b a = z a * z b * u a v * u b v *
        ((z a ^ i - z b ^ i) * (z a ^ j - z b ^ j)) := by simp only [F]; ring
    rw [this]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hz a).1 (hz b).1) (hu a v)) (hu b v)) ?_
    rcases le_total (z a) (z b) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hz a).1 h i))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hz a).1 h j))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hz b).1 h i))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hz b).1 h j))
  simp only [sum_add_distrib] at key
  have c : ∑ a, ∑ b, F b a = ∑ a, ∑ b, F a b := sum_comm
  rw [c] at key
  have d : ∑ a, ∑ b, F a b = ∑ a, ∑ b, z a ^ 1 * u a v * (z b ^ (i + j + 1) * u b v) -
      ∑ a, ∑ b, z a ^ (i + 1) * u a v * (z b ^ (j + 1) * u b v) := by
    simp only [F, sum_sub_distrib]
  linarith

/-- Products of diagonals for odd length. -/
theorem prod_odd (J : ℕ) :
    ∑ a ∈ range (2 * J), ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (2 * J - a)) v v = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun v _ => ?_
  have := mem_range.mp ha
  rcases Nat.even_or_odd a with h | h
  · rw [bB_odd hA hn (a + 1) h.add_one, zero_mul]
  · have : Odd (2 * J - a) := by
      obtain ⟨b, rfl⟩ := h; exact ⟨J - b - 1, by omega⟩
    rw [bB_odd hA hn _ this, mul_zero]

/-- Products of diagonals for even length `2 (J + 1)`, `J` even. -/
theorem prod_even (J : ℕ) (hJ : Even J) :
    ∑ a ∈ range (2 * J + 1), ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (2 * J + 1 - a)) v v =
      -∑ j ∈ range J, ∑ v, (pP A ^ (j + 1)) v v * (pP A ^ (J - 1 - j + 1)) v v := by
  rw [sum_range_succ, sum_parity]
  have z1 : ∀ a, Even a → ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (2 * J + 1 - a)) v v = 0 :=
    fun a h => sum_eq_zero fun v _ => by rw [bB_odd hA hn (a + 1) h.add_one, zero_mul]
  rw [z1 (2 * J) (by simp), add_zero, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [z1 (2 * j) (by simp), zero_add, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, show 2 * J + 1 - (2 * j + 1) = 2 * (J - j) by omega,
    bB_even hA hn, bB_even hA hn, show J - 1 - j + 1 = J - j by omega]
  have : (-1 : ℝ) ^ (j + 1) * (-1) ^ (J - j) = -1 := by
    rw [← pow_add, show j + 1 + (J - j) = J + 1 by omega, pow_succ, hJ.neg_one_pow]; ring
  linear_combination (pP A ^ (j + 1)) v v * (pP A ^ (J - j)) v v * this

theorem prod_even_ge (J : ℕ) (hJ : Even J) :
    -(J * ((1 / n - (1 / n) ^ 2) * (pP A ^ J).trace)) ≤
    ∑ a ∈ range (2 * J + 1), ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (2 * J + 1 - a)) v v := by
  rw [prod_even hA hn J hJ, neg_le_neg_iff]
  have : ∀ j ∈ range J, ∑ v, (pP A ^ (j + 1)) v v * (pP A ^ (J - 1 - j + 1)) v v ≤
      (1 / n - (1 / n) ^ 2) * (pP A ^ J).trace := by
    intro j hj
    have hj' := mem_range.mp hj
    simp only [Matrix.trace, Matrix.diag, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have := cheb hA hn j (J - 1 - j) v
    rwa [show j + (J - 1 - j) + 1 = J by omega] at this
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp

/-- Doubly regular tournaments: `P` is a multiple of a projection. -/
theorem dr_pow (hx : xX A = 0) (hy : yY A = 0) (j : ℕ) :
    pP A ^ (j + 1) = (1 / (n : ℝ)) ^ j • pP A := by
  have n0 := npos hA hn
  have ee0 : ee A = 0 := by
    have := (div_eq_zero_iff.mp hy).resolve_right (by positivity); exact this
  have E0 : ∀ v u, dE A v u = 0 := by
    intro v u
    have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg _)).mp ee0 v
      (mem_univ v)
    have b := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp a u (mem_univ u)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp b
  have ent : ∀ v u, pP A v u = (if v = u then 1 / (n : ℝ) else 0) - (1 / n) ^ 2 := by
    intro v u
    by_cases h : v = u
    · subst h; rw [pP_diag hA hn]; simp
    · rw [pP_off hA hn v u h, E0]; simp [h]
  have sq : pP A * pP A = (1 / (n : ℝ)) • pP A := by
    ext v u
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [ent, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> field_simp <;> ring
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Matrix.smul_mul, sq, smul_smul, pow_succ]

theorem dr_dT (hx : xX A = 0) (hy : yY A = 0) (j : ℕ) : dT j n A = 0 := by
  have n0 := npos hA hn
  rw [dT, dr_pow hA hn hx hy (j + 1), Matrix.trace_smul, tr_P hA hn, smul_eq_mul]
  have nt : (n : ℝ) * (1 / n) = 1 := by field_simp
  linear_combination -(1 / (n : ℝ)) ^ (j + 1) * nt

theorem dr_prod (hx : xX A = 0) (hy : yY A = 0) (J : ℕ) (hJ : Even J) :
    ∑ a ∈ range (2 * J + 1), ∑ v, (bB A ^ (a + 1)) v v * (bB A ^ (2 * J + 1 - a)) v v =
    -(J * ((1 / n - (1 / n) ^ 2) * (pP A ^ J).trace)) := by
  rw [prod_even hA hn J hJ]
  congr 1
  have : ∀ j ∈ range J, ∑ v, (pP A ^ (j + 1)) v v * (pP A ^ (J - 1 - j + 1)) v v =
      (1 / n - (1 / n) ^ 2) * (pP A ^ J).trace := by
    intro j hj
    have hj' := mem_range.mp hj
    simp only [Matrix.trace, Matrix.diag, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    rw [dr_pow hA hn hx hy, dr_pow hA hn hx hy, dr_pow hA hn hx hy]
    simp only [Matrix.smul_apply, smul_eq_mul, pP_diag hA hn]
    have : (1 / (n : ℝ)) ^ i = (1 / (n : ℝ)) ^ j * (1 / (n : ℝ)) ^ (i + 1 - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [sum_congr rfl this]; simp
end

/-- **Odd length `2 (J + 1) + 1`, `J ≥ 1`.** -/
theorem main_odd (J : ℕ) (hJ : 1 ≤ J) : ∃ (U : ℕ → ℝ) (c : ℝ), 0 < c ∧
    Er (fun n A => phi0 (2 * (J + 1)) n A - U n + c * (xX A + 1 / n * yY A)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → xX A = 0 → yY A = 0 →
      phi0 (2 * (J + 1)) n A = U n := by
  set k := 2 * (J + 1) with hk
  set S : ℕ → ℝ := fun n =>
    ∑ j ∈ range (J + 1), (-1) ^ (j + 1) * ((n - 1) * (1 / (n : ℝ)) ^ (j + 1)) with hS
  have form : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → phi0 k n A =
      (wW A ^ (k + 1)).trace - (k + 1) / 2 * (k * (1 / n) + 2 * (1 / n) *
        (S n + ∑ i ∈ range J, (-1) ^ i * dT i n A)) := by
    intro n A hA hn
    rw [phi0_eq hA hn, hk, sum_tr_B hA hn, prod_odd hA hn, sum_alt hA hn, add_zero]
  obtain ⟨C, C0, hC⟩ := trace_comb (fun i => (-1) ^ i) J (1 / 2) (by norm_num) (by
    intro z z0 z1
    obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
    linarith [(alt_geom z z0 (by linarith) N).1])
  have tr : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n →
      (wW A ^ (k + 1)).trace ≤ 1 - 3 / 20 * xX A := by
    intro n A hA hn
    rcases Nat.lt_or_ge J 2 with h | h
    · have : k + 1 = 5 := by omega
      rw [this]
      have := tr_W5 hA hn
      have := xX_nonneg hA hn
      linarith
    · exact tr_W_le hA hn _ (by omega) (by omega)
  refine ⟨fun n => 1 - (k + 1) / 2 * (k * (1 / n) + 2 * (1 / n) * S n), 3 / 20, by norm_num, ?_, ?_⟩
  · refine (Er.lead ((k + 1) * C) (by positivity)).mono fun n A hn hA => ?_
    have a := form n A hA hn
    have b := tr n A hA hn
    have c := hC n A hA hn
    have t0 := tpos hA hn
    have y0 := yY_nonneg hA hn
    have d : ∑ j ∈ range J, (-1 : ℝ) ^ j * ((pP A ^ (j + 2)).trace -
      (n - 1) * (1 / (n : ℝ)) ^ (j + 2)) = ∑ i ∈ range J, (-1) ^ i * dT i n A := rfl
    rw [d] at c
    have e := mul_le_mul_of_nonneg_left c (show 0 ≤ ((k : ℝ) + 1) * (1 / n) by positivity)
    have ty : 0 ≤ 1 / (n : ℝ) * yY A := by positivity
    have f : 0 ≤ (k : ℝ) * (1 / (n : ℝ) * yY A) := by positivity
    simp only
    rw [a]
    linarith
  · intro n A hA hn hx hy
    rw [form n A hA hn]
    have : ∑ i ∈ range J, (-1 : ℝ) ^ i * dT i n A = 0 :=
      sum_eq_zero fun i _ => by rw [dr_dT hA hn hx hy, mul_zero]
    have t := tr_reg hA hn hx k
    rw [tr_B_odd hA hn (k + 1) ⟨J + 1, by omega⟩] at t
    rw [this, t]; ring

/-- **Even length `2 (2 h + 3)`.** -/
theorem main_even (h : ℕ) : ∃ (U : ℕ → ℝ) (c : ℝ), 0 < c ∧
    Er (fun n A => phi0 (4 * h + 5) n A - U n + c * (xX A + 1 / n * yY A)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → xX A = 0 → yY A = 0 →
      phi0 (4 * h + 5) n A = U n := by
  set k := 4 * h + 5 with hk
  set J := 2 * h + 1 with hJ
  have Je : Even (J + 1) := ⟨h + 1, by omega⟩
  have kJ : k = 2 * (J + 1) + 1 := by omega
  set S : ℕ → ℝ := fun n =>
    ∑ j ∈ range (J + 1), (-1) ^ (j + 1) * ((n - 1) * (1 / (n : ℝ)) ^ (j + 1)) with hS
  set M : ℕ → ℝ := fun n => (n - 1) * (1 / (n : ℝ)) ^ (J + 1) with hM
  set U : ℕ → ℝ := fun n => 1 - (n - 1) * (1 / (n : ℝ)) ^ (J + 2) - (k + 1) / 2 * (k * (1 / n) +
    2 * (1 / n) * S n - (J + 1) * ((1 / n - (1 / n) ^ 2) * M n)) with hU
  -- the shape of `phi0`
  have odd_tr : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n →
      ∑ a ∈ range k, (bB A ^ (a + 1)).trace = S n + ∑ i ∈ range J, (-1) ^ i * dT i n A := by
    intro n A hA hn
    rw [kJ, sum_range_succ, tr_B_odd hA hn (2 * (J + 1) + 1) (by simp), add_zero, sum_tr_B hA hn,
      sum_alt hA hn]
  have MT : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (pP A ^ (J + 1)).trace = M n + dT (2 * h) n A := by
    intro n A; simp only [dT, hM, hJ]; ring
  have kc : (k : ℝ) = 2 * (J + 1) + 1 := by rw [kJ]; push_cast; ring
  have up : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → phi0 k n A ≤
      (wW A ^ (k + 1)).trace - (k + 1) / 2 * (k * (1 / n) + 2 * (1 / n) *
        (S n + ∑ i ∈ range J, (-1) ^ i * dT i n A) -
        (J + 1) * ((1 / n - (1 / n) ^ 2) * (M n + dT (2 * h) n A))) := by
    intro n A hA hn
    rw [phi0_eq hA hn, odd_tr n A hA hn]
    have := prod_even_ge hA hn (J + 1) Je
    rw [← kJ, MT] at this
    push_cast at this
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ ((k : ℝ) + 1) / 2 by positivity)
    linarith
  -- one deviation from below
  obtain ⟨D, D0, hD⟩ := trace_comb (fun i => if i = 2 * h then 1 else 0) J 0 le_rfl (by
    intro z z0 z1
    exact sum_nonneg fun i _ => by split_ifs <;> simp [z0])
  have low : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n →
      -(D * (1 / n * yY A + xX A)) ≤ dT (2 * h) n A := by
    intro n A hA hn
    have := hD n A hA hn
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hJ] at this
    simp only [show 2 * h < 2 * h + 1 by omega, if_true, zero_sub] at this
    exact this
  -- the comparison, after dividing out the common part
  have cmp : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → phi0 k n A - U n ≤
      ((wW A ^ (k + 1)).trace - 1 + (n - 1) * (1 / (n : ℝ)) ^ (J + 2)) -
      (k + 1) * (1 / n) * (∑ i ∈ range J, (-1) ^ i * dT i n A - (J + 1) / 2 * dT (2 * h) n A) +
      (k + 1) / 2 * (J + 1) * D * (1 / n * (xX A + 1 / n * yY A)) := by
    intro n A hA hn
    have a := up n A hA hn
    have t0 := tpos hA hn
    have t1 := tle hA hn
    have x0 := xX_nonneg hA hn
    have y0 := yY_nonneg hA hn
    have l := low n A hA hn
    have c1 : (0 : ℝ) ≤ (k + 1) / 2 * (J + 1) * (1 / n) ^ 2 := by positivity
    have l1 := mul_le_mul_of_nonneg_left l c1
    have c2 : (0 : ℝ) ≤ (k + 1) / 2 * (J + 1) * D * (xX A + 1 / n * yY A) := by positivity
    have l2 : (1 / (n : ℝ)) ^ 2 * ((k + 1) / 2 * (J + 1) * D * (xX A + 1 / n * yY A)) ≤
        1 / n * ((k + 1) / 2 * (J + 1) * D * (xX A + 1 / n * yY A)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) c2
    rw [hU]
    simp only
    linarith
  have dr : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → xX A = 0 → yY A = 0 →
      phi0 k n A = U n := by
    intro n A hA hn hx hy
    have z : ∀ i, dT i n A = 0 := fun i => dr_dT hA hn hx hy i
    have p := dr_prod hA hn hx hy (J + 1) Je
    rw [← kJ, MT, z, add_zero] at p
    rw [phi0_eq hA hn, odd_tr n A hA hn, p, tr_reg hA hn hx k,
      show k + 1 = 2 * (J + 2) by omega, tr_B_even hA hn]
    have t : (pP A ^ (J + 2)).trace = (n - 1) * (1 / (n : ℝ)) ^ (J + 2) := by
      have := z J; rw [dT] at this; linarith
    rw [t, (show Odd (J + 2) from ⟨h + 1, by omega⟩).neg_one_pow]
    simp only [z, mul_zero, sum_const_zero, add_zero, hU]
    push_cast [kJ]; ring
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · -- length six
    subst h0
    refine ⟨U, 3 / 2, by norm_num, ?_, dr⟩
    refine (Er.lead ((k + 1) / 2 * (J + 1) * D + 9) (by positivity)).mono fun n A hn hA => ?_
    have a := cmp n A hA hn
    have b := tr_W6 hA hn
    have c := trace_three hA hn
    have t0 := tpos hA hn
    have x0 := xX_nonneg hA hn
    have y0 := yY_nonneg hA hn
    have ty : 0 ≤ 1 / (n : ℝ) * (1 / n * yY A) := by positivity
    have ty' : 0 ≤ 1 / (n : ℝ) * yY A := by positivity
    simp only [hk, hJ, mul_zero, zero_add, Nat.reduceAdd, sum_range_one, pow_zero, one_mul,
      Nat.cast_one, Nat.cast_ofNat] at a b c ⊢
    linarith
  · -- length at least ten
    obtain ⟨C, C0, hC⟩ := trace_comb
      (fun i => (-1) ^ i - if i = 2 * h then ((J : ℝ) + 1) / 2 else 0) J (1 / 4) (by norm_num) (by
      intro z z0 z1
      obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
      simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
      simp only [show 2 * (g + 1) < J by omega, if_true]
      have e : ∑ i ∈ range J, (-1 : ℝ) ^ i * z ^ i =
          ∑ i ∈ range (2 * g + 1 + 1), (-1 : ℝ) ^ i * z ^ i + z ^ (2 * (g + 1)) := by
        rw [show J = 2 * g + 1 + 1 + 1 by omega, sum_range_succ,
          show 2 * g + 1 + 1 = 2 * (g + 1) by ring, (even_two_mul (g + 1)).neg_one_pow, one_mul]
      rw [e]
      have g1 := (alt_geom z z0 (by linarith) (2 * g + 1)).1
      have g2 : z ^ (2 * (g + 1)) ≤ (1 / 4) ^ (g + 1) := by
        rw [pow_mul]; apply pow_le_pow_left₀ (by positivity); nlinarith
      have g3 := quarter_pow g
      have g4 : (J : ℝ) = 2 * (g + 1) + 1 := by rw [hJ]; push_cast; ring
      have g5 : ((g : ℝ) + 1) * z ^ (2 * (g + 1)) ≤ (g + 1) * (1 / 4) ^ (g + 1) := by gcongr
      rw [g4]
      linarith)
    refine ⟨U, 3 / 20, by norm_num, ?_, dr⟩
    refine (Er.lead ((k + 1) / 2 * (J + 1) * D + (k + 1) * C + 1) (by positivity)).mono
      fun n A hn hA => ?_
    have a := cmp n A hA hn
    have c := hC n A hA hn
    have t0 := tpos hA hn
    have t1 := tle hA hn
    have x0 := xX_nonneg hA hn
    have y0 := yY_nonneg hA hn
    have d : ∑ j ∈ range J, ((-1 : ℝ) ^ j - if j = 2 * h then ((J : ℝ) + 1) / 2 else 0) *
        ((pP A ^ (j + 2)).trace - (n - 1) * (1 / (n : ℝ)) ^ (j + 2)) =
        ∑ i ∈ range J, (-1) ^ i * dT i n A - (J + 1) / 2 * dT (2 * h) n A := by
      change ∑ j ∈ range J, ((-1 : ℝ) ^ j - if j = 2 * h then ((J : ℝ) + 1) / 2 else 0) *
        dT j n A = _
      simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
      simp only [show 2 * h < J by omega, if_true]
    rw [d] at c
    have e := mul_le_mul_of_nonneg_left c (show 0 ≤ ((k : ℝ) + 1) * (1 / n) by positivity)
    have ty : 0 ≤ 1 / (n : ℝ) * yY A := by positivity
    have f : 0 ≤ (k : ℝ) * (1 / (n : ℝ) * yY A) := by positivity
    have f' : 0 ≤ 1 / (n : ℝ) * (1 / (n : ℝ) * yY A) := by positivity
    have tr : (wW A ^ (k + 1)).trace - 1 + (n - 1) * (1 / (n : ℝ)) ^ (J + 2) ≤
        -(3 / 20 * xX A) + 1 / n * xX A := by
      rcases sig_cases hA hn with X0 | X0
      · rw [tr_reg hA hn X0 k, show k + 1 = 2 * (J + 2) by omega, tr_B_even hA hn,
          (show Odd (J + 2) from ⟨h + 1, by omega⟩).neg_one_pow, X0]
        have := trace_ge hA hn X0 J
        linarith
      · have t := tr_W_le hA hn (k + 1) (by omega) (by omega)
        have n0 := npos hA hn
        have p1 : (1 / (n : ℝ)) ^ (J + 1) ≤ (1 / (n : ℝ)) ^ 4 :=
          pow_le_pow_of_le_one t0.le t1 (by omega)
        have p2 : ((n : ℝ) - 1) * (1 / (n : ℝ)) ^ (J + 2) ≤ (1 / (n : ℝ)) ^ (J + 1) := by
          have nt : (n : ℝ) * (1 / n) = 1 := by field_simp
          have q : (0 : ℝ) ≤ (1 / (n : ℝ)) ^ (J + 2) := by positivity
          have : ((n : ℝ) - 1) * (1 / (n : ℝ)) ^ (J + 2) =
              (n * (1 / n)) * (1 / (n : ℝ)) ^ (J + 1) - (1 / (n : ℝ)) ^ (J + 2) := by ring
          rw [this, nt, one_mul]; linarith
        have p3 : (1 / (n : ℝ)) ^ 4 ≤ 1 / n * xX A := by
          calc (1 / (n : ℝ)) ^ 4 = 1 / n * (1 / (n : ℝ)) ^ 3 := by ring
            _ ≤ _ := by gcongr
        linarith
    linarith

/-- **The part with loss at most one.** -/
theorem main_phi (k : ℕ) (hk : 4 ≤ k) (h4 : ¬ 4 ∣ k + 1) : ∃ (U : ℕ → ℝ) (c : ℝ), 0 < c ∧
    Er (fun n A => phi k n A - U n + c * (xX A + 1 / n * yY A)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → xX A = 0 → yY A = 0 →
      phi k n A = U n := by
  have : ∃ (U : ℕ → ℝ) (c : ℝ), 0 < c ∧
      Er (fun n A => phi0 k n A - U n + c * (xX A + 1 / n * yY A)) ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n → xX A = 0 → yY A = 0 →
        phi0 k n A = U n := by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
      exact main_odd J (by omega)
    · obtain ⟨h, rfl⟩ : ∃ h, j = 2 * h + 2 := ⟨(j - 2) / 2, by omega⟩
      have := main_even h
      rwa [show 4 * h + 5 = 2 * (2 * h + 2) + 1 by ring] at this
  obtain ⟨U, c, c0, h1, h2⟩ := this
  refine ⟨U, c, c0, (h1.add (phi_sub k)).mono fun n A _ _ => le_of_eq (by ring), ?_⟩
  intro n A hA hn hx hy
  rw [phi_reg k hA hn hx, h2 n A hA hn hx hy]

end SavchenkoEight
