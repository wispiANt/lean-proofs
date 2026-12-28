module

public import FixedProof.Ma.Thresh
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 5, Case 2: the weights `Q_j`, `α_j` and (5.9), (5.10). -/
open Finset
namespace Ma
variable {r t s p i : ℕ}

/-- What is used of the numbers `c_j`: (2.3) and the comparison of `c_i` with `c_1`. -/
structure Cf (r s : ℕ) (c : ℕ → ℝ) : Prop where
  one : (r.choose 2 : ℝ) ≤ c 1
  big : 2 ≤ s → (2 : ℝ) ^ r - r - 1 ≤ c 1
  low : 2 ≤ s → ∀ i, 1 ≤ i → i ≤ r - 1 → (r.choose (i + 1) : ℝ) ≤ c i
  up : ∀ i, 2 ≤ i → i ≤ r - 1 → 3 * c i ≤ c 1 * (r - 2).choose (i - 1)

/-- `Qr k` is Ma's `Q_{b-k}` with `b = r - 1` -/
noncomputable def Qr (c : ℕ → ℝ) (D : ℝ) (s b : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (c (b - k) + ((s - (b - k) : ℕ) : ℝ) * Qr c D s b k) / (D + (b - k : ℕ) - 1)

/-- Ma's `Q_j` -/
noncomputable def Q (c : ℕ → ℝ) (D : ℝ) (s b j : ℕ) : ℝ := Qr c D s b (b - j)

theorem Q_top (c : ℕ → ℝ) (D : ℝ) (s b : ℕ) : Q c D s b b = 0 := by simp [Q, Qr]

theorem Q_rec (c : ℕ → ℝ) (D : ℝ) {s b i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ b) :
    Q c D s b (i - 1) = (c i + ((s - i : ℕ) : ℝ) * Q c D s b i) / (D + i - 1) := by
  rw [Q, show b - (i - 1) = (b - i) + 1 by omega, Qr, show b - (b - i) = i by omega, Q]

/-- `s Q_0 C(p,s) = ∑ c_j C(p,s-j)` -/
theorem Q_tail (c : ℕ → ℝ) {D : ℝ} {b : ℕ} (hsp : s ≤ p) (hD : D = p - s + 1) : ∀ k ≤ b, b - k ≤ s →
    ∑ j ∈ Icc (b - k + 1) b, c j * (if j ≤ s then (p.choose (s - j) : ℝ) else 0) =
      Q c D s b (b - k) * ((s - (b - k) : ℕ) : ℝ) * p.choose (s - (b - k)) := by
  intro k
  induction k with
  | zero => intro _ _; rw [Nat.sub_zero, Q_top, Icc_eq_empty (by omega)]; simp
  | succ k ih =>
    intro hk hs
    obtain ⟨i, hi⟩ : ∃ i, b - k = i := ⟨_, rfl⟩
    have h1 : b - (k + 1) = i - 1 := by omega
    rw [h1] at hs ⊢
    rw [show i - 1 + 1 = i by omega]
    by_cases his : i ≤ s
    · rw [← Finset.sum_Ioc_add_eq_sum_Icc (show i ≤ b by omega)]
      have e1 : Ioc i b = Icc (i + 1) b := by ext x; simp only [mem_Ioc, mem_Icc]; omega
      rw [e1]
      have h2 := ih (by omega) (by omega)
      rw [hi] at h2
      rw [h2, ite_eq_left his, Q_rec c D (by omega) (by omega)]
      have h3 := row (show 1 ≤ s - (i - 1) by omega) p
      rw [show s - (i - 1) - 1 = s - i by omega] at h3
      have h4 : (p.choose (s - (i - 1)) : ℝ) * ((s - (i - 1) : ℕ) : ℝ) = p.choose (s - i) * ((p - (s - i) : ℕ) : ℝ) := by exact_mod_cast h3
      have h5 : ((p - (s - i) : ℕ) : ℝ) = D + i - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub his, hD]; ring
      have h6 : D + i - 1 ≠ 0 := by
        rw [← h5]; exact_mod_cast (show p - (s - i) ≠ 0 by omega)
      rw [h5] at h4
      rw [mul_assoc (_ / _), mul_comm ((s - (i - 1) : ℕ) : ℝ) _, h4]
      field_simp
      ring
    · rw [show s - (i - 1) = 0 by omega, Nat.cast_zero, mul_zero, zero_mul]
      refine sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (by have := (mem_Icc.mp hj).1; omega), mul_zero]

theorem pow_ge (hr : 3 ≤ r) : 3 * r ≤ 2 ^ r + 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

theorem pow_ge' (hr : 4 ≤ r) : r * (r + 2) ≤ 2 * 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; nlinarith

/-- `e_i ≤ (r - 2) e_{i-1}` -/
theorem e_step (hi : 1 ≤ i) : (r - 2).choose i ≤ (r - 2) * (r - 2).choose (i - 1) := by
  have h := Nat.choose_succ_right_eq (r - 2) (i - 1)
  rw [show i - 1 + 1 = i by omega] at h
  calc (r - 2).choose i ≤ (r - 2).choose i * i := Nat.le_mul_of_pos_right _ (by omega)
    _ = (r - 2).choose (i - 1) * (r - 2 - (i - 1)) := h
    _ ≤ (r - 2).choose (i - 1) * (r - 2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := mul_comm _ _

/-- `C(r,i+1) i (i+1) = r (r-1) C(r-2,i-1)` -/
theorem choose_two_down (hr : 2 ≤ r) (hi : 1 ≤ i) : r.choose (i + 1) * (i * (i + 1)) = r * (r - 1) * (r - 2).choose (i - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (q + 1) (j + 1)
  have h2 := Nat.add_one_mul_choose_eq q j
  simp only [show q + 2 - 1 = q + 1 by omega, Nat.add_sub_cancel]
  calc (q + 1 + 1).choose (j + 1 + 1) * ((j + 1) * (j + 1 + 1)) = ((q + 1 + 1).choose (j + 1 + 1) * (j + 1 + 1)) * (j + 1) := by ring
    _ = (q + 1 + 1) * ((q + 1).choose (j + 1) * (j + 1)) := by rw [← h1]; ring
    _ = _ := by rw [← h2]; ring

/-- the setting of Case 2 -/
structure Case2 (r t s : ℕ) (c : ℕ → ℝ) (D : ℝ) : Prop where
  hr : 3 ≤ r
  hs : 2 ≤ s
  cf : Cf r s c
  hD : D = t - (r - 1) + (r - 1) * s
  big : c 1 * s < D

namespace Case2
variable {c : ℕ → ℝ} {D : ℝ}

theorem tau (h : Case2 r t s c D) : ((2 : ℝ) ^ r - 2 * r) * s ≤ t - (r - 1) ∧ (r - 1) * (s : ℝ) ≤ t - (r - 1) ∧ 0 < D ∧ (0 : ℝ) < s ∧ (3 : ℝ) ≤ r := by
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast h.hr
  have sR : (2 : ℝ) ≤ s := by exact_mod_cast h.hs
  have h1 := h.cf.big h.hs
  have h2 := h.big
  have h3 : ((2 : ℝ) ^ r - r - 1) * s ≤ c 1 * s := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : (3 : ℝ) * r ≤ 2 ^ r + 1 := by exact_mod_cast pow_ge h.hr
  have h5 : ((2 : ℝ) ^ r - 2 * r) * s ≤ t - (r - 1) := by rw [h.hD] at h2; nlinarith
  have h6 : (r - 1) * (s : ℝ) ≤ ((2 : ℝ) ^ r - 2 * r) * s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 : 0 < D := by rw [h.hD]; nlinarith
  exact ⟨h5, h6.trans h5, h7, by linarith, rR⟩

theorem c_pos (h : Case2 r t s c D) (h1 : 1 ≤ i) (h2 : i ≤ r - 1) : 0 < c i := by
  refine lt_of_lt_of_le ?_ (h.cf.low h.hs i h1 h2)
  exact_mod_cast Nat.choose_pos (by have := h.hr; omega)

/-- `c_i / (D+i-1) ≤ Q_{i-1}`, positivity and `Q_i ≤ e_i / s` -/
theorem bounds (h : Case2 r t s c D) : ∀ k ≤ r - 1, 0 ≤ Q c D s (r - 1) (r - 1 - k) ∧
    (1 ≤ r - 1 - k → Q c D s (r - 1) (r - 1 - k) * s ≤ (r - 2).choose (r - 1 - k)) := by
  have hr := h.hr
  obtain ⟨-, -, D0, s0, rR⟩ := h.tau
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, Q_top]
    exact ⟨le_rfl, fun _ => by rw [zero_mul]; positivity⟩
  | succ k ih =>
    intro hk
    obtain ⟨i, hi⟩ : ∃ i, r - 1 - k = i := ⟨_, rfl⟩
    have h0 := ih (by omega)
    rw [hi] at h0
    rw [show r - 1 - (k + 1) = i - 1 by omega, Q_rec c D (by omega) (by omega)]
    have iR : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hd : 0 < D + i - 1 := by linarith
    have hc := h.c_pos (i := i) (by omega) (by omega)
    refine ⟨div_nonneg (add_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) h0.1)) hd.le, fun hi1 => ?_⟩
    have h1 := h0.2 (by omega)
    have h2 : ((s - i : ℕ) : ℝ) * Q c D s (r - 1) i ≤ (r - 2).choose i := by
      refine le_trans (mul_le_mul_of_nonneg_right (show ((s - i : ℕ) : ℝ) ≤ s by exact_mod_cast Nat.sub_le _ _) h0.1) ?_
      rw [mul_comm]; exact h1
    have h3 := h.cf.up i (by omega) (by omega)
    have h4 : ((r - 2).choose i : ℝ) ≤ (r - 2) * (r - 2).choose (i - 1) := by
      have := e_step (r := r) (i := i) (by omega)
      have h5 : (((r - 2).choose i : ℕ) : ℝ) ≤ ((r - 2 : ℕ) : ℝ) * (r - 2).choose (i - 1) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega)] at h5
    have h5 : 3 * ((r : ℝ) - 2) ≤ 2 * c 1 := by
      have h6 := h.cf.one
      have h7 : (2 : ℝ) * r.choose 2 = r * (r - 1) := by
        have := congrArg (Nat.cast : ℕ → ℝ) (two_mul_choose_two r)
        push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at this; exact this
      nlinarith
    have he : (0 : ℝ) ≤ (r - 2).choose (i - 1) := Nat.cast_nonneg _
    have h6 : c i + ((s - i : ℕ) : ℝ) * Q c D s (r - 1) i ≤ c 1 * (r - 2).choose (i - 1) := by
      have := mul_le_mul_of_nonneg_right h5 he
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have h7 := mul_le_mul_of_nonneg_right h6 s0.le
    have h8 := mul_le_mul_of_nonneg_left h.big.le he
    have h9 : ((r - 2).choose (i - 1) : ℝ) * D ≤ (r - 2).choose (i - 1) * (D + i - 1) := mul_le_mul_of_nonneg_left (by linarith) he
    nlinarith

theorem Q_ge (h : Case2 r t s c D) (h1 : 1 ≤ i) (h2 : i ≤ r - 1) : c i / (D + i - 1) ≤ Q c D s (r - 1) (i - 1) := by
  obtain ⟨-, -, D0, -, -⟩ := h.tau
  have h0 := (h.bounds (r - 1 - i) (by omega)).1
  rw [show r - 1 - (r - 1 - i) = i by omega] at h0
  rw [Q_rec c D h1 h2]
  have iR : (1 : ℝ) ≤ i := by exact_mod_cast h1
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0)) (by linarith)

/-- `Q_j` with `Q_0` truncated at `1/s` -/
noncomputable def Qt (c : ℕ → ℝ) (D : ℝ) (s b j : ℕ) : ℝ := if j = 0 then min (Q c D s b 0) (1 / s) else Q c D s b j

/-- Ma's `α_j` -/
noncomputable def al (c : ℕ → ℝ) (D : ℝ) (s r j : ℕ) : ℝ := Qt c D s (r - 1) j / (r - 2).choose j

theorem Qt_zero (h : Case2 r t s c D) : c 1 / D ≤ Qt c D s (r - 1) 0 := by
  obtain ⟨-, -, D0, s0, -⟩ := h.tau
  rw [Qt, ite_eq_left rfl]
  refine le_min ?_ ?_
  · have := h.Q_ge (i := 1) le_rfl (by have := h.hr; omega)
    simpa using this
  · rw [div_le_div_iff₀ D0 s0]; linarith [h.big]

/-- **(5.9) and (5.10)** -/
theorem alp (h : Case2 r t s c D) : Alp r t s (al c D s r) := by
  have hr := h.hr
  obtain ⟨t1, t2, D0, s0, rR⟩ := h.tau
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by have := h.hs; omega)
  have c1 := h.c_pos (i := 1) le_rfl (by omega)
  have ep : ∀ j ≤ r - 2, (0 : ℝ) < (r - 2).choose j := fun j hj => by exact_mod_cast Nat.choose_pos hj
  have Qp : ∀ j < r - 1, 0 < Qt c D s (r - 1) j := fun j hj => by
    by_cases h0 : j = 0
    · subst h0; exact (div_pos c1 D0).trans_le h.Qt_zero
    · rw [Qt, ite_eq_right h0]
      have h1 := h.Q_ge (i := j + 1) (by omega) (by omega)
      refine lt_of_lt_of_le (div_pos (h.c_pos (i := j + 1) (by omega) (by omega)) ?_) h1
      push_cast; have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith
  have tp : (0 : ℝ) < t - (r - 1) := by nlinarith
  refine ⟨?_, fun j hj => div_pos (Qp j hj) (ep j (by omega)), fun j hj => ?_, ?_, fun i i1 i2 i3 => ?_, ?_, by nlinarith⟩
  · have : (r : ℝ) < t + 1 := by linarith
    exact_mod_cast this.le
  · rw [al, div_mul_eq_mul_div, div_le_one (ep j (by omega))]
    by_cases h0 : j = 0
    · subst h0
      rw [Qt, ite_eq_left rfl, Nat.choose_zero_right, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le).trans ?_
      rw [one_div, inv_mul_cancel₀ s0.ne']
    · rw [Qt, ite_eq_right h0]
      have := (h.bounds (r - 1 - j) (by omega)).2 (by omega)
      rwa [show r - 1 - (r - 1 - j) = j by omega] at this
  · rw [al, Nat.choose_zero_right, Nat.cast_one, div_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.Qt_zero tp.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ D0]
    have h1 : D ≤ 2 * (t - (r - 1)) := by rw [h.hD]; linarith
    have h2 := h.cf.big h.hs
    have h4 : (3 : ℝ) * r ≤ 2 ^ r + 1 := by exact_mod_cast pow_ge h.hr
    have h5 : 2 * ((r : ℝ) - 1) ≤ c 1 := by linarith
    have := mul_le_mul_of_nonneg_right h5 tp.le
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ r - 1 by linarith)
    nlinarith
  · have i0 : i - 1 ≠ 0 := by omega
    rw [al, Qt, ite_eq_right i0, div_mul_eq_mul_div, one_le_div (ep _ (by omega))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.Q_ge (i := i) (by omega) (by omega)) tp.le)
    have iR : (2 : ℝ) ≤ i := by exact_mod_cast i1
    have hd : 0 < D + i - 1 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.cf.low h.hs i (by omega) (by omega)) tp.le)
    have h1 : (r.choose (i + 1) : ℝ) * (i * (i + 1)) = r * (r - 1) * (r - 2).choose (i - 1) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (choose_two_down (r := r) (i := i) (by omega) (by omega))
      push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at this; exact this
    have ii : (0 : ℝ) < i * (i + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ ii
    have e1 : (r.choose (i + 1) : ℝ) * (t - (r - 1)) * (i * (i + 1)) = r * (r - 1) * (r - 2).choose (i - 1) * (t - (r - 1)) := by
      rw [← h1]; ring
    rw [e1]
    have i4 : (i : ℝ) ≤ r - 2 := by
      have : (i : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := by exact_mod_cast i2
      rwa [Nat.cast_sub (by omega)] at this
    have i5 : (i : ℝ) ≤ s := by exact_mod_cast i3
    have h2 : (i : ℝ) * (i + 1) ≤ (r - 2) * (r - 1) := mul_le_mul i4 (by linarith) (by linarith) (by linarith)
    have h3 : D + i - 1 ≤ (t - (r - 1)) + r * s := by rw [h.hD]; nlinarith
    have h4 : ((r : ℝ) - 2) * (r * s) ≤ 2 * (t - (r - 1)) := by
      have h5 : (r : ℝ) * (r + 2) ≤ 2 * 2 ^ r := by exact_mod_cast pow_ge' (show 4 ≤ r by omega)
      have h6 : ((r : ℝ) - 2) * r ≤ 2 * (2 ^ r - 2 * r) := by nlinarith
      have := mul_le_mul_of_nonneg_right h6 s0.le
      nlinarith
    have h5 : ((r : ℝ) - 2) * (D + i - 1) ≤ r * (t - (r - 1)) := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r - 2 by linarith)
      nlinarith
    have h6 : (D + i - 1) * (i * (i + 1)) ≤ (r - 1) * (r * (t - (r - 1))) := by
      have a1 := mul_le_mul_of_nonneg_left h2 hd.le
      have a2 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ r - 1 by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left h6 (ep (i - 1) (by omega)).le
    nlinarith
  · have i0 : r - 2 ≠ 0 := by omega
    rw [al, Qt, ite_eq_right i0, Nat.choose_self, Nat.cast_one, div_one]
    have h1 := h.Q_ge (i := r - 1) (by omega) le_rfl
    rw [show r - 1 - 1 = r - 2 by omega] at h1
    have h2 := h.cf.low h.hs (r - 1) (by omega) le_rfl
    rw [show r - 1 + 1 = r by omega, Nat.choose_self, Nat.cast_one] at h2
    have h3 : D + ((r - 1 : ℕ) : ℝ) - 1 = t - 1 + (r - 1) * s := by
      rw [h.hD, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3] at h1
    have h4 : (0 : ℝ) < t - 1 + (r - 1) * s := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h1 h4.le
    rw [div_mul_cancel₀ _ h4.ne'] at h5
    linarith

end Case2
end Ma
