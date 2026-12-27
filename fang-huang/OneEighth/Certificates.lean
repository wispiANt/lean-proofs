module
public import OneEighth.Compare

@[expose] public section
/-! Fourteen exact dual certificates for small dimensions. Each combines one or two distance
counts with the level constraints. All evaluation is by the kernel. -/
namespace FangHuang
open Finset

/-- Multiply a coefficient list by `1 + s X`. -/
def mulLin (s : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [s * c]
  | c, a :: l => (a + s * c) :: mulLin s a l

def krBase : ℕ → List ℤ
  | 0 => [1]
  | e+1 => mulLin 1 0 (krBase e)

def krList (e : ℕ) : ℕ → List ℤ
  | 0 => krBase e
  | j+1 => mulLin (-1) 0 (krList e j)

theorem mulLin_zero (s c : ℤ) (l : List ℤ) : (mulLin s c l).getD 0 0 = l.getD 0 0 + s * c := by
  cases l <;> simp [mulLin]

theorem mulLin_succ (s c : ℤ) (l : List ℤ) (m : ℕ) :
    (mulLin s c l).getD (m+1) 0 = l.getD (m+1) 0 + s * l.getD m 0 := by
  induction l generalizing c m with
  | nil => simp [mulLin]
  | cons a l ih =>
    cases m with
    | zero => simpa [mulLin] using mulLin_zero s a l
    | succ m => simpa [mulLin] using ih a m

def krv (j e m : ℕ) : ℤ := (krList e j).getD m 0

theorem kr_eq (j e m : ℕ) : kr j e m = krv j e m := by
  unfold krv
  induction j generalizing m with
  | zero =>
    induction e generalizing m with
    | zero => cases m <;> simp [krList, krBase, kr_zero_left]
    | succ e ih =>
      simp only [krList] at ih ⊢
      cases m with
      | zero => rw [krBase, mulLin_zero, ← ih]; simp
      | succ m => rw [krBase, mulLin_succ, ← ih, ← ih, kr_succ_right]; ring
  | succ j ih =>
    cases m with
    | zero => rw [krList, mulLin_zero, ← ih]; simp
    | succ m => rw [krList, mulLin_succ, ← ih, ← ih, kr_succ_left]; ring

def lamv (n t j : ℕ) : ℤ := ∑ d ∈ range (n+1), -((min d t : ℕ) : ℤ) * krv j (n-j) d

theorem lam_eq (n t j : ℕ) : lam n t j = lamv n t j := by
  unfold lam lamv; simp_rw [kr_eq]

def rowv (n j : ℕ) (Y : List (ℕ × ℚ)) : ℚ := (Y.map fun p => p.2 * (krv j (n-j) p.1 : ℚ)).sum

theorem certificate (n t : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (h0 : w 0 = 1)
    (tot : ∑ j ∈ range (n+1), w j = 8) (τ : ℝ) (hτ : ∑ j ∈ range (n+1), (-1)^j * w j = τ)
    (ρ : ∀ m, 0 ≤ ∑ j ∈ range (n+1), (kr j (n-j) m : ℝ) * w j)
    (Y : List (ℕ × ℚ)) (α β γ0 γ1 γ3 γn : ℚ) (hY : ∀ p ∈ Y, 0 ≤ p.2)
    (check : 3 ≤ n ∧ ∀ j ∈ range (n+1), (lamv n t j : ℚ) + rowv n j Y ≤ α + β * (-1)^j +
      (if j = 0 then γ0 else 0) + (if j = 1 then γ1 else 0) + (if j = 3 then γ3 else 0) +
      (if j = n then γn else 0)) :
    ∑ j ∈ range (n+1), (lam n t j : ℝ) * w j ≤ 8 * α + β * τ + γ0 + γ1 * w 1 + γ3 * w 3 + γn * w n := by
  obtain ⟨hn, check⟩ := check
  have hr : 0 ≤ ∑ j ∈ range (n+1), (rowv n j Y : ℝ) * w j := by
    clear check
    induction Y with
    | nil => simp [rowv]
    | cons p Y ih =>
      have e : ∑ j ∈ range (n+1), (rowv n j (p :: Y) : ℝ) * w j =
          p.2 * (∑ j ∈ range (n+1), (kr j (n-j) p.1 : ℝ) * w j) +
            ∑ j ∈ range (n+1), (rowv n j Y : ℝ) * w j := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [kr_eq]; simp only [rowv, List.map_cons, List.sum_cons]; push_cast; ring
      rw [e]
      have h1 : (0 : ℝ) ≤ p.2 := by exact_mod_cast hY p (by simp)
      exact add_nonneg (mul_nonneg h1 (ρ _)) (ih fun q hq => hY q (by simp [hq]))
  have pt : ∀ j ∈ range (n+1), (lam n t j : ℝ) * w j + (rowv n j Y : ℝ) * w j ≤
      (α + β * (-1)^j + (if j = 0 then (γ0:ℝ) else 0) + (if j = 1 then (γ1:ℝ) else 0) +
        (if j = 3 then (γ3:ℝ) else 0) + (if j = n then (γn:ℝ) else 0)) * w j := by
    intro j hj
    rw [← add_mul, lam_eq]
    refine mul_le_mul_of_nonneg_right ?_ (hw j)
    have := check j hj
    have h : (((lamv n t j : ℚ) + rowv n j Y : ℚ) : ℝ) ≤ ((α + β * (-1)^j +
      (if j = 0 then γ0 else 0) + (if j = 1 then γ1 else 0) + (if j = 3 then γ3 else 0) +
      (if j = n then γn else 0) : ℚ) : ℝ) := by exact_mod_cast this
    have cast_if (P : Prop) [Decidable P] (c : ℚ) :
        (((if P then c else 0) : ℚ) : ℝ) = if P then (c : ℝ) else 0 := by split <;> simp
    push_cast [cast_if] at h
    simpa only [cast_if] using h
  have s := sum_le_sum pt
  rw [sum_add_distrib] at s
  have pick (k : ℕ) (hk : k < n+1) (c : ℝ) :
      ∑ j ∈ range (n+1), (if j = k then c else 0) * w j = c * w k := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_eq' , ite_eq_left (mem_range.mpr hk)]
  simp only [add_mul, sum_add_distrib] at s
  rw [pick 0 (by omega), pick 1 (by omega), pick 3 (by omega), pick n (by omega), ← mul_sum, tot,
    h0] at s
  have e : ∑ j ∈ range (n+1), (β:ℝ) * (-1)^j * w j = β * τ := by
    rw [← hτ, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e] at s
  linarith

def AltOne (_ : ℕ) (w _ _ _ : ℝ) : Prop := w ≤ 13/5
def AltTwo (_ : ℕ) (w _ _ τ : ℝ) : Prop := w ≤ 73/25 ∧ w + τ/2 ≤ 3 ∧ 2*w + τ/2 ≤ 146/25
def AltThree (n : ℕ) (w v p τ : ℝ) : Prop :=
  w ≤ 47/16 ∧ w + τ/2 ≤ 3 ∧ p * (n-3) ≤ 11/50 ∧ 1 - v ≤ 11/50 + (3-w)
def AltFour (_ : ℕ) (w v p τ : ℝ) : Prop :=
  w + τ/2 ≤ 3 ∧ 1 - v ≤ 6 * (3-w) ∧ p ≤ 3/10 * (3-w)

/-- The comparison for given dimension, threshold and alternative. -/
def Certified (n t : ℕ) (P : ℕ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → w 0 = 1 → ∑ j ∈ range (n+1), w j = 8 →
    ∀ τ : ℝ, ∑ j ∈ range (n+1), (-1)^j * w j = τ →
    (∀ m, 0 ≤ ∑ j ∈ range (n+1), (kr j (n-j) m : ℝ) * w j) →
    w n * n ≤ w 1 → 0 ≤ τ ∧ τ ≤ 1 → P n (w 1) (w 3) (w n) τ →
    ∑ j ∈ range (n+1), (lam n t j : ℝ) * w j ≤
      lam n t 0 + 3 * lam n t 1 + 3 * lam n t 2 + lam n t 3

theorem cert_6_4 : Certified 6 4 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 6 4 w hw h0 tot τ hτ ρ [(4, 1/2)] (3/2) (2) (-180) (24) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 6 4 0 = -184 := by rw [lam_eq]; decide +kernel
  have l1 : lam 6 4 1 = 26 := by rw [lam_eq]; decide +kernel
  have l2 : lam 6 4 2 = 4 := by rw [lam_eq]; decide +kernel
  have l3 : lam 6 4 3 = -2 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 6
  norm_num at h top H ⊢
  linarith

theorem cert_6_4_four : Certified 6 4 AltFour := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 6 4 w hw h0 tot τ hτ ρ [(4, 7/4), (5, 5/2)] (21/4) (2) (-150) (4) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 6 4 0 = -184 := by rw [lam_eq]; decide +kernel
  have l1 : lam 6 4 1 = 26 := by rw [lam_eq]; decide +kernel
  have l2 : lam 6 4 2 = 4 := by rw [lam_eq]; decide +kernel
  have l3 : lam 6 4 3 = -2 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltFour] at H
  have w3 := hw 3
  have wn := hw 6
  norm_num at h top H ⊢
  linarith

theorem cert_7_3 : Certified 7 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 7 3 w hw h0 tot τ hτ ρ [(5, 1/3)] (20/3) (11/3) (-1048/3) (16) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 7 3 0 = -346 := by rw [lam_eq]; decide +kernel
  have l1 : lam 7 3 1 = 22 := by rw [lam_eq]; decide +kernel
  have l2 : lam 7 3 2 = 10 := by rw [lam_eq]; decide +kernel
  have l3 : lam 7 3 3 = 2 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 7
  norm_num at h top H ⊢
  linarith

theorem cert_7_4 : Certified 7 4 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 7 4 w hw h0 tot τ hτ ρ [(5, 1)] (6) (5) (-400) (32) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 7 4 0 = -410 := by rw [lam_eq]; decide +kernel
  have l1 : lam 7 4 1 = 42 := by rw [lam_eq]; decide +kernel
  have l2 : lam 7 4 2 = 10 := by rw [lam_eq]; decide +kernel
  have l3 : lam 7 4 3 = -2 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 7
  norm_num at h top H ⊢
  linarith

theorem cert_7_5 : Certified 7 5 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 7 5 w hw h0 tot τ hτ ρ [(5, 1)] (3) (3) (-424) (48) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 7 5 0 = -439 := by rw [lam_eq]; decide +kernel
  have l1 : lam 7 5 1 = 57 := by rw [lam_eq]; decide +kernel
  have l2 : lam 7 5 2 = 5 := by rw [lam_eq]; decide +kernel
  have l3 : lam 7 5 3 = -3 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 7
  norm_num at h top H ⊢
  linarith

theorem cert_8_5 : Certified 8 5 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 8 5 w hw h0 tot τ hτ ρ [(5, 2/3), (6, 1/3)] (20/3) (7) (-944) (256/3) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 8 5 0 = -977 := by rw [lam_eq]; decide +kernel
  have l1 : lam 8 5 1 = 99 := by rw [lam_eq]; decide +kernel
  have l2 : lam 8 5 2 = 15 := by rw [lam_eq]; decide +kernel
  have l3 : lam 8 5 3 = -5 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 8
  norm_num at h top H ⊢
  linarith

theorem cert_9_3 : Certified 9 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 9 3 w hw h0 tot τ hτ ρ [(7, 1/3)] (49/3) (22/3) (-4472/3) (64/3) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 9 3 0 = -1479 := by rw [lam_eq]; decide +kernel
  have l1 : lam 9 3 1 = 37 := by rw [lam_eq]; decide +kernel
  have l2 : lam 9 3 2 = 21 := by rw [lam_eq]; decide +kernel
  have l3 : lam 9 3 3 = 9 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 9
  norm_num at h top H ⊢
  linarith

theorem cert_9_5 : Certified 9 5 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 9 5 w hw h0 tot τ hτ ρ [(7, 4/5)] (119/5) (88/5) (-10648/5) (704/5) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 9 5 0 = -2117 := by rw [lam_eq]; decide +kernel
  have l1 : lam 9 5 1 = 163 := by rw [lam_eq]; decide +kernel
  have l2 : lam 9 5 2 = 35 := by rw [lam_eq]; decide +kernel
  have l3 : lam 9 5 3 = -5 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 9
  norm_num at h top H ⊢
  linarith

theorem cert_9_6 : Certified 9 6 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 9 6 w hw h0 tot τ hτ ρ [(6, 1/4)] (49/4) (19/2) (-8991/4) (837/4) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 9 6 0 = -2247 := by rw [lam_eq]; decide +kernel
  have l1 : lam 9 6 1 = 219 := by rw [lam_eq]; decide +kernel
  have l2 : lam 9 6 2 = 21 := by rw [lam_eq]; decide +kernel
  have l3 : lam 9 6 3 = -9 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 9
  norm_num at h top H ⊢
  linarith

theorem cert_11_3 : Certified 11 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 11 3 w hw h0 tot τ hτ ρ [(9, 1/3)] (30) (37/3) (-6088) (80/3) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 11 3 0 = -6064 := by rw [lam_eq]; decide +kernel
  have l1 : lam 11 3 1 = 56 := by rw [lam_eq]; decide +kernel
  have l2 : lam 11 3 2 = 36 := by rw [lam_eq]; decide +kernel
  have l3 : lam 11 3 3 = 20 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 11
  norm_num at h top H ⊢
  linarith

theorem cert_11_7 : Certified 11 7 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 11 7 w hw h0 tot τ hτ ρ [(7, 1/4)] (44) (77/2) (-10952) (821) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 11 7 0 = -10952 := by rw [lam_eq]; decide +kernel
  have l1 : lam 11 7 1 = 848 := by rw [lam_eq]; decide +kernel
  have l2 : lam 11 7 2 = 84 := by rw [lam_eq]; decide +kernel
  have l3 : lam 11 7 3 = -28 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 11
  norm_num at h top H ⊢
  linarith

theorem cert_13_3 : Certified 13 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 13 3 w hw h0 tot τ hτ ρ [(9, 1/37)] (1705/37) (385/37) (-906728/37) (1328/37) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 13 3 0 = -24469 := by rw [lam_eq]; decide +kernel
  have l1 : lam 13 3 1 = 79 := by rw [lam_eq]; decide +kernel
  have l2 : lam 13 3 2 = 55 := by rw [lam_eq]; decide +kernel
  have l3 : lam 13 3 3 = 35 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 13
  norm_num at h top H ⊢
  linarith

theorem cert_15_3 : Certified 15 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 15 3 w hw h0 tot τ hτ ρ [(11, 1/56)] (949/14) (793/56) (-687565/7) (41) (0) (0)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 15 3 0 = -98166 := by rw [lam_eq]; decide +kernel
  have l1 : lam 15 3 1 = 106 := by rw [lam_eq]; decide +kernel
  have l2 : lam 15 3 2 = 78 := by rw [lam_eq]; decide +kernel
  have l3 : lam 15 3 3 = 54 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 15
  norm_num at h top H ⊢
  linarith

theorem cert_17_3 : Certified 17 3 AltTwo := by
  intro w hw h0 tot τ hτ ρ top t1 H
  have h := certificate 17 3 w hw h0 tot τ hτ ρ [(13, 2/949)] (23510257/257179) (4002/271) (-101108423892/257179) (15636/271) (0) (6324/271)
    (by decide +kernel) (by decide +kernel)
  have l0 : lam 17 3 0 = -393043 := by rw [lam_eq]; decide +kernel
  have l1 : lam 17 3 1 = 137 := by rw [lam_eq]; decide +kernel
  have l2 : lam 17 3 2 = 105 := by rw [lam_eq]; decide +kernel
  have l3 : lam 17 3 3 = 77 := by rw [lam_eq]; decide +kernel
  rw [l0, l1, l2, l3]
  simp only [AltTwo] at H
  have w3 := hw 3
  have wn := hw 17
  norm_num at h top H ⊢
  linarith


end FangHuang
