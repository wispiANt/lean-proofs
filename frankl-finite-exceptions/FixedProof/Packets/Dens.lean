module

public import FixedProof.Packets.WordOp

@[expose] public section

/-!
# Densities of the words read at different times

`X.A s = ∏ (1 - s v)` against `exp (-s V - s² / 2)`, on the region `s V ≥ -|s|`.
-/

open Finset LastTools

namespace Packets

/-- logarithm of `1 - y` to third order -/
lemma log_one_sub {y : ℝ} (h : |y| ≤ 1 / 4) : |Real.log (1 - y) - (-y - y ^ 2 / 2)| ≤ 4 / 3 * |y| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := y) (by linarith) 2
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  norm_num at h1
  have h2 : |y| ^ 3 / (1 - |y|) ≤ 4 / 3 * |y| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |y| ^ 3 := by positivity
    nlinarith
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  congr 1; ring

/-- Gaussian decay -/
noncomputable def cG : ℝ := 2 * (24 ^ 4 * Nat.factorial 4) * Real.exp 7

lemma cG_ge : 1 ≤ cG := by
  have h1 : (1 : ℝ) ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
  unfold cG; norm_num [Nat.factorial]; linarith

lemma gauss (s : ℝ) : Real.exp (|s| - s ^ 2 / 12) ≤ cG / 2 * w s ^ 4 := by
  have h1 := Real.pow_div_factorial_le_exp (1 / 24 + s ^ 2 / 24) (by positivity) 4
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (1 + s ^ 2) ^ 4 = 24 ^ 4 * (1 / 24 + s ^ 2 / 24) ^ 4 := by ring
  rw [w, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), h2]
  have h3 : |s| - s ^ 2 / 12 + (1 / 24 + s ^ 2 / 24) ≤ 7 := by nlinarith [sq_nonneg (|s| - 12), sq_abs s]
  calc _ ≤ Real.exp (|s| - s ^ 2 / 12) * (24 ^ 4 * (Real.exp (1 / 24 + s ^ 2 / 24) * (Nat.factorial 4))) := by gcongr
    _ = 24 ^ 4 * (Nat.factorial 4) * Real.exp (|s| - s ^ 2 / 12 + (1 / 24 + s ^ 2 / 24)) := by
        rw [Real.exp_add (|s| - s ^ 2 / 12)]; ring
    _ ≤ 24 ^ 4 * (Nat.factorial 4) * Real.exp 7 := by gcongr
    _ = _ := by unfold cG; ring

lemma poly_w (s : ℝ) : (s ^ 2 + 2 * |s| ^ 3) * w s ^ 2 ≤ 2 := by
  have h : 0 ≤ |s| := abs_nonneg s
  unfold w
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← sq_abs s]
  nlinarith [sq_nonneg (|s| ^ 2 - |s|), mul_nonneg h h]

lemma abs_exp_sub_le (a b m : ℝ) (ha : a ≤ m) (hb : b ≤ m) : |Real.exp a - Real.exp b| ≤ Real.exp m * |a - b| := by
  have key : ∀ a b, a ≤ m → b ≤ a → Real.exp a - Real.exp b ≤ Real.exp m * (a - b) := by
    intro a b h1 h2
    have h3 := Real.add_one_le_exp (b - a)
    have h4 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h5 := Real.exp_le_exp.2 h1
    have h6 := Real.exp_pos a
    calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by rw [h4]; ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left (by linarith) h6.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]; exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a hb h

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- sum of the squares of the scores of the letters -/
noncomputable def Qs (x : X.ι → Fin r) : ℝ := ∑ p, X.v p (x p) ^ 2

/-- the limit density -/
noncomputable def Bd (s V : ℝ) : ℝ := Real.exp (-s * V - s ^ 2 / 2)

lemma v_le' (p : X.ι) (j : Fin r) : |X.v p j| ≤ r * X.τ := (X.v_le p j).trans (X.a_le p)

lemma Qs_nonneg (x : X.ι → Fin r) : 0 ≤ X.Qs x := sum_nonneg fun _ _ => sq_nonneg _

lemma sv_le {s : ℝ} (hs : |s| * (r * X.τ) ≤ 1 / 4) (p : X.ι) (j : Fin r) : |s * X.v p j| ≤ 1 / 4 := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (X.v_le' p j) (abs_nonneg _)).trans hs

lemma A_pos {s : ℝ} (hs : |s| * (r * X.τ) ≤ 1 / 4) (x : X.ι → Fin r) : 0 < X.A s x :=
  prod_pos fun p _ => by linarith [(abs_le.1 (X.sv_le hs p (x p))).2]

lemma log_A {s : ℝ} (hs : |s| * (r * X.τ) ≤ 1 / 4) (x : X.ι → Fin r) :
    |Real.log (X.A s x) - (-s * X.V x - s ^ 2 / 2 * X.Qs x)| ≤ 4 / 3 * (|s| ^ 3 * (r * X.τ)) * X.Qs x := by
  have e : Real.log (X.A s x) - (-s * X.V x - s ^ 2 / 2 * X.Qs x) =
      ∑ p, (Real.log (1 - s * X.v p (x p)) - (-(s * X.v p (x p)) - (s * X.v p (x p)) ^ 2 / 2)) := by
    unfold A V Qs
    rw [Real.log_prod fun p _ => by linarith [(abs_le.1 (X.sv_le hs p (x p))).2]]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold Qs; rw [mul_sum]
  refine sum_le_sum fun p _ => (log_one_sub (X.sv_le hs p (x p))).trans ?_
  rw [abs_mul, mul_pow]
  have h1 := X.v_le' p (x p)
  calc 4 / 3 * (|s| ^ 3 * |X.v p (x p)| ^ 3) = 4 / 3 * (|s| ^ 3 * |X.v p (x p)|) * |X.v p (x p)| ^ 2 := by ring
    _ ≤ 4 / 3 * (|s| ^ 3 * (r * X.τ)) * |X.v p (x p)| ^ 2 := by gcongr
    _ = _ := by rw [sq_abs]

lemma A_le {s : ℝ} (hs : |s| * (r * X.τ) ≤ 1 / 4) (x : X.ι → Fin r) (hV : -|s| ≤ s * X.V x) :
    X.A s x ≤ Real.exp (|s| - s ^ 2 / 6 * X.Qs x) := by
  rw [← Real.log_le_iff_le_exp (X.A_pos hs x)]
  have h1 := (abs_le.1 (X.log_A hs x)).2
  have h2 := X.Qs_nonneg x
  have h3 : 4 / 3 * (|s| ^ 3 * (r * X.τ)) * X.Qs x ≤ s ^ 2 / 3 * X.Qs x := by
    have : 4 / 3 * (|s| ^ 3 * (r * X.τ)) ≤ s ^ 2 / 3 := by
      rw [← sq_abs s, show |s| ^ 3 * (r * X.τ) = |s| ^ 2 * (|s| * (r * X.τ)) by ring]
      nlinarith [sq_nonneg |s|]
    gcongr
  linarith

/-- comparison where the sum of squares is not small -/
lemma AB_main {s : ℝ} (hs : |s| * (r * X.τ) ≤ 1 / 4) (x : X.ι → Fin r) (hV : -|s| ≤ s * X.V x) (hQ : 1 / 2 ≤ X.Qs x) :
    |X.A s x - Bd s (X.V x)| ≤ cG * w s ^ 2 * (|X.Qs x - 1| + r * X.τ) := by
  have hp := X.A_pos hs x
  have hτ : 0 ≤ r * X.τ := by have := X.τ_pos; positivity
  have h1 := X.log_A hs x
  have h2 : Real.log (X.A s x) ≤ |s| - s ^ 2 / 12 := by
    rw [Real.log_le_iff_le_exp hp]
    refine (X.A_le hs x hV).trans (Real.exp_le_exp.2 ?_)
    nlinarith [sq_nonneg s]
  have h3 : -s * X.V x - s ^ 2 / 2 ≤ |s| - s ^ 2 / 12 := by nlinarith [sq_nonneg s]
  have h4 := abs_exp_sub_le _ _ _ h2 h3
  rw [Real.exp_log hp] at h4
  refine h4.trans ?_
  set q := |X.Qs x - 1| with hq
  have q0 : 0 ≤ q := abs_nonneg _
  have h5 : |Real.log (X.A s x) - (-s * X.V x - s ^ 2 / 2)| ≤ (s ^ 2 + 2 * |s| ^ 3) * (q + r * X.τ) := by
    have e : Real.log (X.A s x) - (-s * X.V x - s ^ 2 / 2) =
        (Real.log (X.A s x) - (-s * X.V x - s ^ 2 / 2 * X.Qs x)) + -(s ^ 2 / 2) * (X.Qs x - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 (le_of_eq (abs_mul _ _))).trans ?_)
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
    have h6 : X.Qs x ≤ 1 + q := by linarith [le_abs_self (X.Qs x - 1)]
    have h7 : 4 / 3 * (|s| ^ 3 * (r * X.τ)) * X.Qs x ≤ 4 / 3 * (|s| ^ 3 * (r * X.τ)) * (1 + q) := by gcongr
    have h8 : |s| ^ 3 * (r * X.τ) ≤ s ^ 2 / 4 := by
      rw [← sq_abs s, show |s| ^ 3 * (r * X.τ) = |s| ^ 2 * (|s| * (r * X.τ)) by ring]
      nlinarith [sq_nonneg |s|]
    have h9 := mul_le_mul_of_nonneg_right h8 q0
    have a1 : 0 ≤ |s| ^ 3 * (r * X.τ) := by positivity
    have a2 : 0 ≤ s ^ 2 * (r * X.τ) := by positivity
    have a3 : 0 ≤ |s| ^ 3 * q := by positivity
    have a4 : 0 ≤ s ^ 2 * q := by positivity
    linarith
  have hw := w_pos s
  calc _ ≤ (cG / 2 * w s ^ 4) * ((s ^ 2 + 2 * |s| ^ 3) * (q + r * X.τ)) := by
        have := gauss s; have := cG_ge; gcongr
    _ = cG / 2 * w s ^ 2 * ((s ^ 2 + 2 * |s| ^ 3) * w s ^ 2) * (q + r * X.τ) := by ring
    _ ≤ cG / 2 * w s ^ 2 * 2 * (q + r * X.τ) := by have := poly_w s; have := cG_ge; gcongr
    _ = _ := by ring

/-- the error function -/
noncomputable def Er (x : X.ι → Fin r) : ℝ :=
  |X.Qs x - 1| + r * X.τ + (if X.Qs x < 1 / 2 then Real.exp (r * X.R) * (1 + (r * X.R) ^ 2) ^ 2 else 0)

lemma Er_nonneg (x : X.ι → Fin r) : 0 ≤ X.Er x := by
  have := X.τ_pos; unfold Er; split_ifs <;> positivity

lemma range_le {s : ℝ} (hs : |s| ≤ r * X.R) : |s| * (r * X.τ) ≤ 1 / 4 := by
  refine X.ητ_le (hs.trans ?_)
  rw [ηN]; have := X.r3; have := X.R_ge
  have : (r : ℝ) * X.R ≤ r ^ 2 * X.R := by gcongr; nlinarith
  have : 0 ≤ (r : ℝ) ^ 2 * X.R := by positivity
  linarith

/-- **Comparison of the densities** -/
theorem AB {s : ℝ} (hs : |s| ≤ r * X.R) (x : X.ι → Fin r) (hV : -|s| ≤ s * X.V x) :
    |X.A s x - Bd s (X.V x)| ≤ cG * w s ^ 2 * X.Er x := by
  have h1 := X.range_le hs
  have hG := cG_ge; have hw := w_pos s
  rcases le_or_gt (1 / 2) (X.Qs x) with hQ | hQ
  · refine (X.AB_main h1 x hV hQ).trans ?_
    unfold Er; rw [ite_eq_right (not_lt.2 hQ), add_zero]
  · have a1 : X.A s x ≤ Real.exp (r * X.R) := (X.A_le h1 x hV).trans (Real.exp_le_exp.2 (by
      have := X.Qs_nonneg x; have : 0 ≤ s ^ 2 / 6 * X.Qs x := by positivity
      linarith))
    have a2 : Bd s (X.V x) ≤ Real.exp (r * X.R) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
    have a3 := X.A_pos h1 x
    have a4 : 0 < Bd s (X.V x) := Real.exp_pos _
    have a5 : |X.A s x - Bd s (X.V x)| ≤ Real.exp (r * X.R) := by rw [abs_le]; constructor <;> linarith
    have a6 : 1 ≤ w s * (1 + (r * X.R) ^ 2) := by
      unfold w; rw [inv_mul_eq_div, one_le_div (by positivity)]
      have : s ^ 2 ≤ (r * X.R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      linarith
    refine a5.trans ?_
    have hτ := X.τ_pos
    calc Real.exp (r * X.R) ≤ 1 * (Real.exp (r * X.R) * (w s * (1 + (r * X.R) ^ 2)) ^ 2) := by
          rw [one_mul]; exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ a6)
      _ ≤ cG * (Real.exp (r * X.R) * (w s * (1 + (r * X.R) ^ 2)) ^ 2) := by gcongr
      _ = cG * w s ^ 2 * (Real.exp (r * X.R) * (1 + (r * X.R) ^ 2) ^ 2) := by ring
      _ ≤ _ := by
          unfold Er; rw [ite_eq_left hQ]
          gcongr; have : 0 ≤ |X.Qs x - 1| + r * X.τ := by positivity
          linarith

/-! ### the error function is small -/

lemma var_u (p : X.ι) : (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => X.v p j ^ 2) = (∑ j, X.v p j ^ 2) / r := by
  unfold cmean; rw [← mul_sum]; ring

lemma four_u (p : X.ι) : (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (X.v p j ^ 2) ^ 2) ≤ (r * X.τ) ^ 2 * ((∑ j, X.v p j ^ 2) / r) := by
  rw [← X.var_u]; unfold cmean; rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (X.v_le' p j) 2
  rw [sq_abs] at h
  have : (X.v p j ^ 2) ^ 2 ≤ (r * X.τ) ^ 2 * X.v p j ^ 2 := by rw [sq (X.v p j ^ 2)]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  calc _ ≤ 1 / (r : ℝ) * ((r * X.τ) ^ 2 * X.v p j ^ 2) := by gcongr
    _ = _ := by ring

lemma Qs_var : um (fun x => (X.Qs x - 1) ^ 2) ≤ (r * X.τ) ^ 2 := by
  have h1 := imean_sq_sum X.U_isProb (fun p j => X.v p j ^ 2 - (∑ j, X.v p j ^ 2) / r) fun p => by
    have := X.var_u p
    unfold cmean at this ⊢
    simp only [mul_sub, sum_sub_distrib]; rw [this, ← sum_mul, X.U_isProb.sum_one p, one_mul, sub_self]
  have e : ∀ x : X.ι → Fin r, X.Qs x - 1 = ∑ p, (X.v p (x p) ^ 2 - (∑ j, X.v p j ^ 2) / r) := fun x => by
    rw [sum_sub_distrib, X.sum_var]; rfl
  simp only [e]
  refine (show um _ = _ from h1).trans_le ?_
  have h2 : ∀ p, (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (X.v p j ^ 2 - (∑ j, X.v p j ^ 2) / r) ^ 2) ≤
      (r * X.τ) ^ 2 * ((∑ j, X.v p j ^ 2) / r) := fun p => by
    refine le_trans ?_ (X.four_u p)
    have h3 := X.var_u p; have h4 := X.U_isProb.sum_one p
    set m := (∑ j, X.v p j ^ 2) / r
    have : (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (X.v p j ^ 2 - m) ^ 2) =
        (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (X.v p j ^ 2) ^ 2) - m ^ 2 := by
      have e2 : ∀ j, 1 / (r : ℝ) * (X.v p j ^ 2 - m) ^ 2 = 1 / (r : ℝ) * (X.v p j ^ 2) ^ 2 - 2 * m * (1 / (r : ℝ) * X.v p j ^ 2) + 1 / (r : ℝ) * m ^ 2 :=
        fun j => by ring
      have h3' : ∑ j, 1 / (r : ℝ) * X.v p j ^ 2 = m := h3
      have h4' : ∑ _j : Fin r, 1 / (r : ℝ) = 1 := h4
      unfold cmean
      rw [sum_congr rfl fun j _ => e2 j, sum_add_distrib, sum_sub_distrib, ← mul_sum univ _ (2 * m), h3', ← sum_mul, h4']; ring
    rw [this]; linarith [sq_nonneg m]
  refine (sum_le_sum fun p _ => h2 p).trans ?_
  rw [← mul_sum, X.sum_var, mul_one]

/-- the sum of squares is rarely small -/
lemma Qs_small : um (fun x => if X.Qs x < 1 / 2 then 1 else 0) ≤ Real.exp (1 - 1 / (2 * r ^ 2 * X.τ)) := by
  have hr := X.r3; have hτ := X.τ_pos
  set l : ℝ := 1 / (r ^ 2 * X.τ) with hl
  have l0 : 0 < l := by positivity
  have hτ1 : X.τ ≤ 1 := by
    have := X.ητ_le (s := 1) (by rw [abs_one, X.ηN]; have := X.R_ge; nlinarith)
    rw [abs_one] at this; nlinarith
  have hl2 : l * (r * X.τ) ^ 2 = X.τ := by rw [hl]; field_simp
  have h1 := imean_exp X.U_isProb (g := fun p j => -l * X.v p j ^ 2) fun p j => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (X.v_le' p j) 2
    rw [sq_abs] at h
    rw [abs_mul, abs_neg, abs_of_pos l0, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h l0.le).trans (by rw [hl2]; exact hτ1)
  have h2 : ∑ p, ((cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => -l * X.v p j ^ 2) +
      cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (-l * X.v p j ^ 2) ^ 2) ≤ -l + 1 := by
    have e1 : ∀ p, (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => -l * X.v p j ^ 2) = -l * ((∑ j, X.v p j ^ 2) / r) := fun p => by
      rw [← X.var_u]; unfold cmean; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e2 : ∀ p, (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun j => (-l * X.v p j ^ 2) ^ 2) ≤ l ^ 2 * (r * X.τ) ^ 2 * ((∑ j, X.v p j ^ 2) / r) := fun p => by
      have := mul_le_mul_of_nonneg_left (X.four_u p) (sq_nonneg l)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      unfold cmean; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [sum_add_distrib]
    refine (add_le_add (sum_le_sum fun p _ => (e1 p).le) (sum_le_sum fun p _ => e2 p)).trans ?_
    rw [← mul_sum, ← mul_sum, X.sum_var, mul_one, mul_one]
    have : l ^ 2 * (r * X.τ) ^ 2 = 1 / r ^ 2 := by rw [hl]; field_simp
    rw [this]
    have : 1 / (r : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have h3 : ∀ x : X.ι → Fin r, (if X.Qs x < 1 / 2 then (1 : ℝ) else 0) ≤ Real.exp (l / 2) * Real.exp (∑ p, -l * X.v p (x p) ^ 2) := by
    intro x
    split_ifs with h
    · rw [← Real.exp_add, ← mul_sum]
      refine Real.one_le_exp ?_
      change 0 ≤ l / 2 + -l * X.Qs x
      nlinarith
    · positivity
  have h4 : um (fun x => if X.Qs x < 1 / 2 then (1 : ℝ) else 0) ≤ um fun x : X.ι → Fin r => Real.exp (l / 2) * Real.exp (∑ p, -l * X.v p (x p) ^ 2) := by
    rw [← sub_nonneg, ← um_sub]; exact um_nonneg fun x => sub_nonneg.2 (h3 x)
  refine h4.trans ?_
  rw [um_mul]
  refine (mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.2 h2)) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; rw [hl]; field_simp; ring

/-- constant of the error function -/
noncomputable def cE (r : ℕ) : ℝ := 3 * (2 * r ^ 2 + 24 * Real.exp 1 * (Real.exp 1 * (32 * r ^ 4)))

theorem Er_sq : um (fun x => X.Er x ^ 2) ≤ cE r * X.τ ^ 2 := by
  have hr := X.r3; have hτ := X.τ_pos; have hR := X.R_ge
  set I : (X.ι → Fin r) → ℝ := fun x => if X.Qs x < 1 / 2 then 1 else 0 with hI
  set G : ℝ := (Real.exp (r * X.R) * (1 + (r * X.R) ^ 2) ^ 2) ^ 2 with hG
  have h1 : ∀ x, X.Er x ^ 2 ≤ 3 * (X.Qs x - 1) ^ 2 + (3 * (r * X.τ) ^ 2 + 3 * G * I x) := by
    intro x
    unfold Er
    set g := (if X.Qs x < 1 / 2 then Real.exp (r * X.R) * (1 + (r * X.R) ^ 2) ^ 2 else 0) with hg
    have : g ^ 2 = G * I x := by simp only [hg, hI, hG]; split_ifs <;> simp
    rw [mul_assoc, ← this, ← sq_abs (X.Qs x - 1)]
    nlinarith [sq_nonneg (|X.Qs x - 1| - r * X.τ), sq_nonneg (|X.Qs x - 1| - g), sq_nonneg (r * X.τ - g)]
  have h2 : um (fun x => X.Er x ^ 2) ≤ um fun x => 3 * (X.Qs x - 1) ^ 2 + (3 * (r * X.τ) ^ 2 + 3 * G * I x) := by
    rw [← sub_nonneg, ← um_sub]; exact um_nonneg fun x => sub_nonneg.2 (h1 x)
  refine h2.trans ?_
  rw [um_add, um_add, um_mul, um_one, um_mul]
  have h3 := X.Qs_var; have h4 := X.Qs_small
  -- the exponent
  set Λ : ℝ := 1 / (2 * r ^ 2 * X.τ) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have big : 50000 * r ^ 4 * X.R ^ 4 ≤ Λ := by
    rw [hΛ, le_div_iff₀ (by positivity)]
    calc 50000 * r ^ 4 * X.R ^ 4 * (2 * r ^ 2 * X.τ) = 100000 * r ^ 6 * 1 * (X.τ * X.R ^ 4) := by ring
      _ ≤ 100000 * r ^ 6 * r.factorial * (X.τ * X.R ^ 4) := by gcongr
      _ ≤ 1 := X.small'
  set y : ℝ := r * X.R with hy
  have y1 : 1 ≤ y := by rw [hy]; nlinarith
  have big' : 50000 * y ^ 4 ≤ Λ := by rw [hy, mul_pow, ← mul_assoc]; exact big
  have y2 : y ≤ y ^ 4 := le_self_pow₀ y1 (by norm_num)
  have y3 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ y1 (by norm_num)
  have g1 : (1 + y ^ 2) ^ 4 ≤ 24 * Real.exp (1 + Λ / 4) := by
    have := Real.pow_div_factorial_le_exp (1 + y ^ 2) (by positivity) 4
    rw [div_le_iff₀ (by positivity), show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at this
    refine this.trans ?_
    rw [mul_comm]; gcongr; linarith
  have g2 : G ≤ Real.exp (Λ / 4) * (24 * Real.exp (1 + Λ / 4)) := by
    have : G = Real.exp (y + y) * (1 + y ^ 2) ^ 4 := by rw [hG, Real.exp_add]; ring
    rw [this]; gcongr; linarith
  have g3 : Real.exp (-(Λ / 2)) ≤ 32 * r ^ 4 * X.τ ^ 2 := by
    have := Real.pow_div_factorial_le_exp (Λ / 2) (by positivity) 2
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at this
    have h5 : (0 : ℝ) < (Λ / 2) ^ 2 / 2 := by positivity
    rw [Real.exp_neg]
    refine (inv_anti₀ h5 this).trans (le_of_eq ?_)
    rw [hΛ]; field_simp; ring
  have g4 : G * um I ≤ 24 * Real.exp 1 * (Real.exp 1 * (32 * r ^ 4)) * X.τ ^ 2 := by
    have u0 : 0 ≤ um I := um_nonneg fun x => by simp only [hI]; split_ifs <;> norm_num
    calc _ ≤ (Real.exp (Λ / 4) * (24 * Real.exp (1 + Λ / 4))) * Real.exp (1 - Λ) := by
          exact mul_le_mul g2 h4 u0 (by positivity)
      _ = 24 * Real.exp 1 * (Real.exp 1 * Real.exp (-(Λ / 2))) := by
          have : Real.exp (Λ / 4) * Real.exp (1 + Λ / 4) * Real.exp (1 - Λ) = Real.exp 1 * (Real.exp 1 * Real.exp (-(Λ / 2))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination 24 * this
      _ ≤ 24 * Real.exp 1 * (Real.exp 1 * (32 * r ^ 4 * X.τ ^ 2)) := by gcongr
      _ = _ := by ring
  unfold cE
  have : 3 * G * um I = 3 * (G * um I) := by ring
  rw [this]
  have e : (r * X.τ) ^ 2 = r ^ 2 * X.τ ^ 2 := by ring
  rw [e] at h3 ⊢
  linarith

end World
end Packets
