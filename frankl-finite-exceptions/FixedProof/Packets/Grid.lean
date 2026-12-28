module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Packets.Dens
public import FixedProof.Packets.Means
public import Joined.LastTools.Moments

@[expose] public section

/-!
# Sums of the limit density over the window
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- `η Σ exp (-s V - s² / 2)` over the window, `s = η u` -/
noncomputable def h0 (V : ℝ) : ℝ := X.η * ∑ u ∈ X.win, Bd (X.η * u) V
/-- the same with a factor `s` -/
noncomputable def h1 (V : ℝ) : ℝ := X.η * ∑ u ∈ X.win, (X.η * u) * Bd (X.η * u) V

/-- constant of the grid sums -/
noncomputable def cK : ℝ := 1300 * cG ^ 2

lemma cK_ge : 1300 ≤ cK := by have := cG_ge; unfold cK; nlinarith

lemma half_gauss (s : ℝ) : Real.exp (-(s ^ 2 / 2)) ≤ cG ^ 2 * w s ^ 8 := by
  have h1 := gauss s
  have h2 : Real.exp (-(s ^ 2 / 2)) ≤ Real.exp (|s| - s ^ 2 / 12) ^ 2 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith [sq_nonneg s, abs_nonneg s]
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have hw := w_pos s; have := cG_ge
  calc _ ≤ (cG / 2 * w s ^ 4) ^ 2 := h2.trans h3
    _ = cG ^ 2 * w s ^ 8 / 4 := by ring
    _ ≤ _ := by have : 0 ≤ cG ^ 2 * w s ^ 8 := by positivity
                linarith

lemma w_far {s : ℝ} (h : X.R ≤ |s|) : w s ^ 4 ≤ 256 * X.τ := by
  have hR := X.R_ge; have h2 := X.R2; have hτ := X.τ_pos
  change 1 ≤ 256 * (X.τ * X.R ^ 8) at h2
  have h3 : X.R ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (by linarith) h 2
  have h4 : w s ≤ 1 / X.R ^ 2 := by
    unfold w; rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc w s ^ 4 ≤ (1 / X.R ^ 2) ^ 4 := pow_le_pow_left₀ (w_pos s).le h4 4
    _ = 1 / X.R ^ 8 := by rw [div_pow, ← pow_mul]; norm_num
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

lemma win_s {u : ℤ} (hu : u ∈ X.win) : |X.η * u| ≤ r * X.R := by
  have h1 := abs_win hu
  have h2 : |(u : ℝ)| ≤ X.B := by exact_mod_cast h1
  have h3 := X.η_pos; have h4 := X.R_ge
  rw [abs_mul, abs_of_pos h3]
  calc X.η * |(u : ℝ)| ≤ X.η * X.B := by gcongr
    _ = ((r - 1 : ℕ) : ℝ) * X.R := by rw [← X.ηL]; unfold B; push_cast; ring
    _ ≤ _ := by gcongr; omega

/-- splitting the window into a symmetric part and a far part -/
lemma win_split (f : ℤ → ℝ) : ∑ u ∈ X.win, f u = ∑ u ∈ Icc (-(X.L : ℤ)) X.L, f u + ∑ u ∈ Ioo (-(X.B : ℤ)) (-X.L), f u := by
  have hB : 2 * X.L ≤ X.B := Nat.mul_le_mul_right _ (by have := X.hr; omega)
  have hL := X.L_pos
  rw [← sum_union (by rw [disjoint_left]; intro u; simp only [mem_Icc, mem_Ioo]; omega)]
  congr 1; ext u; simp only [mem_Ioc, mem_union, mem_Icc, mem_Ioo]; omega

lemma far_mem {u : ℤ} (hu : u ∈ Ioo (-(X.B : ℤ)) (-X.L)) : X.R ≤ |X.η * u| := by
  rw [mem_Ioo] at hu
  have h3 := X.η_pos
  rw [abs_mul, abs_of_pos h3, ← X.ηL]
  have : (X.L : ℤ) ≤ |u| := by rw [abs_of_neg (by omega)]; omega
  have : (X.L : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast this
  gcongr

lemma sum_odd {f : ℤ → ℝ} (h : ∀ u, f (-u) = -f u) (n : ℤ) : ∑ u ∈ Icc (-n) n, f u = 0 := by
  have : ∑ u ∈ Icc (-n) n, f u = ∑ u ∈ Icc (-n) n, f (-u) :=
    sum_nbij' (fun u => -u) (fun u => -u) (fun u hu => by rw [mem_Icc] at hu ⊢; omega) (fun u hu => by rw [mem_Icc] at hu ⊢; omega)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun u _ => by rw [neg_neg])
  simp only [h, sum_neg_distrib] at this; linarith

/-- the first moment almost cancels -/
lemma first : |X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2))| ≤ 1280 * cG ^ 2 * X.τ := by
  have hη := X.η_pos; have hG := cG_ge; have hτ := X.τ_pos
  rw [X.win_split, sum_odd (fun u => by push_cast; ring_nf), zero_add, mul_sum]
  have b : ∀ u ∈ Ioo (-(X.B : ℤ)) (-X.L), |X.η * ((X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2)))| ≤ cG ^ 2 * (256 * X.τ) * (X.η * w (X.η * u)) := by
    intro u hu
    set s := X.η * (u : ℝ) with hs
    have h1 := X.w_far (X.far_mem hu)
    have hw := w_pos s; have h2 := abs_mul_w s; have h3 := w_le_one s
    rw [abs_mul, abs_of_pos hη, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc X.η * (|s| * Real.exp (-(s ^ 2 / 2))) ≤ X.η * (|s| * (cG ^ 2 * w s ^ 8)) := by gcongr; exact half_gauss s
      _ = X.η * cG ^ 2 * (|s| * w s) * (w s ^ 4) * w s * w s ^ 2 := by ring
      _ ≤ X.η * cG ^ 2 * 1 * (256 * X.τ) * w s * 1 := by gcongr; exact pow_le_one₀ hw.le h3
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
  rw [← mul_sum]
  calc _ ≤ cG ^ 2 * (256 * X.τ) * 5 := by have := sum_w hη X.η_le_one (Ioo (-(X.B : ℤ)) (-X.L)); gcongr
    _ = _ := by ring

lemma Bd_split (s V : ℝ) : Bd s V = Real.exp (-(s ^ 2 / 2)) * Real.exp (-(s * V)) := by
  unfold Bd; rw [← Real.exp_add]; congr 1; ring

lemma second_le (s : ℝ) : s ^ 2 * (Real.exp (-(s ^ 2 / 2)) * Real.exp |s|) ≤ cG * w s := by
  have h1 := gauss s; have hw := w_pos s; have hG := cG_ge
  have h2 : Real.exp (-(s ^ 2 / 2)) * Real.exp |s| ≤ cG / 2 * w s ^ 4 := by
    rw [← Real.exp_add]; refine le_trans (Real.exp_le_exp.2 ?_) h1; nlinarith [sq_nonneg s]
  calc _ ≤ s ^ 2 * (cG / 2 * w s ^ 4) := by gcongr
    _ = cG / 2 * w s * (s ^ 2 * w s) * w s ^ 2 := by ring
    _ ≤ cG / 2 * w s * 1 * 1 := by
        gcongr
        · exact sq_mul_w s
        · exact pow_le_one₀ hw.le (w_le_one s)
    _ ≤ _ := by nlinarith

lemma exp_two {x V s : ℝ} (hx : x = -(s * V)) (hV : |V| ≤ 1) : |Real.exp x - 1 - x| ≤ s ^ 2 * V ^ 2 * Real.exp |s| ∧
    |Real.exp x - 1| ≤ |s| * |V| * Real.exp |s| := by
  have a : |x| ≤ |s| := by rw [hx, abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hV
  have h1 := exp_le_quad x; have h2 := Real.add_one_le_exp x
  have h3 := Real.exp_le_exp.2 a
  have h4 : x ^ 2 = s ^ 2 * V ^ 2 := by rw [hx]; ring
  constructor
  · rw [abs_of_nonneg (by linarith), ← h4]
    have : x ^ 2 * Real.exp |x| ≤ x ^ 2 * Real.exp |s| := by gcongr
    linarith
  · have h5 := abs_exp_sub_le x 0 |s| (le_trans (le_abs_self _) a) (abs_nonneg _)
    rw [Real.exp_zero, sub_zero] at h5
    refine h5.trans (le_of_eq ?_)
    rw [hx, abs_neg, abs_mul]; ring

lemma sum_second : X.η * ∑ u ∈ X.win, (X.η * u) ^ 2 * (Real.exp (-((X.η * u) ^ 2 / 2)) * Real.exp |X.η * u|) ≤ 5 * cG := by
  rw [mul_sum]
  refine (sum_le_sum fun (u : ℤ) _ => mul_le_mul_of_nonneg_left (second_le (X.η * (u : ℝ))) X.η_pos.le).trans ?_
  have : ∀ u : ℤ, X.η * (cG * w (X.η * u)) = cG * (X.η * w (X.η * u)) := fun u => by ring
  simp only [this]; rw [← mul_sum]
  have := sum_w X.η_pos X.η_le_one X.win; have := cG_ge
  nlinarith

lemma h0_sub {V : ℝ} (hV : |V| ≤ 1) : |X.h0 V - X.h0 0| ≤ cK * (V ^ 2 + X.τ) := by
  have hη := X.η_pos; have hG := cG_ge; have hτ := X.τ_pos
  have e : X.h0 V - X.h0 0 = -V * (X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2))) +
      X.η * ∑ u ∈ X.win, Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1 - -(X.η * u * V)) := by
    unfold h0
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [Bd_split, Bd_split]; simp only [mul_zero, neg_zero, Real.exp_zero]; ring
  have h2 : |X.η * ∑ u ∈ X.win, Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1 - -(X.η * u * V))| ≤ V ^ 2 * (5 * cG) := by
    rw [abs_mul, abs_of_pos hη]
    have b : ∀ u ∈ X.win, |Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1 - -(X.η * u * V))| ≤
        V ^ 2 * ((X.η * u) ^ 2 * (Real.exp (-((X.η * u) ^ 2 / 2)) * Real.exp |X.η * u|)) := fun u _ => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (exp_two (s := X.η * u) rfl hV).1 (Real.exp_pos _).le).trans (le_of_eq (by ring))
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum b)) hη.le).trans ?_
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left X.sum_second (sq_nonneg V)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg]
  have h3 := X.first
  have h4 : |V| * |X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2))| ≤ 1 * (1280 * cG ^ 2 * X.τ) :=
    mul_le_mul hV h3 (abs_nonneg _) zero_le_one
  have h5 : 5 * cG ≤ cK := by unfold cK; nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg V)
  have h7 : 1280 * cG ^ 2 * X.τ ≤ cK * X.τ := by unfold cK; gcongr; norm_num
  linarith

lemma h1_le {V : ℝ} (hV : |V| ≤ 1) : |X.h1 V| ≤ cK * (|V| + X.τ) := by
  have hη := X.η_pos; have hG := cG_ge; have hτ := X.τ_pos
  have e : X.h1 V = X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2)) +
      X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1) := by
    unfold h1
    rw [← mul_add, ← sum_add_distrib]; congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [Bd_split]; ring
  have h2 : |X.η * ∑ u ∈ X.win, (X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1)| ≤ |V| * (5 * cG) := by
    rw [abs_mul, abs_of_pos hη]
    have b : ∀ u ∈ X.win, |(X.η * u) * Real.exp (-((X.η * u) ^ 2 / 2)) * (Real.exp (-(X.η * u * V)) - 1)| ≤
        |V| * ((X.η * u) ^ 2 * (Real.exp (-((X.η * u) ^ 2 / 2)) * Real.exp |X.η * u|)) := fun u _ => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (exp_two (s := X.η * u) rfl hV).2 (by positivity)).trans (le_of_eq ?_)
      rw [← sq_abs (X.η * u)]; ring
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum b)) hη.le).trans ?_
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left X.sum_second (abs_nonneg V)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 := X.first
  have h5 : 5 * cG ≤ cK := by unfold cK; nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg V)
  have h7 : 1280 * cG ^ 2 * X.τ ≤ cK * X.τ := by unfold cK; gcongr; norm_num
  linarith

lemma h0_ge {V : ℝ} (hV : |V| ≤ 1) : 1 / 5 ≤ X.h0 V := by
  have hη := X.η_pos; have hG := cG_ge
  have h1 : 1 / 5 ≤ Real.exp (-(3 / 2)) := by
    have h2 : Real.exp (3 / 2) ≤ 5 := by
      have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp 1 ^ 3 ≤ 25 := by
        have : Real.exp 1 ≤ 2.72 := by linarith
        calc _ ≤ (2.72 : ℝ) ^ 3 := by gcongr
          _ ≤ 25 := by norm_num
      nlinarith [Real.exp_pos (3 / 2)]
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) h2
  have hsub : Ioc (0 : ℤ) (2 ^ X.e : ℕ) ⊆ X.win := by
    intro u hu; rw [mem_Ioc] at hu ⊢
    have : 2 ^ X.e ≤ X.L := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor
    · omega
    · exact hu.2.trans (by exact_mod_cast this)
  have h2 : ∀ u ∈ Ioc (0 : ℤ) (2 ^ X.e : ℕ), Real.exp (-(3 / 2)) ≤ Bd (X.η * u) V := by
    intro u hu; rw [mem_Ioc] at hu
    have a1 : (0 : ℝ) ≤ X.η * u := mul_nonneg hη.le (by exact_mod_cast hu.1.le)
    have a2 : X.η * (u : ℝ) ≤ 1 := by
      have : (u : ℝ) ≤ 2 ^ X.e := by exact_mod_cast hu.2
      calc _ ≤ X.η * 2 ^ X.e := by gcongr
        _ = 1 := by unfold η; field_simp
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 hV)
    nlinarith
  have h3 : (2 : ℝ) ^ X.e * Real.exp (-(3 / 2)) ≤ ∑ u ∈ X.win, Bd (X.η * u) V := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (Real.exp_pos _).le)
    refine le_trans (le_of_eq ?_) (sum_le_sum h2)
    rw [sum_const, Int.card_Ioc, nsmul_eq_mul, sub_zero, Int.toNat_natCast]; push_cast; rfl
  calc 1 / 5 ≤ Real.exp (-(3 / 2)) := h1
    _ = X.η * (2 ^ X.e * Real.exp (-(3 / 2))) := by unfold η; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hη.le

lemma h0_zero_le : X.h0 0 ≤ cK := by
  have hη := X.η_pos; have hG := cG_ge
  unfold h0; rw [mul_sum]
  have b : ∀ u ∈ X.win, X.η * Bd (X.η * u) 0 ≤ cG ^ 2 * (X.η * w (X.η * u)) := fun u _ => by
    have h1 := half_gauss (X.η * u); have hw := w_pos (X.η * u)
    rw [Bd_split, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc _ ≤ X.η * (cG ^ 2 * w (X.η * u) ^ 8) := by gcongr
      _ ≤ X.η * (cG ^ 2 * w (X.η * u)) := by gcongr; exact pow_le_of_le_one hw.le (w_le_one _) (by norm_num)
      _ = _ := by ring
  refine (sum_le_sum b).trans ?_
  rw [← mul_sum]
  have := sum_w hη X.η_le_one X.win
  calc _ ≤ cG ^ 2 * 5 := by gcongr
    _ ≤ _ := by unfold cK; nlinarith

/-- the sums with the exact densities -/
noncomputable def hA (x : X.ι → Fin r) : ℝ := X.η * ∑ u ∈ X.win, X.A (X.η * u) x
noncomputable def hA1 (x : X.ι → Fin r) : ℝ := X.η * ∑ u ∈ X.win, (X.η * u) * X.A (X.η * u) x

lemma region {s V : ℝ} (hV : |V| ≤ 1) : -|s| ≤ s * V := by
  have := neg_abs_le (s * V); rw [abs_mul] at this
  nlinarith [abs_nonneg s]

lemma hA_sub (x : X.ι → Fin r) (hV : |X.V x| ≤ 1) : |X.hA x - X.h0 (X.V x)| ≤ 5 * cG * X.Er x ∧
    |X.hA1 x - X.h1 (X.V x)| ≤ 5 * cG * X.Er x := by
  have hη := X.η_pos; have hG := cG_ge; have hE := X.Er_nonneg x
  have k : ∀ u ∈ X.win, |X.A (X.η * u) x - Bd (X.η * u) (X.V x)| ≤ cG * w (X.η * u) ^ 2 * X.Er x := fun u hu =>
    X.AB (X.win_s hu) x (region hV)
  have fin : ∑ u ∈ X.win, cG * X.Er x * (X.η * w (X.η * u)) ≤ 5 * cG * X.Er x := by
    rw [← mul_sum]
    have := sum_w hη X.η_le_one X.win
    calc _ ≤ cG * X.Er x * 5 := by gcongr
      _ = _ := by ring
  constructor
  · unfold hA h0
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u hu => ?_).trans fin)
    have hw := w_pos (X.η * u)
    rw [abs_mul, abs_of_pos hη]
    calc _ ≤ X.η * (cG * w (X.η * u) ^ 2 * X.Er x) := by gcongr; exact k u hu
      _ ≤ X.η * (cG * w (X.η * u) * X.Er x) := by gcongr; exact pow_le_of_le_one hw.le (w_le_one _) (by norm_num)
      _ = _ := by ring
  · unfold hA1 h1
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u hu => ?_).trans fin)
    have hw := w_pos (X.η * u); have h2 := abs_mul_w (X.η * u)
    rw [← mul_sub, abs_mul, abs_of_pos hη, abs_mul]
    calc _ ≤ X.η * (|X.η * u| * (cG * w (X.η * u) ^ 2 * X.Er x)) := by gcongr; exact k u hu
      _ = cG * X.Er x * (X.η * w (X.η * u)) * (|X.η * u| * w (X.η * u)) := by ring
      _ ≤ cG * X.Er x * (X.η * w (X.η * u)) * 1 := by gcongr
      _ = _ := by ring

end World
end Packets
