module
public import OneSixteenth.SmallGap.Mono

@[expose] public section


/-! The random projection: the averaged
parity inequality (3) and the test against `sgn D` (4). The random set `J` contains each coordinate
independently with probability `p = 3/25`; `𝔼_J` is the sum against `wtJ (3/25)`. -/
namespace FangHuang
namespace SG
open Finset LC
variable {n : ℕ}

/-! ### Double averages -/

/-- `𝔼_{x,x'} G(x,x')` over independent uniform points. -/
noncomputable def ex2 (G : Vertex n → Vertex n → ℝ) : ℝ := ex (fun x => ex (fun x' => G x x'))

theorem ex_lin (a b : ℝ) (g h : Vertex n → ℝ) :
    ex (fun x => a * g x + b * h x) = a * ex g + b * ex h := by
  rw [ex_add, ex_mul, ex_mul]

theorem ex2_lin (a b : ℝ) (G H : Vertex n → Vertex n → ℝ) :
    ex2 (fun x x' => a * G x x' + b * H x x') = a * ex2 G + b * ex2 H := by
  unfold ex2
  rw [← ex_lin]
  exact ex_congr fun x => ex_lin a b _ _

theorem ex2_congr {G H : Vertex n → Vertex n → ℝ} (h : ∀ x x', G x x' = H x x') : ex2 G = ex2 H := by
  unfold ex2; exact ex_congr fun x => ex_congr fun x' => h x x'

theorem ex2_mono {G H : Vertex n → Vertex n → ℝ} (h : ∀ x x', G x x' ≤ H x x') : ex2 G ≤ ex2 H := by
  unfold ex2; exact ex_mono fun x => ex_mono fun x' => h x x'

theorem ex2_prod (g h : Vertex n → ℝ) : ex2 (fun x x' => g x * h x') = ex g * ex h := by
  unfold ex2
  rw [show (fun x => ex (fun x' => g x * h x')) = fun x => ex h * g x from
    funext fun x => by rw [ex_mul]; ring, ex_mul, mul_comm]

theorem ex2_left (g : Vertex n → ℝ) : ex2 (fun x _ => g x) = ex g := by
  unfold ex2; simp only [ex_const]

theorem ex2_right (g : Vertex n → ℝ) : ex2 (fun _ x' => g x') = ex g := by
  unfold ex2; simp only [ex_const]

theorem ex2_const (c : ℝ) : ex2 (fun _ _ : Vertex n => c) = c := by
  unfold ex2; simp only [ex_const]

theorem ex2_anti (G : Vertex n → Vertex n → ℝ) : ex2 (fun x x' => G (anti x) (anti x')) = ex2 G := by
  unfold ex2
  rw [← ex_anti (fun x => ex (fun x' => G x x'))]
  exact ex_congr fun x => ex_anti (fun x' => G (anti x) x')

theorem ex2_cross (g h : Vertex n → ℝ) :
    ex2 (fun x x' => (g x - g x') * (h x - h x')) = 2 * ex (fun x => g x * h x) - 2 * (ex g * ex h) := by
  have e1 := ex2_lin 1 (-1) (fun x _ => g x * h x) (fun x x' => g x * h x')
  have e2 := ex2_lin 1 (-1) (fun _ x' => g x' * h x') (fun x x' => h x * g x')
  have e3 := ex2_lin 1 1 (fun x x' => 1 * (g x * h x) + -1 * (g x * h x'))
    (fun x x' => 1 * (g x' * h x') + -1 * (h x * g x'))
  rw [e1, e2, ex2_left (fun x => g x * h x), ex2_right (fun x => g x * h x), ex2_prod, ex2_prod] at e3
  rw [ex2_congr (fun x x' => (show (g x - g x') * (h x - h x') = 1 * (1 * (g x * h x) + -1 * (g x * h x')) +
    1 * (1 * (g x' * h x') + -1 * (h x * g x')) by ring)), e3]
  ring

/-- `ex_z ex2_{x,x'} = ex2_{x,x'} ex_z`. -/
theorem ex_ex2_comm (G : Vertex n → Vertex n → Vertex n → ℝ) :
    ex (fun z => ex2 (fun x x' => G x x' z)) = ex2 (fun x x' => ex (fun z => G x x' z)) := by
  unfold ex2
  rw [ex_comm (fun x z => ex (fun x' => G x x' z))]
  exact ex_congr fun x => ex_comm (fun x' z => G x x' z)

/-! ### Averages over `J` -/

/-- `𝔼_J 𝔼_{x,x'} G_J(x,x')`, `J` including each coordinate with probability `3/25`. -/
noncomputable def EE (G : Finset (Fin n) → Vertex n → Vertex n → ℝ) : ℝ :=
  ∑ J, wtJ (3/25) J * ex2 (G J)

theorem wt0 (J : Finset (Fin n)) : 0 ≤ wtJ (3/25) J := wtJ_nonneg (by norm_num) (by norm_num) J

theorem EE_lin (a b : ℝ) (G H : Finset (Fin n) → Vertex n → Vertex n → ℝ) :
    EE (fun J x x' => a * G J x x' + b * H J x x') = a * EE G + b * EE H := by
  unfold EE
  simp_rw [ex2_lin, mul_sum]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun J _ => by ring

theorem EE_congr {G H : Finset (Fin n) → Vertex n → Vertex n → ℝ} (h : ∀ J x x', G J x x' = H J x x') :
    EE G = EE H := by
  unfold EE; exact sum_congr rfl fun J _ => by rw [ex2_congr (h J)]

theorem EE_mono {G H : Finset (Fin n) → Vertex n → Vertex n → ℝ} (h : ∀ J x x', G J x x' ≤ H J x x') :
    EE G ≤ EE H := by
  unfold EE
  exact sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (ex2_mono (h J)) (wt0 J)

theorem EE_const (c : ℝ) : EE (fun (_ : Finset (Fin n)) _ _ => c) = c := by
  unfold EE; simp_rw [ex2_const]; rw [← sum_mul, wt_sum, one_mul]

/-! ### Level-weight bookkeeping -/

theorem neg_third_pow (k : ℕ) : (-(1/3:ℝ))^k ≤ 80/81 * (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0)/3 +
    8/81 * (if k = 2 then 1 else 0) + (1 + (-1)^k)/162 := by
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · simp only [show k + 1 + 1 + 1 ≠ 0 by omega, show k + 1 + 1 + 1 ≠ 1 by omega,
      show k + 1 + 1 + 1 ≠ 2 by omega, if_false]
    rcases Nat.even_or_odd (k+1+1+1) with he | ho
    · rw [he.neg_pow, he.neg_one_pow]
      have h4 : 4 ≤ k + 1 + 1 + 1 := by
        obtain ⟨r, hr⟩ := he; omega
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) h4
      norm_num at this ⊢; linarith
    · rw [ho.neg_pow, ho.neg_one_pow]
      have : (0:ℝ) ≤ (1/3)^(k+1+1+1) := by positivity
      linarith

theorem even_weight (k : ℕ) : 2 * (if k = 0 then (1:ℝ) else 0) + 2 * (if k = 2 then 1 else 0) ≤ 1 + (-1)^k := by
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · simp only [show k + 1 + 1 + 1 ≠ 0 by omega, show k + 1 + 1 + 1 ≠ 2 by omega, if_false]
    rcases neg_one_pow_eq_or ℝ (k+1+1+1) with h | h <;> rw [h] <;> norm_num

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
include hF

theorem lev_ft (j : ℕ) : lev F j = ∑ S : Finset (Fin n), (if S.card = j then 1 else 0) * ft (ind 16 F) S ^ 2 := by
  rw [lev_eq_levF F hF, levF_eq]

theorem sum_ft (b : ℕ → ℝ) : ∑ S : Finset (Fin n), b S.card * ft (ind 16 F) S ^ 2 =
    ∑ j ∈ range (n+1), b j * lev F j := by
  simp_rw [ft_eq_coe F hF]; exact sum_levels F b

theorem total_ft : ∑ S : Finset (Fin n), ft (ind 16 F) S ^ 2 = 16 := by
  have := sum_ft F hF (fun _ => 1); simp only [one_mul] at this; rw [this, levels_total16 F hF]

theorem tau_ft : tau F = ∑ S : Finset (Fin n), (-1)^S.card * ft (ind 16 F) S ^ 2 := by
  rw [sum_ft F hF (fun j => (-1)^j)]; rfl

theorem ft_empty16 : ft (ind 16 F) ∅ = 1 := by rw [ft_empty, ex_ind16 F hF]

theorem zero_ft : ∑ S : Finset (Fin n), (if S.card = 0 then (1:ℝ) else 0) * ft (ind 16 F) S ^ 2 = 1 := by
  rw [← lev_ft F hF]; exact lev_zero F (by exact_mod_cast card_pos16 F hF)

include hd in
/-- `W₂ ≤ 7 + τ/2`. -/
theorem W2_le : lev F 2 ≤ 7 + tau F / 2 := by
  have h := sum_le_sum fun (S : Finset (Fin n)) (_ : S ∈ univ) =>
    mul_le_mul_of_nonneg_right (even_weight S.card) (sq_nonneg (ft (ind 16 F) S))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at h
  rw [← lev_ft F hF, ← lev_ft F hF, one_mul, total_ft F hF, ← tau_ft F hF] at h
  have h0 := lev_zero F (by exact_mod_cast card_pos16 F hF)
  linarith

include hd in
/-- `F(p-1) ≤ F(-1/3) ≤ 1 - w/3 + W₂/9 + (7.5 - W₂)/81`. -/
theorem F_bound : ∑ S : Finset (Fin n), (3/25 - 1 : ℝ)^S.card * ft (ind 16 F) S ^ 2 ≤
    1 - lev F 1 / 3 + lev F 2 / 9 + (15/2 - lev F 2) / 81 := by
  have m := Fz_mono F hd (a := 3/25 - 1) (b := -(1/3)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  simp only at m
  refine m.trans ?_
  have h := sum_le_sum fun (S : Finset (Fin n)) (_ : S ∈ univ) =>
    mul_le_mul_of_nonneg_right (neg_third_pow S.card) (sq_nonneg (ft (ind 16 F) S))
  simp only [add_mul, sub_mul, mul_assoc, div_mul_eq_mul_div, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_div] at h
  rw [← lev_ft F hF, ← lev_ft F hF, one_mul, total_ft F hF, ← tau_ft F hF] at h
  have h0 := lev_zero F (by exact_mod_cast card_pos16 F hF)
  have ht := tau_le_one16 F hF hd
  have e2 := lev_ft F hF 2
  linarith

end

end SG
end FangHuang
