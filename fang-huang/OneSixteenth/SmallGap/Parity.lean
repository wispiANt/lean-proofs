module
public import OneSixteenth.SmallGap.Proj

@[expose] public section


/-! Inequality (3), proved in `ineq3`: the intersection bound between two sections, the parity inequality
for `R_J`, averaged over `J`, and `F(p-1) ≤ F(-1/3)`. -/
namespace FangHuang
namespace SG
open Finset LC
variable {n : ℕ}

/-- `dj S J = 1_{S ∩ J = ∅}`. -/
noncomputable def dj (S J : Finset (Fin n)) : ℝ := if Disjoint S J then 1 else 0

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
include hF

theorem ind16_bd (y : Vertex n) : 0 ≤ ind 16 F y ∧ ind 16 F y ≤ 16 := by
  unfold ind; split_ifs <;> norm_num

/-- `Q_J = 𝔼_{x,x'} |P(x) - P(x')|`. -/
noncomputable def QJ (J : Finset (Fin n)) : ℝ :=
  ex2 (fun x x' => |PP (ind 16 F) J x - PP (ind 16 F) J x'|)

omit hF in
theorem ex_PP16 (J : Finset (Fin n)) (hF : (2 : ℝ)^n = 16 * F.card) : ex (PP (ind 16 F) J) = 1 := by
  rw [ex_PP, ex_ind16 F hF]

/-- **Intersection bound**: `𝔼 R² ≤ 16 𝔼 min(P(x),P(x')) = 16 - 8 𝔼|P(x)-P(x')|`. -/
theorem inter_J (J : Finset (Fin n)) :
    ex (fun z => RR (ind 16 F) J z * RR (ind 16 F) J z) ≤ 16 - 8 * QJ F J := by
  have e1 (z : Vertex n) : RR (ind 16 F) J z * RR (ind 16 F) J z =
      ex2 (fun x x' => ind 16 F (mrg J x z) * ind 16 F (mrg J x' z)) := by
    unfold RR; rw [ex2_prod]
  rw [ex_congr e1, ex_ex2_comm]
  have hb (x x' : Vertex n) : ex (fun z => ind 16 F (mrg J x z) * ind 16 F (mrg J x' z)) ≤
      1 * (8 * PP (ind 16 F) J x + 8 * PP (ind 16 F) J x') +
        (-8) * |PP (ind 16 F) J x - PP (ind 16 F) J x'| := by
    have A1 : ex (fun z => ind 16 F (mrg J x z) * ind 16 F (mrg J x' z)) ≤ 16 * PP (ind 16 F) J x' := by
      unfold PP; rw [← ex_mul]
      refine ex_mono fun z => ?_
      have := ind16_bd F hF (mrg J x z); have := ind16_bd F hF (mrg J x' z); nlinarith
    have A2 : ex (fun z => ind 16 F (mrg J x z) * ind 16 F (mrg J x' z)) ≤ 16 * PP (ind 16 F) J x := by
      unfold PP; rw [← ex_mul]
      refine ex_mono fun z => ?_
      have := ind16_bd F hF (mrg J x z); have := ind16_bd F hF (mrg J x' z); nlinarith
    rcases le_total (PP (ind 16 F) J x) (PP (ind 16 F) J x') with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  refine (ex2_mono hb).trans ?_
  rw [ex2_lin, ex2_lin 8 8 (fun x _ => PP (ind 16 F) J x) (fun _ x' => PP (ind 16 F) J x'),
    ex2_left, ex2_right, ex_PP16 F J hF, QJ]
  ring_nf; rfl

theorem ftRR_sq (J S : Finset (Fin n)) :
    ft (RR (ind 16 F) J) S ^ 2 = ft (ind 16 F) S ^ 2 * dj S J := by
  rw [ft_RR, dj]; split_ifs <;> ring

/-- The parity inequality for `R_J`. -/
theorem parity_J (J : Finset (Fin n)) :
    ∑ S : Finset (Fin n), ((if S.card = 2 then 1 else 0) * ft (ind 16 F) S ^ 2) * dj S J ≤
      (16 - 8 * QJ F J + ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J) / 2 - 1 := by
  have h := levF_two_le (RR (ind 16 F) J)
  rw [levF_eq, ← parseval_anti] at h
  have e0 : ft (RR (ind 16 F) J) ∅ = 1 := by
    rw [ft_RR, if_pos (disjoint_empty_left J), ft_empty16 F hF]
  rw [e0] at h
  have l1 : ∑ S : Finset (Fin n), (if S.card = 2 then (1:ℝ) else 0) * ft (RR (ind 16 F) J) S ^ 2 =
      ∑ S : Finset (Fin n), ((if S.card = 2 then 1 else 0) * ft (ind 16 F) S ^ 2) * dj S J :=
    sum_congr rfl fun S _ => by rw [ftRR_sq F hF]; ring
  have l2 : ∑ S : Finset (Fin n), (-1:ℝ)^S.card * (ft (RR (ind 16 F) J) S * ft (RR (ind 16 F) J) S) =
      ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J :=
    sum_congr rfl fun S _ => by rw [← sq, ftRR_sq F hF]; ring
  rw [l1, l2] at h
  have := inter_J F hF J
  linarith

include hd in
/-- **(3)**: `A* W₂ ≤ 7 - 4 𝔼|P(x)-P(x')| + (1 - w/3 + 7.5/81)/2`, `A* = (1-p)² - 4/81`. -/
theorem ineq3 : ((1 - 3/25)^2 - 4/81) * lev F 2 ≤
    7 - 4 * (∑ J, wtJ (3/25) J * QJ F J) + (1 - lev F 1 / 3 + 15/162) / 2 := by
  have h := sum_le_sum fun (J : Finset (Fin n)) (_ : J ∈ univ) =>
    mul_le_mul_of_nonneg_left (parity_J F hF J) (wt0 J)
  have r : ∑ J : Finset (Fin n), wtJ (3/25) J * ((16 - 8 * QJ F J +
      ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J) / 2 - 1) =
      7 - 4 * (∑ J, wtJ (3/25) J * QJ F J) +
        (∑ J : Finset (Fin n), wtJ (3/25) J * ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J) / 2 := by
    have hw := wt_sum (n := n) (3/25)
    have : ∀ J : Finset (Fin n), wtJ (3/25) J * ((16 - 8 * QJ F J +
        ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J) / 2 - 1) =
        7 * wtJ (3/25) J - 4 * (wtJ (3/25) J * QJ F J) +
          (wtJ (3/25) J * ∑ S : Finset (Fin n), ((-1)^S.card * ft (ind 16 F) S ^ 2) * dj S J) / 2 :=
      fun J => by ring
    rw [sum_congr rfl fun J _ => this J, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← sum_div, hw]
    ring
  rw [r] at h
  unfold dj at h
  rw [avg_disj, avg_disj] at h
  have l2 : ∑ S : Finset (Fin n), (if S.card = 2 then (1:ℝ) else 0) * ft (ind 16 F) S ^ 2 * (1 - 3/25)^S.card =
      (1 - 3/25)^2 * lev F 2 := by
    rw [lev_ft F hF, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h2
    · rw [h2]; ring
    · ring
  have l3 : ∑ S : Finset (Fin n), (-1:ℝ)^S.card * ft (ind 16 F) S ^ 2 * (1 - 3/25)^S.card =
      ∑ S : Finset (Fin n), (3/25 - 1 : ℝ)^S.card * ft (ind 16 F) S ^ 2 :=
    sum_congr rfl fun S _ => by rw [show (3/25 - 1 : ℝ) = (-1) * (1 - 3/25) by ring, mul_pow]; ring
  rw [l2, l3] at h
  have := F_bound F hF hd
  nlinarith

end

end SG
end FangHuang
