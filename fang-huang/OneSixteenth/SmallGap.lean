module
public import OneSixteenth.SmallGap.Test
public import OneSixteenth.SmallGap.Cert
public import OneSixteenth.Finite
public import OneSixteenth.SplitAlt

@[expose] public section


/-! The small-bias gap `small.h3` at density one sixteenth by random projection: for down-closed `F` with `2^n = 16|F|` and every bias at most `37/100`,
`w + W₂ ≤ 10 - 9/250 + τ/4`, assuming the thinned-sum bound (5) as the hypothesis `hthin`.

* `w < 5/2`: `W₂ ≤ 7 + τ/2` and `τ ≤ 1`.
* `5/2 ≤ w`: `w ≤ 4` by the sign theorem; (3) is `ineq3` (Parity.lean); (4) is `ineq4` below, in
  AM–GM form; the rational certificate (target `9.964`) is
  `cert_real` (Cert.lean), checked by `decide +kernel` on the 1,500 intervals.

Main results: `small_gap_of_thinned`, `farAlt_small`. -/
namespace FangHuang
open Finset LC
variable {n : ℕ}

namespace SG

/-- `L = 𝔼|D|`, `D = Σ_{i ∈ J} a_i (x_i - x_i')` (characters `±1`), with `J` random of density
`p = 3/25` and `x, x'` independent uniform points. -/
noncomputable def thinL (F : Finset (Vertex n)) : ℝ :=
  ∑ J : Finset (Fin n), wtJ (3/25) J *
    ex (fun x => ex (fun x' => |∑ i ∈ J, coe F {i} * (chi {i} x - chi {i} x')|))

theorem alg (Q L X O W A lam u : ℝ) (hA : 0 < A) (hW : 0 < W) (hu : 0 < u) (h0 : 0 ≤ lam)
    (hL : lam ≤ L) (hK : A * (1 - lam^2/W) ≤ u^2) (hO : O ≤ A) (h1 : L + X ≤ Q)
    (h2 : -((u/A)/2) * O - 1/(2*(u/A)) * (1 - 2*(lam/W)*L + (lam/W)^2 * W) ≤ X) : lam - u ≤ Q := by
  have ht : 0 < u/A := div_pos hu hA
  have e1 : (u/A)/2 * A = u/2 := by field_simp
  have e2 : 1/(2*(u/A)) * (1 - 2*(lam/W)*L + (lam/W)^2*W) =
      A*(1 - lam^2/W)/(2*u) - (lam/W)/(u/A)*(L - lam) := by field_simp; ring
  have e3 : A*(1 - lam^2/W)/(2*u) ≤ u/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have e4 : 0 ≤ (lam/W)/(u/A)*(L - lam) :=
    mul_nonneg (div_nonneg (div_nonneg h0 hW.le) ht.le) (by linarith)
  have e5 : -((u/A)/2) * A ≤ -((u/A)/2) * O := by nlinarith
  linarith

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
include hF

theorem EE_abs : EE (fun J x x' => |DD (ind 16 F) J x x'|) = thinL F := by
  unfold EE thinL ex2
  refine sum_congr rfl fun J _ => ?_
  congr 1
  refine ex_congr fun x => ex_congr fun x' => ?_
  show |part c1 (PP (ind 16 F) J) x - part c1 (PP (ind 16 F) J) x'| = _
  rw [lin_part, lin_part, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [ft_eq_coe F hF]; ring

theorem EE_lin2_val : EE (fun J x x' => DD (ind 16 F) J x x' * DD (ind 16 F) J x x') =
    2 * (3/25) * lev F 1 := by
  rw [EE_lin2, lev_ft F hF, mul_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [show c1 S.card * ft (ind 16 F) S ^ 2 * (3/25:ℝ)^S.card =
    (c1 S.card * (3/25:ℝ)^S.card) * ft (ind 16 F) S ^ 2 by ring, c1_pow]
  unfold c1; ring

include hd in
theorem EE_odd_le : EE (fun J x x' => DO (ind 16 F) J x x' * DO (ind 16 F) J x x') ≤
    2 * (3/25)^3 * (8 - lev F 1) := by
  rw [EE_odd]
  have h1 : ∑ S : Finset (Fin n), co S.card * ft (ind 16 F) S ^ 2 * (3/25:ℝ)^S.card ≤
      (3/25)^3 * ∑ S : Finset (Fin n), co S.card * ft (ind 16 F) S ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    have := mul_le_mul_of_nonneg_right (co_pow S.card) (sq_nonneg (ft (ind 16 F) S))
    linarith
  have h2 : ∑ S : Finset (Fin n), co S.card * ft (ind 16 F) S ^ 2 =
      (16 - tau F)/2 - lev F 1 := by
    have t16 := total_ft F hF
    have e : ∑ S : Finset (Fin n), co S.card * ft (ind 16 F) S ^ 2 =
        (∑ S : Finset (Fin n), ft (ind 16 F) S ^ 2)/2 -
          (∑ S : Finset (Fin n), (-1)^S.card * ft (ind 16 F) S ^ 2)/2 -
          ∑ S : Finset (Fin n), (if S.card = 1 then (1:ℝ) else 0) * ft (ind 16 F) S ^ 2 := by
      rw [sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [co_eq]; unfold c1; ring
    rw [e, t16, ← tau_ft F hF, ← lev_ft F hF]; ring
  have := tau_nonneg16 F hF
  rw [h2] at h1
  nlinarith

include hd in
/-- **(4)**, in the form used by the certificate: for `0 ≤ λ ≤ L` and `u > 0` with
`2p³(8-w)(1 - λ²/(2pw)) ≤ u²`, `λ - u ≤ 𝔼|P(x)-P(x')|`. -/
theorem ineq4 (hw0 : 0 < lev F 1) (hw8 : lev F 1 < 8) (lam u : ℝ) (h0 : 0 ≤ lam) (hL : lam ≤ thinL F)
    (hu : 0 < u) (hK : 2 * (3/25)^3 * (8 - lev F 1) * (1 - lam^2 / (2 * (3/25) * lev F 1)) ≤ u^2) :
    lam - u ≤ ∑ J, wtJ (3/25) J * QJ F J := by
  have tl := test_lower (ind 16 F)
  have hA : (0:ℝ) < 2 * (3/25)^3 * (8 - lev F 1) := by nlinarith
  have am := amgm (ind 16 F) (lam / (2 * (3/25) * lev F 1)) (u / (2 * (3/25)^3 * (8 - lev F 1)))
    (div_pos hu hA)
  rw [EE_abs F hF] at tl am
  rw [EE_lin2_val F hF] at am
  exact alg _ (thinL F) _ _ (2 * (3/25) * lev F 1) _ lam u hA (by positivity) hu h0 hL hK
    (EE_odd_le F hF hd) tl am

include hd in
/-- `w ≤ 4`, from `sign_general` via `first_of_exc`, when every bias is at most `37/100` and
`w ≥ 5/2`. -/
theorem w_le_four (hb : ∀ j, coe F {j} ≤ 37/100) (hw : 5/2 ≤ lev F 1) : lev F 1 ≤ 4 := by
  have hw0 : 0 ≤ lev F 1 := by linarith
  set s := Real.sqrt (lev F 1) with hs
  have hss : s^2 = lev F 1 := Real.sq_sqrt hw0
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs74 : 74/100 < s := by nlinarith
  have hsum : ∑ i, ft (ind 16 F) {i} ^ 2 = s^2 := by
    rw [hss, lev_eq_levF F hF, levF_one]
  have ha0 (i : Fin n) : 0 ≤ ft (ind 16 F) {i} := by
    rw [ft_eq_coe F hF, coe]
    have := abs_sum_chi_le F hd {i} i (mem_singleton_self i)
    exact div_nonneg ((abs_nonneg _).trans this) (Nat.cast_nonneg _)
  have hb1 (i : Fin n) : |2 / s * ft (ind 16 F) {i}| ≤ 1 := by
    have h1 := ha0 i
    have h2 : ft (ind 16 F) {i} ≤ 37/100 := by rw [ft_eq_coe F hF]; exact hb i
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hs0]
    linarith
  have hbs : ∑ i, (2 / s * ft (ind 16 F) {i}) ^ 2 = 4 := by
    simp_rw [mul_pow, ← mul_sum, hsum]
    field_simp; ring
  have hB := sign_general (fun i => 2 / s * ft (ind 16 F) {i}) hb1 hbs
  have key := first_of_exc 16 3 2 (1/8) s F (by norm_num) (by norm_num) (by norm_num) hs0 hsum hB
  have hc : (F.card : ℝ) * 16 / 2^n = 1 := by
    have := card_pos16 F hF
    rw [hF]; field_simp
  have hD : (0:ℝ) ≤ (F.filter fun x => anti x ∈ F).card := Nat.cast_nonneg _
  have h2 : 16 * ((F.card : ℝ) - (F.filter fun x => anti x ∈ F).card) / 2^n ≤ 1 := by
    rw [← hc]; apply div_le_div_of_nonneg_right _ two_pow_pos'.le; nlinarith
  have : s ≤ 2 := by nlinarith
  nlinarith

end

end SG

open SG in
/-- **The bound `small.h3`.** For down-closed `F` of density `1/16` with every bias at most
`37/100`, `w + W₂ ≤ 10 - 9/250 + τ/4`, given the thinned-sum bound (5) as `hthin`:
`L ≥ √(w/m) Σ_{k=1}^m (-1)^{k+1} p^k C(m,k) C(2k-2,k-1) 4^{1-k}`, `p = 3/25`,
`m = ⌊w/(37/100)²⌋`, `L = 𝔼|D|` (`thinL`). -/
theorem small_gap_of_thinned (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (hb : ∀ j, coe F {j} ≤ 37/100)
    (hthin : Real.sqrt (lev F 1 / ⌊lev F 1 / (37/100)^2⌋₊) * (ampQ ⌊lev F 1 / (37/100)^2⌋₊ : ℝ) ≤
      thinL F) :
    lev F 1 + lev F 2 ≤ 10 - 9/250 + tau F / 4 := by
  have ht0 := tau_nonneg16 F hF
  have ht1 := tau_le_one16 F hF hd
  by_cases hw : lev F 1 < 5/2
  · have := W2_le F hF hd
    linarith
  · replace hw : 5/2 ≤ lev F 1 := le_of_not_gt hw
    have hw4 := w_le_four F hF hd hb hw
    have := cert_real (lev F 1) (lev F 2) (thinL F) (∑ J, wtJ (3/25) J * QJ F J) hw hw4
      (ineq3 F hF hd)
      (fun lam u h0 hL hu hK => ineq4 F hF hd (by linarith) (by linarith) lam u h0 hL hu hK) hthin
    linarith

open SG in
/-- Off the local region, with every bias at most `37/100`, the `small` alternative
holds, given (5) as `hthin`. -/
theorem farAlt_small (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hoff : OffLocal F) (hb : ∀ j, coe F {j} ≤ 37/100)
    (hthin : Real.sqrt (lev F 1 / ⌊lev F 1 / (37/100)^2⌋₊) * (ampQ ⌊lev F 1 / (37/100)^2⌋₊ : ℝ) ≤
      thinL F) :
    FarAlt n (lev F) := by
  have h4 := CP.four_le F hF
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin n)) (fun j => coe F {j})
    ⟨⟨0, by omega⟩, mem_univ _⟩
  exact alt_small F hF hd (fun j => (hb j).trans (by norm_num))
    (h1_offLocal F hF hd hoff i (fun j => hi j (mem_univ j)))
    (small_gap_of_thinned F hF hd hb hthin)

end FangHuang
