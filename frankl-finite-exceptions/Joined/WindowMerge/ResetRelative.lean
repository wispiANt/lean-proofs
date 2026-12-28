module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Joined.WindowMerge.ResetCountTail

@[expose] public section

open Finset
namespace WindowMerge
noncomputable section

theorem reset_relative_average {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (l ε H D C : ℝ) (q : ℕ) (hq : 1 ≤ (q:ℝ))
    (hl : 0 < l) (hε : 0 < ε) (hH : 0 < H) (hC : 2 ≤ C)
    (hscale : 1 ≤ l*ε^2) (hclip : 12*q ≤ l*ε)
    (hD : 2*H*ε*D ≤ 1)
    (R : Fin (⌊l+l⌋₊+1) → Ω → ℝ)
    (hnear : ∀ n : Fin (⌊l+l⌋₊+1),
      let x := ε+|(n.val:ℝ)/l-1|
      q*H*x ≤ 1 → (∑ y, μ y*|R n y-1|^q) ≤ C*(H*x)^q)
    (hfar : ∀ n, 0 < resetCountMass l n →
      (∑ y, μ y*|R n y-1|^q) ≤ Real.exp D+1)
    (hsmall : q*H*ε ≤ 1/2) :
    (∑ y, μ y*|(∑ n, resetCountMass l n*R n y)-1|^q) ≤
      C*(2*q*H*ε)^q*(4*Real.exp (4*(q:ℝ)^2)) := by
  let F := Fin (⌊l+l⌋₊+1)
  let w := resetCountMass l
  let t := 2*(q:ℝ)/(l*ε)
  let K := C*(2*q*H*ε)^q
  have hq₀ : (0:ℝ) < q := by linarith
  have hc : 0 < C := by linarith
  have hw (n : F) : 0 ≤ w n := reset_count_mass_nonneg l hl.le _
  have htot : ∑ n, w n = 1 := reset_count_mass_sum l
  have hK : 0 ≤ K := by unfold K; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/6 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hvar : l*t^2 ≤ 4*(q:ℝ)^2 := by
    unfold t
    rw [show l*(2*(q:ℝ)/(l*ε))^2 = 4*(q:ℝ)^2/(l*ε^2) by field_simp; ring]
    exact div_le_self (by positivity) hscale
  have hmgf : (∑ n : F, w n*Real.exp (t*|(n.val:ℝ)-l|)) ≤ 4*Real.exp (4*(q:ℝ)^2) := by
    have hp := reset_count_centered_exp l t hl.le (by rwa [abs_of_nonneg ht])
    have hn := reset_count_centered_exp l (-t) hl.le (by rwa [abs_neg,abs_of_nonneg ht])
    rw [neg_sq] at hn
    have h (x : ℝ) : Real.exp (t*|x|) ≤ Real.exp (t*x)+Real.exp (-t*x) := by
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos hx,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
    refine (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h _) (hw n)).trans ?_
    simp only [mul_add,sum_add_distrib]
    exact (add_le_add hp hn).trans (by linarith [Real.exp_le_exp.mpr hvar])
  have hpoint (n : F) (hn : 0 < w n) :
      (∑ y, μ y*|R n y-1|^q) ≤ K*Real.exp (t*|(n.val:ℝ)-l|) := by
    let δ := |(n.val:ℝ)/l-1|
    let z := δ/ε
    have hz : 0 ≤ z := by unfold z δ; positivity
    have he : t*|(n.val:ℝ)-l| = q*z+q*z := by
      unfold z δ t
      rw [div_sub_one hl.ne',abs_div,abs_of_pos hl]
      field_simp
      ring
    rw [he,Real.exp_add]
    have hp : (q:ℝ)*H*(ε+δ) ≤ 2*q*H*ε*Real.exp z := by
      have hu : ε+δ ≤ 2*ε*Real.exp z := by
        have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hε.le
        rw [mul_add,show ε*z = δ by unfold z; field_simp] at hx
        nlinarith [Real.exp_pos z]
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (q:ℝ)*H)).trans_eq (by ring)
    have hb := pow_le_pow_left₀ (by unfold δ; positivity) hp q
    rw [mul_pow (2*q*H*ε) (Real.exp z),← Real.exp_nat_mul] at hb
    unfold K
    rw [← mul_assoc, mul_assoc C]
    by_cases hx : (q:ℝ)*H*(ε+δ) ≤ 1
    · refine (hnear n hx).trans ?_
      have hle : H*(ε+δ) ≤ (q:ℝ)*H*(ε+δ) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by unfold δ; positivity) hq
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by unfold δ; positivity) hle q).trans hb)
        hc.le).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
    · have hlarge : 1 ≤ 2*H*ε*((q:ℝ)*z) := by
        rw [show 2*H*ε*((q:ℝ)*z) = 2*(q:ℝ)*H*δ by unfold z; field_simp]
        linarith
      have hd : D ≤ q*z := le_of_mul_le_mul_left (hD.trans hlarge) (by positivity)
      have hb' := (one_le_pow₀ (lt_of_not_ge hx).le (n := q)).trans hb
      have hc' := hC.trans (le_mul_of_one_le_right hc.le hb')
      exact (hfar n hn).trans ((show Real.exp D+1 ≤ 2*Real.exp (q*z) by
        linarith [Real.exp_le_exp.mpr hd,Real.one_le_exp (by positivity : 0 ≤ (q:ℝ)*z)]).trans
          (mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg _)))
  have hj (y : Ω) : |(∑ n, w n*R n y)-1|^q ≤ ∑ n, w n*|R n y-1|^q := by
    have hx : (∑ n, w n*R n y)-1 = ∑ n, w n*(R n y-1) := by
      simp only [mul_sub,mul_one,sum_sub_distrib,htot]
    rw [hx]
    have ht₀ : |∑ n, w n*(R n y-1)| ≤ ∑ n, w n*|R n y-1| := by
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
      intro n _
      rw [abs_mul,abs_of_nonneg (hw n)]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht₀ q).trans
      ((convexOn_pow q).map_sum_le (w := w) (p := fun n => |R n y-1|)
        (fun n _ => hw n) htot (fun n _ => Set.mem_Ici.mpr (abs_nonneg _)))
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hj y) (hμ y)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmgf hK)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro n _
  simp_rw [mul_left_comm (μ _) (w n),← mul_sum]
  rw [mul_left_comm K (w n)]
  rcases (hw n).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hpoint n h) (hw n)
end
end WindowMerge
