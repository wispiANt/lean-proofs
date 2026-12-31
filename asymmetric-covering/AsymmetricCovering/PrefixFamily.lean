module
public import AsymmetricCovering.PrefixCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite reduction before estimating the modulus. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
open scoped Classical
noncomputable section
variable {D K : Type} [Fintype D] [DecidableEq D] [CommRing K] [DecidableEq K]
  [Fintype K] {t : ℕ}

def error (A : Finset (Finset D)) (R : ℕ) :=
  ((univ.filter (Liu.missed A R)).card:ℝ) / 2^Fintype.card D

def norm (A : Finset (Finset D)) (R : ℕ) :=
  (Fintype.card D:ℝ)^R * A.card / 2^Fintype.card D

def labelMean (f : Word t → K) :=
  (∑ x, ((upLabels f x).card : ℝ)) / (2^t * Fintype.card K)

theorem mean_loss (ht : 0 < t) (A : Finset (Finset D)) (f : Word t → K) (v : D → K)
    (hv : ∀ i j, i ≠ j → IsUnit (v j - v i)) (R : ℕ) :
    ∑ x, loss A f v R x ≤
    (2:ℝ)^(Fintype.card D*t) * (error A R + Fintype.card D * (1 - labelMean f)) := by
  apply (sum_le_sum (s := univ) fun x _ => loss_bound A f v hv R x).trans
  rw [sum_add_distrib,shape_sum ht,sum_comm]
  have ho : ∑ a, outerLoss A R a = ((univ.filter (Liu.missed A R)).card:ℝ) := by
    unfold outerLoss
    rw [sum_boole]
  have he : (∑ x, (1 - ratio f x)) / (2:ℝ)^t = 1 - labelMean f := by
    unfold labelMean ratio
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_congr rfl (fun x _ => div_eq_mul_inv ((upLabels f x).card:ℝ) (Fintype.card K:ℝ)),← sum_mul,card_univ,
      show Fintype.card (Word t) = 2^t by simp [Word],Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hc (i : D) : ∑ x : Blocks D t, (1 - ratio f (x i)) =
      (2:ℝ)^(Fintype.card D*t) * (1 - labelMean f) := by
    rw [← he]
    exact coord_sum i (fun x => 1 - ratio f x)
  simp_rw [hc]
  rw [ho,sum_const,card_univ,nsmul_eq_mul]
  unfold error
  exact le_of_eq (by ring)

theorem raw_family (ht : 0 < t) (A : Finset (Finset D)) (f : Word t → K) (v : D → K)
    (hv : ∀ i j, i ≠ j → IsUnit (v j - v i)) (R : ℕ) (a b : ℝ)
    (hc : A.card / (2^Fintype.card D * (Fintype.card K:ℝ)^R) ≤ a)
    (hb : error A R + Fintype.card D * (1 - labelMean f) ≤ b) :
    PrefixFamily (Fintype.card D*t) R a b := by
  apply to_family (centers A f v) (misses A f v R)
  · intro s x hx
    have hh : s ∈ hit A f v R x := by simpa [misses] using hx
    exact (mem_filter.mp hh).2
  · rw [center_total ht,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))
    field_simp
  · rw [miss_total]
    exact mul_le_mul_of_nonneg_left ((mean_loss ht A f v hv R).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (Nat.cast_nonneg _)

end
end AsymmetricCovering.Prefix
