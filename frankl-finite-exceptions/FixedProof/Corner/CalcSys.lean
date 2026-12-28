module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic

@[expose] public section

/-! Weights `W = exp φ` on an interval, `Φ = φ'`, of size `h`, with derivatives of size `w^{-j}`. Sums over the lattice
`z, z - 1, …, z - t`. Everything is reduced to moments of the quotients `om ℓ = W (z - ℓ) / W z` and to one telescoping
identity. -/
open Finset
namespace Corner

/-- `ℓ`-th moments of a geometric sequence -/
theorem geo_moment (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ N : ℕ,
    ∑ l ∈ range N, (l : ℝ) ^ k * Real.exp (-(a * l)) ≤ M / a ^ (k + 1) := by
  refine ⟨k.factorial * 2 ^ k * 4, by positivity, fun a ha ha1 N => ?_⟩
  have h1 : ∀ l : ℕ, (l : ℝ) ^ k * Real.exp (-(a * l)) ≤ k.factorial * (2 / a) ^ k * Real.exp (-(a / 2)) ^ l := by
    intro l
    have h := Real.pow_div_factorial_le_exp (a / 2 * l) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at h
    have e1 : Real.exp (-(a * l)) = Real.exp (-(a / 2 * l)) * Real.exp (-(a / 2)) ^ l := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have e2 : (l : ℝ) ^ k = (2 / a) ^ k * (a / 2 * l) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e1, e2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 / a) ^ k * (a / 2 * l) ^ k * Real.exp (-(a / 2 * l))
        ≤ (2 / a) ^ k * (Real.exp (a / 2 * l) * k.factorial) * Real.exp (-(a / 2 * l)) := by gcongr
      _ = (2 / a) ^ k * k.factorial * (Real.exp (a / 2 * l) * Real.exp (-(a / 2 * l))) := by ring
      _ = _ := by rw [← Real.exp_add]; simp; ring
  have h2 : ∑ l ∈ range N, Real.exp (-(a / 2)) ^ l ≤ 4 / a := by
    have hx1 : Real.exp (-(a / 2)) < 1 := (Real.exp_lt_exp.2 (by linarith : -(a / 2) < 0)).trans_eq Real.exp_zero
    have hb : a / 4 ≤ 1 - Real.exp (-(a / 2)) := by
      have := Real.exp_bound_div_one_sub_of_interval (x := a / 2) (by linarith) (by linarith)
      rw [Real.exp_neg]
      have h3 : 1 + a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
      have h4 : (Real.exp (a / 2))⁻¹ ≤ (1 + a / 2)⁻¹ := inv_anti₀ (by linarith) h3
      have h5 : (1 + a / 2)⁻¹ ≤ 1 - a / 4 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    calc ∑ l ∈ range N, Real.exp (-(a / 2)) ^ l ≤ ∑' l : ℕ, Real.exp (-(a / 2)) ^ l :=
          (summable_geometric_of_lt_one (by positivity) hx1).sum_le_tsum _ fun _ _ => by positivity
      _ = (1 - Real.exp (-(a / 2)))⁻¹ := tsum_geometric_of_lt_one (by positivity) hx1
      _ ≤ (a / 4)⁻¹ := inv_anti₀ (by linarith) hb
      _ = 4 / a := by rw [inv_div]
  calc _ ≤ ∑ l ∈ range N, k.factorial * (2 / a) ^ k * Real.exp (-(a / 2)) ^ l := sum_le_sum fun l _ => h1 l
    _ = k.factorial * (2 / a) ^ k * ∑ l ∈ range N, Real.exp (-(a / 2)) ^ l := by rw [mul_sum]
    _ ≤ k.factorial * (2 / a) ^ k * (4 / a) := by gcongr
    _ = _ := by rw [div_pow, pow_succ a k]; field_simp

structure Sys (C h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ) : Prop where
  C1 : 1 ≤ C
  h0 : 0 < h
  h1 : h ≤ 1
  w1 : 1 ≤ w
  wh : 1 ≤ w * h ^ 2
  pos : ∀ y ∈ Set.Ioo A B, 0 < W y
  dW : ∀ y ∈ Set.Ioo A B, HasDerivAt W (Φ y * W y) y
  d1 : ∀ y ∈ Set.Ioo A B, HasDerivAt Φ (Φ1 y) y
  d2 : ∀ y ∈ Set.Ioo A B, HasDerivAt Φ1 (Φ2 y) y
  d3 : ∀ y ∈ Set.Ioo A B, HasDerivAt Φ2 (Φ3 y) y
  lo : ∀ y ∈ Set.Ioo A B, h / C ≤ Φ y
  hi : ∀ y ∈ Set.Ioo A B, Φ y ≤ C * h
  neg : ∀ y ∈ Set.Ioo A B, Φ1 y ≤ -(1 / (C * w))
  b1 : ∀ y ∈ Set.Ioo A B, |Φ1 y| ≤ C / w
  b2 : ∀ y ∈ Set.Ioo A B, |Φ2 y| ≤ C / w ^ 2
  b3 : ∀ y ∈ Set.Ioo A B, |Φ3 y| ≤ C / w ^ 3
  tail : Real.exp (-(h / C * (t + 1))) ≤ (w⁻¹) ^ 100

/-- `W (z - ℓ) / W z` -/
noncomputable def om (W : ℝ → ℝ) (z : ℝ) (l : ℕ) : ℝ := W (z - l) / W z
/-- lattice sum -/
noncomputable def lat (t : ℕ) (W : ℝ → ℝ) (z : ℝ) : ℝ := ∑ l ∈ range (t + 1), W (z - l)

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3)
include S

theorem C0 : 0 < C := lt_of_lt_of_le one_pos S.C1
theorem w0 : 0 < w := lt_of_lt_of_le one_pos S.w1

theorem mem {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) {y : ℝ} (h1 : z - (t + 1) ≤ y) (h2 : y ≤ z) :
    y ∈ Set.Ioo A B := ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem mem_l {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) {l : ℕ} (hl : l ≤ t + 1) : z - l ∈ Set.Ioo A B :=
  S.mem hz (by have : (l : ℝ) ≤ t + 1 := by exact_mod_cast hl
               linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])

theorem mem_z {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) : z ∈ Set.Ioo A B := by simpa using S.mem_l hz (Nat.zero_le _)

/-- mean value inequality on the interval, for two functions -/
theorem mvt {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ y ∈ Set.Ioo A B, HasDerivAt f (f' y) y) {x y : ℝ}
    (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hK : ∀ u ∈ Set.Icc x y, |f' u| ≤ K) (hxy : x ≤ y) :
    |f y - f x| ≤ K * (y - x) := by
  have := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := K)
    (fun u hu => (hf u ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hK u hu) (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at this

theorem dPhi {x y : ℝ} (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hxy : x ≤ y) :
    |Φ y - Φ x| ≤ C / w * (y - x) :=
  S.mvt S.d1 hx hy (fun u hu => S.b1 u ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩) hxy

theorem dPhi1 {x y : ℝ} (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hxy : x ≤ y) :
    |Φ1 y - Φ1 x| ≤ C / w ^ 2 * (y - x) :=
  S.mvt S.d2 hx hy (fun u hu => S.b2 u ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩) hxy

theorem dPhi2 {x y : ℝ} (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hxy : x ≤ y) :
    |Φ2 y - Φ2 x| ≤ C / w ^ 3 * (y - x) :=
  S.mvt S.d3 hx hy (fun u hu => S.b3 u ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩) hxy

theorem dlog {y : ℝ} (hy : y ∈ Set.Ioo A B) : HasDerivAt (fun u => Real.log (W u)) (Φ y) y := by
  have := (S.dW y hy).log (S.pos y hy).ne'
  rwa [mul_div_assoc, div_self (S.pos y hy).ne', mul_one] at this

/-- `log W y - log W x - Φ y (y - x)` is quadratic -/
theorem log_quad {x y : ℝ} (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hxy : x ≤ y) :
    |Real.log (W y) - Real.log (W x) - Φ y * (y - x)| ≤ C / w * (y - x) ^ 2 := by
  have := S.mvt (f := fun u => Real.log (W u) - Φ y * u) (f' := fun u => Φ u - Φ y) (K := C / w * (y - x))
    (fun u hu => by simpa using (S.dlog hu).fun_sub ((hasDerivAt_id u).const_mul (Φ y))) hx hy
    (fun u hu => by
      have hu' : u ∈ Set.Ioo A B := ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩
      rw [abs_sub_comm]
      refine (S.dPhi hu' hy hu.2).trans ?_
      have : 0 ≤ C / w := div_nonneg S.C0.le S.w0.le
      exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) this) hxy
  calc _ = |Real.log (W y) - Φ y * y - (Real.log (W x) - Φ y * x)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

theorem log_lo {x y : ℝ} (hx : x ∈ Set.Ioo A B) (hy : y ∈ Set.Ioo A B) (hxy : x ≤ y) :
    h / C * (y - x) ≤ Real.log (W y) - Real.log (W x) := by
  refine (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv (f := fun u => Real.log (W u)) ?_ ?_ ?_ x
    (Set.left_mem_Icc.2 hxy) y (Set.right_mem_Icc.2 hxy) hxy
  · intro u hu
    exact (S.dlog ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (S.dlog ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have hu' : u ∈ Set.Ioo A B := ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩
    rw [(S.dlog hu').deriv]; exact S.lo u hu'

variable {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B)
include hz

theorem om_pos {l : ℕ} (hl : l ≤ t + 1) : 0 < om W z l := div_pos (S.pos _ (S.mem_l hz hl)) (S.pos _ (S.mem_z hz))

theorem om_eq {l : ℕ} (hl : l ≤ t + 1) :
    om W z l = Real.exp (-(Real.log (W z) - Real.log (W (z - l)))) := by
  rw [neg_sub, Real.exp_sub, Real.exp_log (S.pos _ (S.mem_l hz hl)), Real.exp_log (S.pos _ (S.mem_z hz))]; rfl

theorem om_le {l : ℕ} (hl : l ≤ t + 1) : om W z l ≤ Real.exp (-(h / C * l)) := by
  rw [S.om_eq hz hl]
  have := S.log_lo (S.mem_l hz hl) (S.mem_z hz) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  rw [sub_sub_cancel] at this
  exact Real.exp_le_exp.2 (by linarith)

theorem om_le_one {l : ℕ} (hl : l ≤ t + 1) : om W z l ≤ 1 :=
  (S.om_le hz hl).trans (Real.exp_le_one_iff.2 (by
    have := div_nonneg S.h0.le S.C0.le
    have := mul_nonneg this (Nat.cast_nonneg (α := ℝ) l); linarith))

theorem om_tail : om W z (t + 1) ≤ (w⁻¹) ^ 100 := by
  refine le_trans (S.om_le hz le_rfl) ?_
  have := S.tail; push_cast; exact this

theorem om_zero : om W z 0 = 1 := by
  simp [om, (S.pos _ (S.mem_z hz)).ne']

theorem om_succ {l : ℕ} (hl : l ≤ t) : om W z (l + 1) = om W z l * om W (z - l) 1 := by
  have := (S.pos _ (S.mem_l hz (by omega : l ≤ t + 1))).ne'
  rw [om, om, om, div_mul_div_comm, mul_comm (W (z - l)), mul_div_mul_right _ _ this]
  push_cast; ring_nf

/-- the telescoping identity -/
theorem tele (G : ℕ → ℝ) : ∑ l ∈ range (t + 1), om W z l * (G l - om W (z - l) 1 * G (l + 1))
    = G 0 - om W z (t + 1) * G (t + 1) := by
  rw [← one_mul (G 0), ← S.om_zero hz, ← Finset.sum_range_sub' (fun l => om W z l * G l)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [S.om_succ hz (by simpa [Nat.lt_succ_iff] using hl)]; ring

theorem moment (k : ℕ) {M : ℝ} (hM : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ N : ℕ,
    ∑ l ∈ range N, (l : ℝ) ^ k * Real.exp (-(a * l)) ≤ M / a ^ (k + 1)) :
    ∑ l ∈ range (t + 1), om W z l * (l : ℝ) ^ k ≤ M * C ^ (k + 1) / h ^ (k + 1) := by
  have ha : 0 < h / C := div_pos S.h0 S.C0
  have ha1 : h / C ≤ 1 := (div_le_one S.C0).2 (S.h1.trans S.C1)
  refine le_trans (sum_le_sum fun l hl => ?_) ((hM _ ha ha1 (t + 1)).trans_eq ?_)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (S.om_le hz (Nat.le_of_lt (mem_range.1 hl))) (by positivity)
  · rw [div_pow, div_div_eq_mul_div]

omit hz in
/-- bound of a weighted sum by moments of order `≤ 2` -/
theorem lat_eq (z : ℝ) (hz : z ∈ Set.Ioo (A + t + 1) B) : lat t W z = W z * ∑ l ∈ range (t + 1), om W z l := by
  rw [lat, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [om, mul_div_cancel₀ _ (S.pos _ (S.mem_z hz)).ne']

end Sys
end Corner
