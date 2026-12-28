module

public import FixedProof.Corner.MainTree
public import FixedProof.Corner.MainEnvD
public import FixedProof.Corner.DescBDef

@[expose] public section

set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

/-- the statement of Lemma 12 for one set of data -/
def StepH (P : Dat r) (κ c C : ℝ) : Prop := ∀ x : Nd r, P.Ok x → x.D ≤ P.d + P.ep * P.t → ∃ A : ℝ, |A - 1| ≤ C / P.w ∧
      A * P.SS x + c * P.gam x ≤ ∑ i, P.pr x i * P.SS (P.child κ x i) + (P.w ^ 30)⁻¹

theorem low_succ {k : ℕ} {x : Nd r} (hx : P.Ok x) : P.low κ (k + 1) x = ∑ i, P.pr x i * P.low κ k (P.child κ x i) := by
  conv_lhs => unfold Dat.low
  rw [if_pos hx]

/-- position of a node `k` steps before the end of a descent of `k₀` steps that ends at width `M` -/
structure Inv (P : Dat r) (κ : ℝ) (M k₀ k : ℕ) (x : Nd r) : Prop where
  m : x.m = M + k
  kk : k ≤ k₀
  D0 : (P.d : ℝ) ≤ x.D
  D1 : x.D ≤ P.d + 2 * κ * P.h * ((k₀ : ℝ) - k)

/-- every radius, also a missing one, is at most `x_m + 4ηt + 1` -/
theorem rad_le (P : Dat r) (h : 0 ≤ P.et * P.t) (m : ℕ) (D N : ℝ) : P.rad m D N ≤ P.x m + 4 * P.et * P.t + 1 := by
  unfold Dat.rad
  split
  · rename_i he
    have := (abs_le.1 he.choose_spec.1).2
    linarith
  · exact le_rfl

namespace Env
variable (E : Env δ C P)
include E

theorem low_nonneg (κ : ℝ) (k : ℕ) (x : Nd r) : 0 ≤ P.low κ k x := by
  induction k generalizing x with
  | zero => unfold Dat.low; split <;> norm_num
  | succ k ih =>
    unfold Dat.low
    split
    · rename_i hx
      exact sum_nonneg fun i _ => mul_nonneg (E.pr_nonneg hx i) (ih _)
    · exact le_rfl

/-- the envelope is not below the ideal radius -/
theorem B_ge {D : ℝ} (h0 : (P.d:ℝ) ≤ D) (h1 : D ≤ P.d + P.ep * P.t) {m : ℕ} (hm : 1 ≤ m) (hw : P.Win (m - 1) D) :
    P.x m ≤ P.B m D := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hw
  obtain ⟨-, -, j3⟩ := E.K.J1 h0 h1
  by_cases hg : 0 ≤ P.g s D
  · exact le_of_eq (if_pos hg).symm
  · have := ((j3 hw).2.2 (by have := mt (j3 hw).1.mpr hg; omega)).2.2.1
    linarith

theorem rw1 : (r:ℝ) * (4 * P.et * P.t + 1) ≤ P.w := by
  have h1 := E.rCd
  have C1 := E.K.C1
  have w0 := E.N.w0
  have r0 := P.r0
  have d0 := E.N.d0
  have a : r * δ ≤ 1 / 1000 := by
    have : r * (1 * δ) ≤ r * (C * δ) := by gcongr
    linarith
  have b : r * P.et ≤ 1 / 1000 := (mul_le_mul_of_nonneg_left E.N.et1 r0.le).trans a
  have c : r * P.et * P.t ≤ 1 / 1000 * P.w := mul_le_mul b E.N.tw P.t0.le (by norm_num)
  have d : r * 1 ≤ r * (δ * P.w) := mul_le_mul_of_nonneg_left E.N.w1 r0.le
  have e : r * δ * P.w ≤ 1 / 1000 * P.w := mul_le_mul_of_nonneg_right a w0.le
  linarith

/-- crude bound at every node near the window -/
theorem SS_le {x : Nd r} (h0 : (P.d:ℝ) ≤ x.D) (h1 : x.D ≤ P.d + P.ep * P.t) (hm : 1 ≤ x.m) (hw : P.Win (x.m - 1) x.D) :
    P.SS x ≤ P.w := by
  have a := E.B_ge h0 h1 hm hw
  have b : ∑ i, P.XX x i ≤ ∑ _i : Fin r, (P.x x.m + 4 * P.et * P.t + 1) :=
    sum_le_sum fun i _ => rad_le P (mul_nonneg E.N.et0.le P.t0.le) _ _ _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  have c := mul_le_mul_of_nonneg_left a P.r0.le
  have := E.rw1
  unfold Dat.SS
  linarith

theorem inv_child {M k₀ k : ℕ} {x : Nd r} (hκ : 0 ≤ κ) (h : Inv P κ M k₀ (k + 1) x) (hx : P.Ok x) (i : Fin r) :
    Inv P κ M k₀ k (P.child κ x i) := by
  have p0 := (E.pp_mem hx).1
  have p2 := E.pp2 hx
  have h0 := E.N.h0
  have k1 : 0 ≤ κ * P.h * P.pp x := by positivity
  have k2 : κ * P.h * P.pp x ≤ κ * P.h * 2 := mul_le_mul_of_nonneg_left p2 (by positivity)
  have e := h.D1
  push_cast at e
  refine ⟨?_, by have := h.kk; omega, ?_, ?_⟩
  · change x.m - 1 = _; have := h.m; omega
  · change (P.d:ℝ) ≤ x.D + κ * P.h * P.pp x; linarith [h.D0]
  · change x.D + κ * P.h * P.pp x ≤ _; linarith

/-- **the recursion** -/
theorem desc_rec {M k₀ : ℕ} {c C₁ e : ℝ} (hκ : 0 ≤ κ) (hM : 1 ≤ M) (hW : ∀ k ≤ k₀, |((M + k : ℕ) : ℝ) - P.w| ≤ P.et * P.w)
    (hD : 2 * κ * P.h * k₀ ≤ P.ep * P.t) (hc : 0 ≤ c) (hC1 : 1 ≤ C₁) (hCw : 2 * C₁ ≤ P.w) (hS : StepH P κ c C₁) (he : 0 ≤ e)
    (hL : ∀ x : Nd r, Inv P κ M k₀ 0 x → P.Ok x → ¬ P.Lo x → P.SS x ≤ e) :
    ∀ (k : ℕ) (x : Nd r), Inv P κ M k₀ k x → P.SS x + c * (1 - C₁ / P.w) ^ k * P.cost κ k x ≤
      (1 + 2 * C₁ / P.w) ^ k * (k * (P.w ^ 30)⁻¹ + e + P.w * (P.bad κ k x + P.low κ k x)) := by
  have w0 := E.N.w0
  have h0 := E.N.h0
  set y := C₁ / P.w with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ w0]; linarith
  have ey : 2 * C₁ / P.w = 2 * y := by rw [hy]; ring
  rw [ey]
  have hDx : ∀ {k : ℕ} {x : Nd r}, Inv P κ M k₀ k x → x.D ≤ P.d + P.ep * P.t := fun {k x} h => by
    have := h.D1
    have : 0 ≤ 2 * κ * P.h * k := by positivity
    linarith
  have hcr : ∀ {k : ℕ} {x : Nd r}, Inv P κ M k₀ k x → P.SS x ≤ P.w := fun {k x} h => by
    refine E.SS_le h.D0 (hDx h) (by have := h.m; omega) ⟨?_, h.D0, ?_⟩
    · have a := hW k h.kk
      rw [← h.m] at a
      have b : ((x.m - 1 : ℕ) : ℝ) = x.m - 1 := by rw [Nat.cast_sub (by have := h.m; omega)]; simp
      rw [b]
      have := E.etw
      obtain ⟨a1, a2⟩ := abs_le.1 a
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := hDx h
      have : P.ep * P.t ≤ P.et * P.t := by
        have := E.N.epe
        have : δ * P.et ≤ 1 * P.et := mul_le_mul_of_nonneg_right (by linarith [E.N.d1]) E.N.et0.le
        exact mul_le_mul_of_nonneg_right (by linarith) P.t0.le
      have : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
      linarith
  have χ0 : 0 < (P.w ^ 30)⁻¹ := by positivity
  -- outside the window
  have off : ∀ (k : ℕ) (x : Nd r), Inv P κ M k₀ k x → P.bad κ k x = 1 → P.cost κ k x = 0 → P.SS x + c * (1 - y) ^ k * P.cost κ k x ≤
      (1 + 2 * y) ^ k * (k * (P.w ^ 30)⁻¹ + e + P.w * (P.bad κ k x + P.low κ k x)) := fun k x h hb hc0 => by
    rw [hb, hc0, mul_zero, add_zero]
    have a := hcr h
    have b := E.low_nonneg κ k x
    have g : 1 ≤ (1 + 2 * y) ^ k := one_le_pow₀ (by linarith)
    have : P.w ≤ k * (P.w ^ 30)⁻¹ + e + P.w * (1 + P.low κ k x) := by
      have : 0 ≤ P.w * P.low κ k x := by positivity
      have : 0 ≤ k * (P.w ^ 30)⁻¹ := by positivity
      linarith
    calc P.SS x ≤ 1 * (k * (P.w ^ 30)⁻¹ + e + P.w * (1 + P.low κ k x)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right g (by linarith)
  intro k
  induction k with
  | zero =>
    intro x h
    by_cases hx : P.Ok x
    · by_cases hl : P.Lo x
      · have a := hcr h
        have e1 : P.low κ 0 x = 1 := if_pos ⟨hx, hl⟩
        have e2 : P.bad κ 0 x = 0 := if_pos hx
        have e3 : P.cost κ 0 x = 0 := rfl
        rw [e1, e2, e3]; simp; linarith
      · have a := hL x h hx hl
        have e1 : P.low κ 0 x = 0 := if_neg fun h => hl h.2
        have e2 : P.bad κ 0 x = 0 := if_pos hx
        have e3 : P.cost κ 0 x = 0 := rfl
        rw [e1, e2, e3]; simp; linarith
    · exact off 0 x h (if_neg hx) rfl
  | succ k ih =>
    intro x h
    by_cases hx : P.Ok x
    swap
    · exact off (k + 1) x h (if_neg hx) (if_neg hx)
    obtain ⟨A, hA, hs⟩ := hS x hx (hDx h)
    obtain ⟨A1, A2⟩ := abs_le.1 hA
    have hpr0 := E.pr_nonneg hx
    have hpr1 := pr_sum P x
    rw [cost_succ hx, bad_succ hx, low_succ hx]
    set G := (1 + 2 * y) ^ k with hG
    set q := (1 - y) ^ k with hq
    have G1 : 1 ≤ G := one_le_pow₀ (by linarith)
    have q0 : 0 ≤ q := pow_nonneg (by linarith) k
    have q1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    set Sb := ∑ i, P.pr x i * P.bad κ k (P.child κ x i) with hSb
    set Sl := ∑ i, P.pr x i * P.low κ k (P.child κ x i) with hSl
    set Sc := ∑ i, P.pr x i * P.cost κ k (P.child κ x i) with hSc
    have b0 : 0 ≤ Sb := sum_nonneg fun i _ => mul_nonneg (hpr0 i) (E.bad_nonneg _ _ _)
    have l0 : 0 ≤ Sl := sum_nonneg fun i _ => mul_nonneg (hpr0 i) (E.low_nonneg _ _ _)
    have c0 : 0 ≤ Sc := sum_nonneg fun i _ => mul_nonneg (hpr0 i) (E.cost_nonneg _ _ _)
    have g0 := (E.gam_ge hx).2.2.2
    have hsum : ∑ i, P.pr x i * P.SS (P.child κ x i) ≤ G * (k * (P.w ^ 30)⁻¹ + e + P.w * (Sb + Sl)) - c * q * Sc := by
      have : ∀ i ∈ univ, P.pr x i * P.SS (P.child κ x i) ≤ G * (k * (P.w ^ 30)⁻¹ + e) * P.pr x i + G * P.w * (P.pr x i * P.bad κ k (P.child κ x i))
          + G * P.w * (P.pr x i * P.low κ k (P.child κ x i)) - c * q * (P.pr x i * P.cost κ k (P.child κ x i)) := fun i _ => by
        have := mul_le_mul_of_nonneg_left (ih _ (E.inv_child hκ h hx i)) (hpr0 i)
        linarith
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hpr1]
      ring
    -- divide by `A`
    set Y := G * (((k:ℝ) + 1) * (P.w ^ 30)⁻¹ + e + P.w * (Sb + Sl)) with hY
    set Z := c * q * (P.gam x + Sc) with hZ
    have Y0 : 0 ≤ Y := by positivity
    have Z0 : 0 ≤ Z := by positivity
    have main : A * P.SS x ≤ Y - Z := by
      have a1 : (P.w ^ 30)⁻¹ ≤ G * (P.w ^ 30)⁻¹ := le_mul_of_one_le_left χ0.le G1
      have a2 : c * q * P.gam x ≤ c * P.gam x := by
        have : c * P.gam x * q ≤ c * P.gam x * 1 := mul_le_mul_of_nonneg_left q1 (by positivity)
        linarith
      rw [hY, hZ]
      linarith
    have Ap : 0 < A := by linarith
    have fin : P.SS x ≤ (1 + 2 * y) * Y - (1 - y) * Z := by
      have b1 : Y ≤ A * ((1 + 2 * y) * Y) := by
        have : 1 ≤ A * (1 + 2 * y) := by nlinarith
        have := mul_le_mul_of_nonneg_right this Y0
        linarith
      have b2 : A * ((1 - y) * Z) ≤ Z := by
        have : A * (1 - y) ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right this Z0
        linarith
      have : A * P.SS x ≤ A * ((1 + 2 * y) * Y - (1 - y) * Z) := by linarith
      exact le_of_mul_le_mul_left this Ap
    rw [pow_succ, pow_succ, ← hG, ← hq]
    push_cast
    have e1 : c * (q * (1 - y)) * (P.gam x + Sc) = (1 - y) * Z := by rw [hZ]; ring
    have e2 : G * (1 + 2 * y) * (((k:ℝ) + 1) * (P.w ^ 30)⁻¹ + e + P.w * (Sb + Sl)) = (1 + 2 * y) * Y := by rw [hY]; ring
    rw [e1, e2]; linarith

end Env
end Corner
