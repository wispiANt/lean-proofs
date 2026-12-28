module

public import FixedProof.Corner.CubeFacts
public import FixedProof.Corner.MainGb
public import FixedProof.Corner.DescBMix

@[expose] public section

/-! The density of the cube on unit intervals: it grows at least like `e^{ℓy}` up to the rank `k`, where `e^ℓ` is the quotient of
the atoms at `k + 2` and `k + 1`. From the log concavity `cubeF_logconcave` and `cubeF_step`. -/
open Finset
namespace Corner

/-- the real atom -/
noncomputable def ca (m : ℕ) (Q x : ℝ) : ℝ := gb m x * Q ^ x * (1 - Q) ^ ((m : ℝ) - x)

theorem ca_nat {m : ℕ} (Q : ℝ) {a : ℕ} (ha : a ≤ m) : ca m Q a = (m.choose a : ℝ) * Q ^ a * (1 - Q) ^ (m - a) := by
  unfold ca
  rw [gb_nat, Real.rpow_natCast, ← Nat.cast_sub ha, Real.rpow_natCast]

theorem ca_pos {m : ℕ} {Q x : ℝ} (h0 : 0 < Q) (h1 : Q < 1) (hx : -1 < x) (hx1 : x < m + 1) : 0 < ca m Q x := by
  unfold ca gb
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < m + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < x + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < m - x + 1 by linarith)
  have := Real.rpow_pos_of_pos h0 x
  have := Real.rpow_pos_of_pos (show 0 < 1 - Q by linarith) ((m:ℝ) - x)
  positivity

/-- quotient of neighbouring atoms -/
theorem ca_step {m : ℕ} {Q x : ℝ} (h0 : 0 < Q) (h1 : Q < 1) :
    ca m Q (x + 1) * ((x + 1) * (1 - Q)) = ca m Q x * ((m - x) * Q) := by
  unfold ca
  have g : gb m x * (m - x) = gb m (x + 1) * (x + 1) := by
    have a := gb_pred' m (x + 1); have b := gb_pred m (x + 1)
    rw [add_sub_cancel_right] at a
    have : (m:ℝ) + 1 ≠ 0 := by positivity
    rw [a, b]; field_simp; ring
  have e1 : Q ^ (x + 1) = Q ^ x * Q := by rw [Real.rpow_add h0, Real.rpow_one]
  have e2 : (1 - Q) ^ ((m:ℝ) - x) = (1 - Q) ^ ((m:ℝ) - (x + 1)) * (1 - Q) := by
    rw [show (m:ℝ) - x = (m - (x + 1)) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
  rw [e1, e2]
  linear_combination -(Q ^ x * Q * (1 - Q) ^ ((m:ℝ) - (x + 1)) * (1 - Q)) * g

section
variable {m : ℕ} {Q : ℝ}

theorem cubeF_der (hm : 1 ≤ m) (h0 : 0 < Q) (h1 : Q < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) m) :
    HasDerivAt (cubeF m Q) (deriv (cubeF m Q) x) x :=
  (((cubeF_mono hm h0 h1).2.1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

/-- **slope of the cube density** -/
theorem cube_slope (hm : 1 ≤ m) (h0 : 0 < Q) (h1 : Q < 1) {k ℓ : ℝ} (hk : k + 2 < m)
    (hℓ : Real.exp ℓ * ((k + 2) * (1 - Q)) ≤ (m - k - 1) * Q) {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) (hy : y ≤ k) :
    deriv (cubeF m Q) x * Real.exp (ℓ * (y - x)) ≤ deriv (cubeF m Q) y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  set g := deriv (cubeF m Q) with hg
  have gp : ∀ z ∈ Set.Ioo (-1:ℝ) m, 0 < g z := (cubeF_mono hm h0 h1).2.2
  have conc := cubeF_logconcave hm h0 h1
  have q1 : 0 < 1 - Q := by linarith
  -- Cauchy on `[y, y+1]`
  have d1 : ∀ z ∈ Set.Icc y (y + 1), HasDerivAt (fun z => cubeF m Q (z + 1)) (g (z + 1)) z := fun z hz => by
    simpa using (cubeF_der hm h0 h1 (x := z + 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩).comp_add_const z 1
  have d2 : ∀ z ∈ Set.Icc y (y + 1), HasDerivAt (cubeF m Q) (g z) z := fun z hz =>
    cubeF_der hm h0 h1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨c, hc, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun z => cubeF m Q (z + 1)) (fun z => g (z + 1)) (show y < y + 1 by linarith)
    (fun z hz => (d1 z hz).continuousAt.continuousWithinAt) (fun z hz => d1 z (Set.Ioo_subset_Icc_self hz)) (cubeF m Q) g
    (fun z hz => (d2 z hz).continuousAt.continuousWithinAt) (fun z hz => d2 z (Set.Ioo_subset_Icc_self hz))
  have s1 := cubeF_step h0 h1 (m := m) (x := y + 1) ⟨by linarith, by linarith⟩
  have s2 := cubeF_step h0 h1 (m := m) (x := y + 1 + 1) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_right] at s1 s2
  change _ = ca m Q (y + 1) at s1
  change _ = ca m Q (y + 1 + 1) at s2
  rw [s1, s2] at e
  have st := ca_step (m := m) (x := y + 1) h0 h1
  have ap := ca_pos (m := m) h0 h1 (x := y + 1) (by linarith) (by linarith)
  have mc : c ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have mc1 : c + 1 ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have gc := gp c mc
  -- `e^ℓ g c ≤ g (c + 1)`
  have r1 : Real.exp ℓ * g c ≤ g (c + 1) := by
    have a1 : Real.exp ℓ * ((y + 2) * (1 - Q)) ≤ (m - y - 1) * Q := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) q1.le) (Real.exp_pos ℓ).le) (hℓ.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    have a2 : Real.exp ℓ * ca m Q (y + 1) ≤ ca m Q (y + 1 + 1) := by
      have p : 0 < (y + 2) * (1 - Q) := mul_pos (by linarith) q1
      refine le_of_mul_le_mul_right ?_ p
      have : ca m Q (y + 1 + 1) * ((y + 2) * (1 - Q)) = ca m Q (y + 1) * ((m - y - 1) * Q) := by
        rw [show (y + 2 : ℝ) = y + 1 + 1 by ring, st]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left a1 ap.le
      linarith
    have a3 := mul_le_mul_of_nonneg_right a2 gc.le
    have : (Real.exp ℓ * g c) * ca m Q (y + 1) ≤ g (c + 1) * ca m Q (y + 1) := by linarith
    exact le_of_mul_le_mul_right this ap
  have r2 : ℓ ≤ Real.log (g (c + 1)) - Real.log (g c) := by
    have := Real.log_le_log (mul_pos (Real.exp_pos ℓ) gc) r1
    rw [Real.log_mul (Real.exp_pos ℓ).ne' gc.ne', Real.log_exp] at this
    linarith
  -- concavity
  have mx : x ∈ Set.Ioo (-1:ℝ) m := ⟨hx, by linarith⟩
  have my : y ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith, by linarith⟩
  have t1 := conc.slope_anti_adjacent mx mc hlt hc.1
  have t2 := conc.slope_anti_adjacent my mc1 hc.1 (show c < c + 1 by linarith)
  simp only [add_sub_cancel_left, div_one] at t1 t2
  have t3 : ℓ ≤ (Real.log (g y) - Real.log (g x)) / (y - x) := (r2.trans t2).trans t1
  rw [le_div_iff₀ (by linarith)] at t3
  have gx := gp x mx; have gy := gp y my
  calc g x * Real.exp (ℓ * (y - x)) = Real.exp (Real.log (g x) + ℓ * (y - x)) := by rw [Real.exp_add, Real.exp_log gx]
    _ ≤ Real.exp (Real.log (g y)) := Real.exp_le_exp.2 (by linarith)
    _ = g y := Real.exp_log gy

/-- the cube measure of a family through its proportions -/
theorem cubeMu_prop {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset) :
    cubeMu m Q T = ∑ a ∈ range (m + 1), ((m.choose a : ℝ) * Q ^ a * (1 - Q) ^ (m - a)) * prop m T a := by
  unfold cubeMu
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (m + 1)) (fun I hI => by
    have := card_le_card (mem_powerset.1 (hT hI)); rw [card_range] at this; exact mem_range.2 (by omega))]
  refine sum_congr rfl fun a _ => ?_
  have h := prop_card hT a
  calc ∑ I ∈ T.filter (fun I => I.card = a), Q ^ I.card * (1 - Q) ^ (m - I.card)
      = ∑ I ∈ T.filter (fun I => I.card = a), Q ^ a * (1 - Q) ^ (m - a) := sum_congr rfl fun I hI => by rw [(mem_filter.1 hI).2]
    _ = ((m.choose a : ℝ) * prop m T a) * (Q ^ a * (1 - Q) ^ (m - a)) := by rw [sum_const, nsmul_eq_mul, h]
    _ = _ := by ring

end
end Corner
