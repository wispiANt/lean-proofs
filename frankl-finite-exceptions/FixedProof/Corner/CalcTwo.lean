module

public import FixedProof.Corner.CalcH
public import FixedProof.Corner.CalcShift

@[expose] public section

/-! Comparison of the increments `H` for neighbouring widths and for a raised `D`. -/
open Finset
namespace Corner

theorem Sys.translate {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) (q : ℝ) :
    Sys C h w t (A - q) (B - q) (fun y => W (y + q)) (fun y => Φ (y + q)) (fun y => Φ1 (y + q)) (fun y => Φ2 (y + q)) (fun y => Φ3 (y + q)) := by
  have m : ∀ y ∈ Set.Ioo (A - q) (B - q), y + q ∈ Set.Ioo A B := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨S.C1, S.h0, S.h1, S.w1, S.wh, fun y hy => S.pos _ (m y hy), fun y hy => (S.dW _ (m y hy)).comp_add_const y q,
    fun y hy => (S.d1 _ (m y hy)).comp_add_const y q, fun y hy => (S.d2 _ (m y hy)).comp_add_const y q,
    fun y hy => (S.d3 _ (m y hy)).comp_add_const y q, fun y hy => S.lo _ (m y hy), fun y hy => S.hi _ (m y hy),
    fun y hy => S.neg _ (m y hy), fun y hy => S.b1 _ (m y hy), fun y hy => S.b2 _ (m y hy), fun y hy => S.b3 _ (m y hy), S.tail⟩

theorem KK_translate (t : ℕ) (W : ℝ → ℝ) (z x q : ℝ) : KK t (fun y => W (y + q)) z x = KK t W (z + q) x := by
  have e : ∀ y : ℝ, lat t (fun y => W (y + q)) y = lat t W (y + q) := fun y =>
    sum_congr rfl fun l _ => by show W _ = W _; congr 1; ring
  have e2 : z + x + q = z + q + x := by ring
  rw [KK, KK, e, e, e2]

/-- the quotient `(1 - a) b / (1 - b)` at two points near `q` -/
theorem ro_two {q g a b a' b' : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) (hg : g ≤ 1 / 100) (ha : |a - q| ≤ g) (hb : |b - q| ≤ g) (hb' : |b' - q| ≤ g) :
    |(1 - a') * b' / (1 - b') - (1 - a) * b / (1 - b) - (-(a' - a) * q + (b' - b)) / (1 - q)| ≤ 12 * g * (|a' - a| + |b' - b|) := by
  have h1 := abs_le.1 ha; have h2 := abs_le.1 hb; have h3 := abs_le.1 hb'
  have g0 : 0 ≤ g := (abs_nonneg _).trans ha
  have c1 : 1 / 2 ≤ 1 - b := by linarith
  have c2 : 1 / 2 ≤ 1 - b' := by linarith
  have c3 : 1 / 2 ≤ 1 - q := by linarith
  have p1 : 0 < 1 - b := by linarith
  have p2 : 0 < 1 - b' := by linarith
  have p3 : 0 < 1 - q := by linarith
  have e : (1 - a') * b' / (1 - b') - (1 - a) * b / (1 - b) - (-(a' - a) * q + (b' - b)) / (1 - q)
      = -((a' - a) * (b' / (1 - b') - q / (1 - q))) + (b' - b) * ((1 - a) / ((1 - b) * (1 - b')) - 1 / (1 - q)) := by
    field_simp; ring
  have t1 : |b' / (1 - b') - q / (1 - q)| ≤ 4 * g := by
    have e1 : b' / (1 - b') - q / (1 - q) = (b' - q) / ((1 - b') * (1 - q)) := by field_simp; ring
    rw [e1, abs_div, abs_of_pos (mul_pos p2 p3), div_le_iff₀ (mul_pos p2 p3)]
    have : 1 / 2 * (1 / 2) ≤ (1 - b') * (1 - q) := mul_le_mul c2 c3 (by norm_num) p2.le
    nlinarith
  have t2 : |(1 - a) / ((1 - b) * (1 - b')) - 1 / (1 - q)| ≤ 12 * g := by
    have e1 : (1 - a) / ((1 - b) * (1 - b')) - 1 / (1 - q)
        = ((1 - q) * (-(a - q)) - (-(b - q) * (1 - b') + (1 - q) * (-(b' - q)))) / ((1 - b) * (1 - b') * (1 - q)) := by field_simp; ring
    have d : 28 / 100 ≤ (1 - b) * (1 - b') * (1 - q) := by
      have x3 : 2 / 3 - 1 / 100 ≤ 1 - b := by linarith
      have x4 : 2 / 3 - 1 / 100 ≤ 1 - b' := by linarith
      have x5 : 2 / 3 ≤ 1 - q := by linarith
      calc (28:ℝ) / 100 ≤ (2 / 3 - 1 / 100) * (2 / 3 - 1 / 100) * (2 / 3) := by norm_num
        _ ≤ _ := by gcongr
    have n : |(1 - q) * (-(a - q)) - (-(b - q) * (1 - b') + (1 - q) * (-(b' - q)))| ≤ 301 / 100 * g := by
      have y1 : |(1 - q) * (-(a - q))| ≤ 1 * g := by
        rw [abs_mul, abs_neg, abs_of_pos p3]; gcongr; linarith
      have y2 : |-(b - q) * (1 - b')| ≤ g * (1 + 1 / 100) := by
        rw [abs_mul, abs_neg, abs_of_pos p2]; gcongr; linarith
      have y3 : |(1 - q) * (-(b' - q))| ≤ 1 * g := by
        rw [abs_mul, abs_neg, abs_of_pos p3]; gcongr; linarith
      refine (abs_sub _ _).trans ((add_le_add y1 ((abs_add_le _ _).trans (add_le_add y2 y3))).trans ?_)
      linarith
    have pp : 0 < (1 - b) * (1 - b') * (1 - q) := by positivity
    rw [e1, abs_div, abs_of_pos pp, div_le_iff₀ pp]
    have := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 12 * g)
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left t1 (abs_nonneg (a' - a))
  have := mul_le_mul_of_nonneg_left t2 (abs_nonneg (b' - b))
  have := mul_nonneg g0 (abs_nonneg (a' - a))
  linarith

/-- the leading term of the change of `H` -/
theorem two_core (C E A : ℝ) (hC : 1 ≤ C) (hE : 1 ≤ E) (hA : 1 ≤ A) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : Tw C) (q H G θ x y : ℝ), K * c.e ≤ 1 →
    0 < q → q ≤ 1 / 3 → H ∈ Set.Icc (0:ℝ) 1 → G ∈ Set.Icc (0:ℝ) 1 → |H - q| ≤ E * c.e → 0 ≤ θ → |x| ≤ A * θ → |y| ≤ A * θ →
    c.δ₁ ≤ A * θ → c.δ₂ / c.h ≤ A * (c.e * θ) →
    |KK c.t c.V c.z G - KK c.t c.W c.z H - (-x * q + y) / (1 - q)| ≤ A * (c.e * θ) →
    |c.Ψ c.z - c.Φ c.z - (y - x) / (q * (1 - q))| ≤ A * (c.e * θ) → |(G - H) - (x + y) / 2| ≤ K * (c.e * θ) := by
  obtain ⟨K, hK, H0⟩ := Tw.sol_diff C E hC hE
  refine ⟨K * (10 * A) + 2 * A, by nlinarith, fun c q H G θ x y he q0 q3 hH hG hHq hθ hx hy d1 d2 r1 r2 => ?_⟩
  have e0 := c.e0; have e1 := c.e1
  have KA : 0 ≤ K * A := by positivity
  have h := H0 c q H G (by nlinarith) ⟨q0.le, by linarith⟩ hH hG hHq
  set R := KK c.t c.V c.z G - KK c.t c.W c.z H with hR
  set F := c.Ψ c.z - c.Φ c.z with hF
  have q1 : 0 < 1 - q := by linarith
  have q2 : 1 / 2 ≤ 1 - q := by linarith
  set Y := c.e * θ with hY
  have Y0 : 0 ≤ Y := by positivity
  have Rb : |R| ≤ 8 * A * θ := by
    have x1 : |(-x * q + y) / (1 - q)| ≤ 4 * (A * θ) := by
      rw [abs_div, abs_of_pos q1, div_le_iff₀ q1]
      have : |-x * q + y| ≤ A * θ * 1 + A * θ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hy)
        rw [abs_mul, abs_neg, abs_of_pos q0]; gcongr; linarith
      have : 0 ≤ A * θ := by positivity
      nlinarith
    have x2 : A * Y ≤ A * θ := by rw [hY]; gcongr; exact mul_le_of_le_one_left hθ e1
    have e : R = (R - (-x * q + y) / (1 - q)) + (-x * q + y) / (1 - q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 0 ≤ A * θ := by positivity
    linarith
  have key : (G - H) - (x + y) / 2 = ((G - H) - (R - q * (1 + q) / 2 * F)) + ((R - (-x * q + y) / (1 - q)) - q * (1 + q) / 2 * (F - (y - x) / (q * (1 - q)))) := by
    field_simp; ring
  have h2 : |q * (1 + q) / 2 * (F - (y - x) / (q * (1 - q)))| ≤ 1 * (A * Y) := by
    rw [abs_mul, abs_of_pos (by positivity)]; gcongr; nlinarith
  have h3 : K * (c.e * (c.δ₁ + |R|) + c.δ₂ / c.h) ≤ K * (10 * A) * Y := by
    have : c.e * (c.δ₁ + |R|) ≤ c.e * (A * θ + 8 * A * θ) := by gcongr
    calc _ ≤ K * (c.e * (A * θ + 8 * A * θ) + A * Y) := by gcongr
      _ = _ := by rw [hY]; ring
  rw [key]
  refine (abs_add_le _ _).trans ((add_le_add (h.trans h3) ((abs_sub _ _).trans (add_le_add r1 h2))).trans (le_of_eq (by ring)))

end Corner
