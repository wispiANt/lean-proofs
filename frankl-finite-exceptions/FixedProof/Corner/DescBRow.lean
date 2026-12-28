module

public import FixedProof.Corner.DescBPos
public import FixedProof.Corner.DescBCube

@[expose] public section

open Finset
namespace Corner

/-- `A` bounds the inverses of all sizes, `h` is the scale of the slopes -/
structure Num (m N t k : ℕ) (D Q A h : ℝ) : Prop where
  h0 : 0 < h
  h1 : h ≤ 1
  A0 : 0 < A
  Ah : 64 * A ≤ h ^ 2
  kt : t + 2 ≤ k
  km : k + 2 < m
  kD : (k:ℝ) + 2 ≤ D
  DN : D < N
  i1 : 1 ≤ A * ((k:ℝ) - 1 - t)
  i2 : 1 ≤ A * ((m:ℝ) - k - 1)
  i3 : 1 ≤ A * (D - k)
  i4 : 1 ≤ A * (N - D)
  hρ : ((k:ℝ) + 1) * (N - D + k + 1) ≤ (1 - h / 2) * ((m - k) * (D - k))
  Q0 : 0 < Q
  Q1 : Q < 1
  hQ : (k:ℝ) * (1 - Q) ≤ (1 - h / 2) * ((m - k + 1) * Q)
  gap : 25 * A / h ≤ Q - (D - k + 1) / (N + 1)

theorem lW_step (m N : ℕ) (D z : ℝ) : gb m (z - 1) * gb N (D - (z - 1)) * ((m - z + 1) * (D - z + 1)) =
    gb m z * gb N (D - z) * (z * (N - D + z)) := by
  have g1 := gb_step m z
  have g2 := gb_step N (D - z + 1)
  rw [show D - z + 1 - 1 = D - z by ring, show (N:ℝ) + 1 - (D - z + 1) = N - D + z by ring] at g2
  rw [show D - (z - 1) = D - z + 1 by ring]
  rw [show (m:ℝ) + 1 - z = m - z + 1 by ring] at g1
  calc _ = (gb m (z - 1) * (m - z + 1)) * (gb N (D - z + 1) * (D - z + 1)) := by ring
    _ = (gb m z * z) * (gb N (D - z) * (N - D + z)) := by rw [g1, ← g2]
    _ = _ := by ring

/-- `1/x ≤ A` from `1 ≤ A y`, `y ≤ x` -/
theorem inv_le_A {A x y : ℝ} (hA : 0 < A) (h : 1 ≤ A * y) (hxy : y ≤ x) : 1 / x ≤ A := by
  have y0 : 0 < y := by by_contra hc; push Not at hc; have := mul_nonpos_of_nonneg_of_nonpos hA.le hc; linarith
  rw [div_le_iff₀ (by linarith)]
  exact h.trans (mul_le_mul_of_nonneg_left hxy hA.le)

namespace Num
variable {m N t k : ℕ} {D Q A h : ℝ} (S : Num m N t k D Q A h)
include S

theorem basic : (t:ℝ) + 2 ≤ k ∧ (k:ℝ) + 2 < m ∧ (0:ℝ) ≤ t ∧ A ≤ h / 64 := by
  have a : (t:ℝ) + 2 ≤ k := by exact_mod_cast S.kt
  have b : (k:ℝ) + 2 < m := by exact_mod_cast S.km
  have := S.Ah; have := S.h0; have := S.h1
  exact ⟨a, b, Nat.cast_nonneg t, by nlinarith⟩

/-- the gain of the cube over the layer per rank -/
noncomputable def _root_.Corner.gG (N k : ℕ) (D Q : ℝ) : ℝ := Real.log ((N - D + k) / (D - k + 1) * (Q / (1 - Q)))

theorem gG_ge : 25 * A / h ≤ gG N k D Q := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have h0 := S.h0; have Q0 := S.Q0; have Q1 := S.Q1; have DN := S.DN; have kD := S.kD
  refine S.gap.trans ?_
  have p : 0 < (N:ℝ) - D + k := by linarith
  have q : 0 < D - k + 1 := by linarith
  have q1 : 0 < 1 - Q := by linarith
  have N1 : (0:ℝ) < N + 1 := by positivity
  set b := (D - k + 1) / ((N:ℝ) + 1) with hb
  have b0 : 0 < b := by positivity
  have e1 : 1 - b = (N - D + k) / (N + 1) := by rw [hb]; field_simp; ring
  have b1' : 0 < 1 - b := by rw [e1]; positivity
  have e : (N - D + k) / (D - k + 1) * (Q / (1 - Q)) = (1 - b) * Q / (b * (1 - Q)) := by rw [e1, hb]; field_simp
  unfold gG
  rw [e]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  have e2 : 1 - b * (1 - Q) / ((1 - b) * Q) = (Q - b) / ((1 - b) * Q) := by field_simp; ring
  have g0 : 0 ≤ Q - b := le_trans (by have := S.A0; positivity) S.gap
  rw [e2, le_div_iff₀ (by positivity)]
  have : (1 - b) * Q ≤ 1 := by nlinarith
  nlinarith

theorem gG0 : 0 < gG N k D Q := lt_of_lt_of_le (by have := S.A0; have := S.h0; positivity) S.gG_ge

theorem exp_gG : Real.exp (gG N k D Q) = (N - D + k) / (D - k + 1) * (Q / (1 - Q)) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have Q0 := S.Q0; have Q1 := S.Q1; have DN := S.DN; have kD := S.kD
  have p : 0 < (N:ℝ) - D + k := by linarith
  have q : 0 < D - k + 1 := by linarith
  have q1 : 0 < 1 - Q := by linarith
  exact Real.exp_log (by positivity)

theorem Wpos {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ m) (h2 : z ≤ D) : 0 < gb m z * gb N (D - z) :=
  (dWgb ⟨by linarith, by linarith, by linarith, by have := S.DN; linarith⟩).1

/-- decay of the layer atoms -/
theorem layW (z : ℝ) (z1 : 1 ≤ z) (zk : z ≤ k + 1) : z * (N - D + z) ≤ (1 - h / 2) * ((m - z + 1) * (D - z + 1)) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have := S.h1
  calc z * (N - D + z) ≤ ((k:ℝ) + 1) * (N - D + k + 1) := mul_le_mul zk (by linarith) (by linarith) (by linarith)
    _ ≤ _ := S.hρ
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith)

/-- slope of the cube -/
noncomputable def _root_.Corner.lC (m k : ℕ) (Q : ℝ) : ℝ := Real.log ((m - k - 1) * Q / ((k + 2) * (1 - Q)))

theorem exp_lC : Real.exp (lC m k Q) * (((k:ℝ) + 2) * (1 - Q)) = (m - k - 1) * Q := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have Q0 := S.Q0; have Q1 := S.Q1
  have q1 : 0 < 1 - Q := by linarith
  have p : 0 < (m:ℝ) - k - 1 := by linarith
  have k2 : (0:ℝ) < k + 2 := by linarith
  unfold lC
  rw [Real.exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem f0_lo (z : ℝ) (z0 : 0 ≤ z) (zk : z ≤ k) : h / 4 ≤ f0 m N D z := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have h0 := S.h0; have h1 := S.h1
  have p1 : 0 < (m:ℝ) - z + 1 := by linarith
  have p2 : 0 < z + 1 := by linarith
  have p3 : 0 < D - z + 1 := by linarith
  have p4 : 0 < N - D + z + 1 := by linarith
  have a1 := log_le_psi p1; have a2 := psi_le_log p2; have a3 := log_le_psi p3; have a4 := psi_le_log p4
  have i1 := inv_le_A S.A0 S.i2 (show (m:ℝ) - k - 1 ≤ m - z + 1 by linarith)
  have i2 := inv_le_A S.A0 S.i3 (show D - k ≤ D - z + 1 by linarith)
  have W := S.layW (z + 1) (by linarith) (by linarith)
  have q1 : 0 < (m:ℝ) - z := by linarith
  have q2 : 0 < D - z := by linarith
  have W2 : (z + 1) * (N - D + z + 1) ≤ (1 - h / 2) * ((m - z + 1) * (D - z + 1)) := by
    calc _ = (z + 1) * (N - D + (z + 1)) := by ring
      _ ≤ _ := W
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith) p1.le) (by linarith)
  have L := Real.log_le_log (mul_pos p2 p4) W2
  rw [Real.log_mul p2.ne' p4.ne', Real.log_mul (by linarith) (mul_pos p1 p3).ne', Real.log_mul p1.ne' p3.ne'] at L
  have L2 := Real.log_le_sub_one_of_pos (show 0 < 1 - h / 2 by linarith)
  unfold f0
  linarith

theorem f0_hi (z : ℝ) (z0 : (k:ℝ) - 1 ≤ z) (zk : z ≤ k) : f0 m N D z ≤ lC m k Q - 16 * A / h := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have h0 := S.h0; have h1 := S.h1; have A0 := S.A0; have Q0 := S.Q0; have Q1 := S.Q1
  have p1 : 0 < (m:ℝ) - z + 1 := by linarith
  have p2 : 0 < z + 1 := by linarith
  have p3 : 0 < D - z + 1 := by linarith
  have p4 : 0 < N - D + z + 1 := by linarith
  have a1 := psi_le_log p1; have a2 := log_le_psi p2; have a3 := psi_le_log p3; have a4 := log_le_psi p4
  have i1 := inv_le_A A0 S.i1 (show (k:ℝ) - 1 - t ≤ z + 1 by linarith)
  have i2 := inv_le_A A0 S.i4 (show (N:ℝ) - D ≤ N - D + z + 1 by linarith)
  have k0 : (0:ℝ) < k := by linarith
  have r1 : 0 < (m:ℝ) - k - 1 := by linarith
  have r3 : 0 < D - k + 1 := by linarith
  have r4 : 0 < N - D + k := by linarith
  have q1 : 0 < 1 - Q := by linarith
  -- monotone logarithms
  have l1 : Real.log (m - z + 1) ≤ Real.log (m - k - 1) + 3 * A := by
    have e : Real.log ((m - z + 1) / (m - k - 1)) ≤ (m - z + 1) / (m - k - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div p1.ne' r1.ne'] at e
    have : ((m:ℝ) - z + 1) / (m - k - 1) - 1 ≤ 3 * A := by
      rw [sub_le_iff_le_add, div_le_iff₀ r1]; have := S.i2; linarith
    linarith
  have l3 : Real.log (D - z + 1) ≤ Real.log (D - k + 1) + A := by
    have e : Real.log ((D - z + 1) / (D - k + 1)) ≤ (D - z + 1) / (D - k + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div p3.ne' r3.ne'] at e
    have : (D - z + 1) / (D - k + 1) - 1 ≤ A := by
      rw [sub_le_iff_le_add, div_le_iff₀ r3]; have := S.i3; linarith
    linarith
  have l2 : Real.log (k + 2) ≤ Real.log (z + 1) + 2 * A := by
    have k2 : (0:ℝ) < k + 2 := by linarith
    have e : Real.log ((k + 2) / (z + 1)) ≤ (k + 2) / (z + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div k2.ne' p2.ne'] at e
    have : ((k:ℝ) + 2) / (z + 1) - 1 ≤ 2 * A := by
      rw [sub_le_iff_le_add, div_le_iff₀ p2]
      have := S.i1
      have : A * ((k:ℝ) - 1 - t) ≤ A * (z + 1) := mul_le_mul_of_nonneg_left (by linarith) A0.le
      linarith
    linarith
  have l4 : Real.log (N - D + k) ≤ Real.log (N - D + z + 1) := Real.log_le_log r4 (by linarith)
  have G := S.gG_ge
  unfold gG at G
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div r4.ne' r3.ne', Real.log_div Q0.ne' q1.ne'] at G
  have k2 : (0:ℝ) < k + 2 := by linarith
  unfold lC f0
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul r1.ne' Q0.ne', Real.log_mul k2.ne' q1.ne']
  have : 25 * A / h = 16 * A / h + 9 * (A / h) := by ring
  have : A ≤ A / h := by rw [le_div_iff₀ h0]; nlinarith
  linarith

theorem lay : (∀ y ∈ Set.Icc ((k:ℝ) - 1) k,
      HasDerivAt (fun y => ∑ l ∈ range (t + 1), gb m (y - l) * gb N (D - (y - l))) (lden m N t D y) y ∧ 0 < lden m N t D y) ∧
    ∀ x ∈ Set.Icc ((k:ℝ) - 1) k, ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, x ≤ y →
      lden m N t D y ≤ lden m N t D x * Real.exp (lC m k Q * (y - x)) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have h0 := S.h0; have h1 := S.h1; have A0 := S.A0
  refine lay_anti (ρ := 1 - h / 2) (ρ' := 1 - h / 4) (B := 4 * A) (a := h / 4) (γ := 16 * A / h) S.kt (by have := S.km; omega)
    (by linarith) DN (by linarith) (by linarith) ?_ ?_ (by linarith) (fun z z1 zk => S.layW z z1 (by linarith)) ?_ S.f0_lo S.f0_hi
  · have := S.Ah
    nlinarith [mul_pos A0 h0]
  · have : 16 * A / h * (1 - (1 - h / 4)) = 4 * A := by field_simp; ring
    linarith
  · intro z z1 zk
    have := inv_le_A A0 S.i2 (show (m:ℝ) - k - 1 ≤ m - z + 1 by linarith)
    have := inv_le_A A0 S.i1 z1
    have := inv_le_A A0 S.i3 (show D - k ≤ D - z + 1 by linarith)
    have := inv_le_A A0 S.i4 (show (N:ℝ) - D ≤ N - D + z by linarith)
    linarith

/-- layer quotients against cube quotients below `k` -/
theorem tau (i : ℕ) (hi : i < k) : Real.exp (gG N k D Q - 2 * A * i) ≤ (N - D + k - i) / (D - k + 1 + i) * (Q / (1 - Q)) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have A0 := S.A0; have Q0 := S.Q0; have Q1 := S.Q1
  have ik : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have p : 0 < (N:ℝ) - D + k := by linarith
  have q : 0 < D - k + 1 := by linarith
  have q1 : 0 < 1 - Q := by linarith
  have p' : 0 < (N:ℝ) - D + k - i := by linarith
  have q' : 0 < D - k + 1 + i := by linarith
  rw [Real.exp_sub, S.exp_gG, div_le_iff₀ (Real.exp_pos _)]
  -- `e^{2Ai} ≥ (1 + Ai)²`
  have e1 : (1 + A * i) * (1 + A * i) ≤ Real.exp (2 * A * i) := by
    have a := Real.add_one_le_exp (A * i)
    have : 0 ≤ A * i := by positivity
    calc _ ≤ Real.exp (A * i) * Real.exp (A * i) := mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have e2 : (N - D + k : ℝ) ≤ (N - D + k - i) * (1 + A * i) := by
    have : 1 ≤ A * (N - D + k - i) := S.i4.trans (mul_le_mul_of_nonneg_left (by linarith) A0.le)
    have := mul_le_mul_of_nonneg_right this i0
    linarith
  have e3 : (D - k + 1 + i : ℝ) ≤ (D - k + 1) * (1 + A * i) := by
    have : 1 ≤ A * (D - k + 1) := S.i3.trans (mul_le_mul_of_nonneg_left (by linarith) A0.le)
    have := mul_le_mul_of_nonneg_right this i0
    linarith
  have e4 : (N - D + k) / (D - k + 1) ≤ (N - D + k - i) / (D - k + 1 + i) * Real.exp (2 * A * i) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ q q']
    have u : 0 ≤ 1 + A * i := by positivity
    calc (N - D + k : ℝ) * (D - k + 1 + i) ≤ ((N - D + k - i) * (1 + A * i)) * ((D - k + 1) * (1 + A * i)) :=
          mul_le_mul e2 e3 q'.le (by positivity)
      _ = (N - D + k - i) * (D - k + 1) * ((1 + A * i) * (1 + A * i)) := by ring
      _ ≤ (N - D + k - i) * (D - k + 1) * Real.exp (2 * A * i) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_right e4 (show 0 ≤ Q / (1 - Q) by positivity)
  linarith

/-- quotient of layer and cube quotient, `a + 1 ≤ D` -/
theorem quot (a : ℕ) (hm : a + 1 ≤ m) :
    gb m a * gb N (D - a) * ca m Q (a + 1 : ℕ) * (D - a) * (1 - Q) = gb m (a + 1 : ℕ) * gb N (D - (a + 1 : ℕ)) * ca m Q a * ((N - D + a + 1) * Q) := by
  have s1 := lW_step m N D ((a:ℝ) + 1)
  have s2 := ca_step (m := m) (x := a) S.Q0 S.Q1
  rw [add_sub_cancel_right] at s1
  push_cast
  have am : (a:ℝ) + 1 ≤ m := by exact_mod_cast hm
  have p : (0:ℝ) < (a:ℝ) + 1 := by positivity
  have p2 : (0:ℝ) < m - a := by linarith
  refine mul_right_cancel₀ (mul_pos p p2).ne' ?_
  have e1 : (m:ℝ) - (a + 1) + 1 = m - a := by ring
  have e2 : D - ((a:ℝ) + 1) + 1 = D - a := by ring
  rw [e1, e2] at s1
  linear_combination (ca m Q ((a:ℝ) + 1) * (a + 1) * (1 - Q)) * s1 + (gb m ((a:ℝ) + 1) * gb N (D - ((a:ℝ) + 1)) * (a + 1) * (N - D + (a + 1))) * s2

set_option maxHeartbeats 1000000 in
/-- **one row** -/
theorem row {u : ℕ → ℝ} {X χ : ℝ} (hu1 : ∀ a, u a ≤ 1) (hu0 : ∀ a, 0 ≤ u a) (hu : ∀ a, u (a + 1) ≤ u a) (hz : ∀ a : ℕ, D - 1 ≤ a → u a = 0)
    (X0 : (k:ℝ) - 1 ≤ X) (X1 : X ≤ k) (χ0 : 0 ≤ χ) (_χ1 : χ ≤ 1)
    (hmass : ∑ a ∈ range (m + 1), gb m a * gb N (D - a) * u a = ∑ l ∈ range (t + 1), gb m (X - l) * gb N (D - (X - l)))
    (hs : (1 - χ) * (gb m k * gb N (D - k)) ≤ ∑ l ∈ range (t + 1), gb m ((k:ℝ) - l) * gb N (D - (k - l)) -
      ∑ l ∈ range (t + 1), gb m ((k:ℝ) - 1 - l) * gb N (D - (k - 1 - l)))
    (hlow : ∑ a ∈ range k, gb m a * gb N (D - a) - ∑ l ∈ range (t + 1), gb m ((k:ℝ) - 1 - l) * gb N (D - (k - 1 - l)) ≤
      χ * (gb m k * gb N (D - k))) :
    cubeF m Q X ≤ ∑ a ∈ range (m + 1), ca m Q a * u a + 3 * χ * ca m Q k := by
  obtain ⟨b1, b2, b3, b4⟩ := S.basic
  have kD := S.kD; have DN := S.DN; have h0 := S.h0; have h1 := S.h1; have A0 := S.A0; have Q0 := S.Q0; have Q1 := S.Q1
  have km := S.km
  have hm1 : 1 ≤ m := by omega
  set Fl : ℝ → ℝ := fun y => ∑ l ∈ range (t + 1), gb m (y - l) * gb N (D - (y - l)) with hFl
  set W : ℕ → ℝ := fun a => gb m a * gb N (D - a) with hW
  have Wk : 0 < W k := S.Wpos (by linarith) (by linarith) (by linarith)
  have wk : 0 < ca m Q k := ca_pos Q0 Q1 (by linarith) (by linarith)
  have q1 : 0 < 1 - Q := by linarith
  have wa : ∀ a : ℕ, a ≤ k → 0 < ca m Q a := fun a ha => by
    have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have ak : (a:ℝ) ≤ k := by exact_mod_cast ha
    exact ca_pos Q0 Q1 (by linarith) (by linarith)
  -- positions
  have pos := ratio_pos X0 X1 (f := Fl) (g := cubeF m Q) (f' := lden m N t D) (g' := deriv (cubeF m Q)) (fun y hy => (S.lay.1 y hy).1)
    (fun y hy => cubeF_der hm1 Q0 Q1 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun y hy => (cubeF_mono hm1 Q0 Q1).2.2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩) (fun x hx y hy hxy => by
      have a := S.lay.2 x hx y hy hxy
      have b := cube_slope hm1 Q0 Q1 (k := k) (ℓ := lC m k Q) b2 S.exp_lC.le (show -1 < x by linarith [hx.1]) hxy hy.2
      have gx := (cubeF_mono hm1 Q0 Q1).2.2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have lx := (S.lay.1 x hx).2
      calc lden m N t D y * deriv (cubeF m Q) x ≤ lden m N t D x * Real.exp (lC m k Q * (y - x)) * deriv (cubeF m Q) x :=
            mul_le_mul_of_nonneg_right a gx.le
        _ = lden m N t D x * (deriv (cubeF m Q) x * Real.exp (lC m k Q * (y - x))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b lx.le)
  have stepk : cubeF m Q k - cubeF m Q (k - 1) = ca m Q k := cubeF_step Q0 Q1 ⟨by linarith, by linarith⟩
  rw [stepk] at pos
  -- the fraction at `k`
  set θ := (Fl X - ∑ a ∈ range k, W a) / W k with hθ
  have hθ' : ∑ a ∈ range (m + 1), W a * u a = ∑ a ∈ range k, W a + θ * W k := by
    rw [hθ, div_mul_cancel₀ _ Wk.ne']; change ∑ a ∈ range (m + 1), gb m a * gb N (D - a) * u a = _; rw [hmass]; ring
  have G0 := S.gG0
  have mx := mix (m := m) (k := k) (W := W) (w := fun a => ca m Q a) (u := u) (θ := θ) (G := gG N k D Q) (B := 4 * A) (ρ := 1 - h / 2)
    (by omega) Wk wk (fun a ha => (wa a ha.le).le) hu1 hu ?_ (by linarith) (by linarith) (by positivity) ?_ ?_ ?_ hθ'
  rotate_left
  · -- above `k`
    intro a hka
    induction a, hka using Nat.le_induction with
    | base => intro _; linarith
    | succ a hka ih =>
      intro ham
      by_cases hD : D - 1 ≤ ((a + 1 : ℕ):ℝ)
      · rw [hz _ hD]; simp
      push Not at hD
      push_cast at hD
      have ka : (k:ℝ) ≤ a := by exact_mod_cast hka
      -- it is enough to have the quotient without `u`
      have key : ∀ b : ℕ, k ≤ b → b ≤ a + 1 → W b * ca m Q k ≤ W k * ca m Q b := by
        intro b hkb
        induction b, hkb using Nat.le_induction with
        | base => intro _; linarith
        | succ b hkb ih2 =>
          intro hba
          have i2 := ih2 (by omega)
          have kb : (k:ℝ) ≤ b := by exact_mod_cast hkb
          have ba : (b:ℝ) + 1 ≤ a + 1 := by exact_mod_cast hba
          have bm : (b:ℝ) + 1 ≤ m := by exact_mod_cast (show b + 1 ≤ m by omega)
          have qt := S.quot b (by omega)
          have wb : 0 < ca m Q b := ca_pos Q0 Q1 (by linarith) (by linarith)
          have wb1 : 0 < ca m Q (b + 1 : ℕ) := ca_pos Q0 Q1 (by push_cast; linarith) (by push_cast; linarith)
          -- `(D - b)(1 - Q) ≤ (N - D + b + 1) Q`
          have t1 : (D - b) * (1 - Q) ≤ (N - D + b + 1) * Q := by
            have e : 1 ≤ Real.exp (gG N k D Q) := Real.one_le_exp G0.le
            rw [S.exp_gG, div_mul_div_comm, le_div_iff₀ (mul_pos (by linarith) q1), one_mul] at e
            have v1 : (D - b) * (1 - Q) ≤ (D - k + 1) * (1 - Q) := mul_le_mul_of_nonneg_right (by linarith) q1.le
            have v2 : (N - D + k) * Q ≤ (N - D + b + 1) * Q := mul_le_mul_of_nonneg_right (by linarith) Q0.le
            linarith
          have p : 0 < (N - D + b + 1) * Q := mul_pos (by linarith) Q0
          have Wb : 0 < W b := S.Wpos (by linarith) (by linarith) (by linarith)
          -- `W(b+1) w(b) ≤ W(b) w(b+1)`
          have t2 : W (b + 1) * ca m Q b ≤ W b * ca m Q (b + 1 : ℕ) := by
            refine le_of_mul_le_mul_right ?_ p
            have : W (b + 1) * ca m Q b * ((N - D + b + 1) * Q) = W b * ca m Q (b + 1 : ℕ) * ((D - b) * (1 - Q)) := by
              simp only [hW]; linarith
            rw [this]
            exact mul_le_mul_of_nonneg_left t1 (mul_pos Wb wb1).le
          have t3 := mul_le_mul_of_nonneg_right t2 wk.le
          have t4 := mul_le_mul_of_nonneg_right i2 wb1.le
          refine le_of_mul_le_mul_right ?_ wb
          linarith
      have := mul_le_mul_of_nonneg_right (key (a + 1) (by omega) le_rfl) (hu0 (a + 1))
      exact this
  · have := S.gG_ge
    have e : 25 * A / h = 25 * (A / h) := by ring
    have e2 : A = (A / h) * h := by field_simp
    have p : 0 < A / h := by positivity
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ h / 2 by linarith)
    rw [e] at this
    nlinarith
  · -- decay of the cube atoms
    intro a ha
    have ak : (a:ℝ) + 1 < k := by exact_mod_cast ha
    have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have st := ca_step (m := m) (x := a) Q0 Q1
    have w1 : 0 < ca m Q ((a:ℝ) + 1) := ca_pos Q0 Q1 (by linarith) (by linarith)
    have p : 0 < (m - a : ℝ) * Q := mul_pos (by linarith) Q0
    push_cast
    refine le_of_mul_le_mul_right ?_ p
    rw [← st]
    have : ((a:ℝ) + 1) * (1 - Q) ≤ (1 - h / 2) * ((m - a) * Q) := by
      calc _ ≤ (k:ℝ) * (1 - Q) := mul_le_mul_of_nonneg_right ak.le q1.le
        _ ≤ _ := S.hQ
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) Q0.le) (by linarith)
    have := mul_le_mul_of_nonneg_left this w1.le
    linarith
  · -- quotients below `k`
    have key : ∀ j, j < k → ca m Q (k - 1 - j : ℕ) * Real.exp (gG N k D Q * ((j:ℝ) + 1) - 4 * A * ((j:ℝ) + 1) ^ 2) * W k ≤ W (k - 1 - j) * ca m Q k := by
      have one : ∀ j, j < k → ∀ b : ℕ, b + 1 = k - j → ca m Q b * W (b + 1) * Real.exp (gG N k D Q - 2 * A * j) ≤ W b * ca m Q (b + 1 : ℕ) := by
        intro j hj b hb
        have ej : (b:ℝ) = k - 1 - j := by
          have : b + 1 + j = k := by omega
          have : (b:ℝ) + 1 + j = k := by exact_mod_cast this
          linarith
        have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
        have qt := S.quot b (by omega)
        have ta := S.tau j hj
        have wb : 0 < ca m Q b := ca_pos Q0 Q1 (by linarith) (by linarith)
        have Wb1 : 0 < W (b + 1) := S.Wpos (by positivity) (by push_cast; linarith) (by push_cast; linarith)
        have e1 : (N:ℝ) - D + k - j = N - D + b + 1 := by rw [ej]; ring
        have e2 : D - k + 1 + j = D - b := by rw [ej]; ring
        rw [e1, e2] at ta
        have p : 0 < D - b := by linarith
        refine (mul_le_mul_of_nonneg_left ta (mul_pos wb Wb1).le).trans (le_of_eq ?_)
        rw [div_mul_div_comm, ← mul_div_assoc, div_eq_iff (mul_pos p q1).ne']
        simp only [hW]; linarith
      intro j
      induction j with
      | zero =>
        intro hj
        have o := one 0 hj (k - 1) (by omega)
        have e : k - 1 + 1 = k := by omega
        rw [e] at o
        have : Real.exp (gG N k D Q * (((0:ℕ):ℝ) + 1) - 4 * A * (((0:ℕ):ℝ) + 1) ^ 2) ≤ Real.exp (gG N k D Q - 2 * A * ((0:ℕ):ℝ)) :=
          Real.exp_le_exp.2 (by push_cast; linarith)
        have wb : 0 < ca m Q (k - 1 : ℕ) := wa _ (by omega)
        have := mul_le_mul_of_nonneg_left this (mul_pos wb Wk).le
        rw [Nat.sub_zero]
        linarith
      | succ j ih =>
        intro hj
        have i1 := ih (by omega)
        have o := one (j + 1) hj (k - 1 - (j + 1)) (by omega)
        have e : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        rw [e] at o
        set b := k - 1 - (j + 1) with hb
        have bk : (b:ℝ) + 1 ≤ k := by exact_mod_cast (show b + 1 ≤ k by omega)
        have ck : ((k - 1 - j : ℕ):ℝ) + 1 ≤ k := by exact_mod_cast (show k - 1 - j + 1 ≤ k by omega)
        have wb : 0 < ca m Q b := wa _ (by omega)
        have wc : 0 < ca m Q (k - 1 - j : ℕ) := wa _ (by omega)
        have Wc : 0 < W (k - 1 - j) := S.Wpos (Nat.cast_nonneg _) (by linarith) (by linarith)
        have ex : Real.exp (gG N k D Q * (((j + 1 : ℕ):ℝ) + 1) - 4 * A * (((j + 1 : ℕ):ℝ) + 1) ^ 2) ≤
            Real.exp (gG N k D Q - 2 * A * ((j + 1 : ℕ):ℝ)) * Real.exp (gG N k D Q * ((j:ℝ) + 1) - 4 * A * ((j:ℝ) + 1) ^ 2) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          push_cast
          have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
          have : 0 ≤ A * j := by positivity
          nlinarith
        -- multiply the two inequalities
        have m1 := mul_le_mul o i1 (by positivity) (by
          have : 0 < W b := S.Wpos (Nat.cast_nonneg _) (by linarith) (by linarith)
          positivity)
        have m2 := mul_le_mul_of_nonneg_left ex (mul_pos wb Wk).le
        refine le_of_mul_le_mul_right ?_ (mul_pos wc Wc)
        have m3 := mul_le_mul_of_nonneg_right m2 (mul_pos wc Wc).le
        linarith
    intro j hj
    have a := key j hj
    have wb : 0 < ca m Q (k - 1 - j : ℕ) := wa _ (by omega)
    have ex := Real.add_one_le_exp (gG N k D Q * ((j:ℝ) + 1) - 4 * A * ((j:ℝ) + 1) ^ 2)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ wk Wk]
    refine le_trans ?_ a
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) wb.le) Wk.le
  -- conclusion
  have ck : cubeF m Q ((k:ℝ) - 1) = ∑ a ∈ range k, ca m Q a := by
    have hk1 : k - 1 + 1 = k := by have := S.kt; omega
    have : ((k - 1 : ℕ):ℝ) = (k:ℝ) - 1 := by rw [Nat.cast_sub (by have := S.kt; omega)]; simp
    rw [← this, cubeF_nat Q0 Q1 (show k - 1 < m by omega), hk1]
    exact sum_congr rfl fun a ha => (ca_nat Q (by have := mem_range.1 ha; omega)).symm
  -- `θ ≥ (cube fraction) - 3χ`
  set H := (cubeF m Q X - cubeF m Q (k - 1)) / ca m Q k with hH
  have mono := (cubeF_mono hm1 Q0 Q1).1.monotoneOn
  have mX : X ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith, by linarith⟩
  have mk : (k:ℝ) ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith, by linarith⟩
  have mk1 : (k:ℝ) - 1 ∈ Set.Ioo (-1:ℝ) m := ⟨by linarith, by linarith⟩
  have H0 : 0 ≤ H := div_nonneg (by linarith [mono mk1 mX X0]) wk.le
  have H1 : H ≤ 1 := by rw [hH, div_le_one wk]; linarith [mono mX mk X1]
  have hHe : cubeF m Q X = cubeF m Q (k - 1) + H * ca m Q k := by rw [hH, div_mul_cancel₀ _ wk.ne']; ring
  have p1 : H * (Fl k - Fl (k - 1)) ≤ Fl X - Fl (k - 1) := by
    refine le_of_mul_le_mul_right ?_ wk
    have : H * (Fl k - Fl (k - 1)) * ca m Q k = (cubeF m Q X - cubeF m Q (k - 1)) * (Fl k - Fl (k - 1)) := by
      rw [hH]; field_simp
    rw [this]; exact pos
  have hs' : (1 - χ) * W k ≤ Fl k - Fl (k - 1) := hs
  have hl' : ∑ a ∈ range k, W a - Fl (k - 1) ≤ χ * W k := hlow
  have p2 : H - 3 * χ ≤ θ := by
    rw [hθ, le_div_iff₀ Wk]
    have a := mul_le_mul_of_nonneg_left hs' H0
    have b : H * (χ * W k) ≤ 1 * (χ * W k) := mul_le_mul_of_nonneg_right H1 (by positivity)
    have : 0 ≤ χ * W k := by positivity
    linarith
  have p3 := mul_le_mul_of_nonneg_right p2 wk.le
  rw [hHe, ck]
  linarith

end Num
end Corner
