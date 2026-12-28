module

public import FixedProof.Corner.CalcKap

@[expose] public section

/-! The radius after adding a label: `KK z (H z) = A z`. Sizes of `H`, `H'` and `H''`. -/
open Finset Asymptotics Filter
namespace Corner
namespace Cf

theorem KK_near (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Cf C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |KK c.t c.W c.z x - (x + (x / 2 + x ^ 2 / 2) * c.Φ c.z)| ≤ K * (c.e * c.h) ∧
    |KKz c.t c.W c.Φ c.z x - (x / 2 + x ^ 2 / 2) * c.Φ1 c.z| ≤ K * (c.e * (1 / c.w)) ∧
    |KKzz c.t c.W c.Φ c.Φ1 c.z x - ((x ^ 3 / 3 + x ^ 2 / 2 + x / 6) * c.Φ1 c.z ^ 2 + (x / 2 + x ^ 2 / 2) * c.Φ2 c.z)|
      ≤ K * (c.e * (1 / c.w ^ 2)) := by
  obtain ⟨K, hK, H⟩ := kap_near C hC
  refine ⟨K, hK, fun c x hx => ?_⟩
  have a1 := c.e0; have a2 := c.h0; have a3 := c.w0
  obtain ⟨z1, z2, z3⟩ := c.zeros
  have pw : ∀ (n : ℕ) (u : ℝ), HasDerivAt (fun u : ℝ => u ^ n) (n * u ^ (n - 1)) u := fun n u => hasDerivAt_pow n u
  have q1 := mvt0 (p := fun x => x + (x / 2 + x ^ 2 / 2) * c.Φ c.z) (p' := fun x => 1 + (1 / 2 + x) * c.Φ c.z)
    (fun u hu => c.dKx hu)
    (fun u => by
      refine ((hasDerivAt_id u).fun_add ((((hasDerivAt_id u).div_const 2).fun_add ((pw 2 u).div_const 2)).mul_const (c.Φ c.z))).congr_deriv ?_
      norm_num) z1 (by norm_num) (fun u hu => (H c u hu).1) hx
  have q2 := mvt0 (p := fun x => (x / 2 + x ^ 2 / 2) * c.Φ1 c.z) (p' := fun x => (1 / 2 + x) * c.Φ1 c.z)
    (fun u hu => c.dKzx hu)
    (fun u => by
      refine (((((hasDerivAt_id u).div_const 2).fun_add ((pw 2 u).div_const 2)).mul_const (c.Φ1 c.z))).congr_deriv ?_
      norm_num) z2 (by norm_num) (fun u hu => (H c u hu).2.2.1) hx
  have q3 := mvt0 (p := fun x => (x ^ 3 / 3 + x ^ 2 / 2 + x / 6) * c.Φ1 c.z ^ 2 + (x / 2 + x ^ 2 / 2) * c.Φ2 c.z)
    (p' := fun x => (x ^ 2 + x + 1 / 6) * c.Φ1 c.z ^ 2 + (1 / 2 + x) * c.Φ2 c.z)
    (fun u hu => c.dKzzx hu)
    (fun u => by
      refine ((((((pw 3 u).div_const 3).fun_add ((pw 2 u).div_const 2)).fun_add ((hasDerivAt_id u).div_const 6)).mul_const _).fun_add
        ((((hasDerivAt_id u).div_const 2).fun_add ((pw 2 u).div_const 2)).mul_const (c.Φ2 c.z))).congr_deriv ?_
      norm_num) z3 (by norm_num) (fun u hu => (H c u hu).2.2.2) hx
  exact ⟨q1.trans (mul_le_of_le_one_right (by positivity) hx.2), q2.trans (mul_le_of_le_one_right (by positivity) hx.2),
    q3.trans (mul_le_of_le_one_right (by positivity) hx.2)⟩

end Cf

/-- a solution of `KK z H = R` -/
structure Sol (C E : ℝ) extends Cf C where
  (q α β R R1 R2 H : ℝ)
  q0 : 1 / E ≤ q
  q1 : q ≤ 1 / 3
  a0 : 0 ≤ α
  a1 : α ≤ E / w
  b0 : 0 ≤ β
  b1 : β ≤ E / w
  nA : |R - q - q * (1 + q) / 2 * Φ z| ≤ E * (e * h)
  nA1 : |R1 + (α * q + β) / (1 - q)| ≤ E * (e * (1 / w))
  nA2 : |R2 - 2 * β * (α + β) / (1 - q) ^ 2| ≤ E * (e * (1 / w ^ 2))
  nF1 : |Φ1 z + (α + β) / (q * (1 - q))| ≤ E * (e * (1 / w))
  nF2 : |Φ2 z - (1 - 2 * q) * (α ^ 2 - β ^ 2) / (q * (1 - q)) ^ 2| ≤ E * (e * (1 / w ^ 2))
  Hm : H ∈ Set.Icc (0:ℝ) 1
  eq : KK t W z H = R

namespace Sol
variable {C E : ℝ}
/-- `H'` -/
noncomputable def H1 (s : Sol C E) : ℝ := (s.R1 + pf s.t s.W s.Φ s.z + s.Φ s.z * s.R) / kap s.t s.W s.Φ s.z s.H - 1
/-- `H''` -/
noncomputable def H2 (s : Sol C E) : ℝ := (s.R2 + pf1 s.t s.W s.Φ s.Φ1 s.z + s.Φ1 s.z * s.R + s.Φ s.z * s.R1
  - (1 + s.H1) * ((1 + s.H1) * kapx s.t s.W s.Φ s.Φ1 s.z s.H - s.Φ s.z * kap s.t s.W s.Φ s.z s.H)) / kap s.t s.W s.Φ s.z s.H

theorem main (C E : ℝ) (hC : 1 ≤ C) (hE : 1 ≤ E) : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Sol C E, K * s.e ≤ 1 →
    1 / 2 ≤ kap s.t s.W s.Φ s.z s.H ∧ |s.H - s.q| ≤ K * (s.e * s.h) ∧
    |s.H1 - (s.α - s.β) / 2| ≤ K * (s.e * (1 / s.w)) ∧
    |s.H2 + (1 - 2 * s.q) * (s.α + s.β) ^ 2 / (6 * (s.q * (1 - s.q)))| ≤ K * (s.e * (1 / s.w ^ 2)) := by
  obtain ⟨K0, hK0, G0⟩ := Cf.kap_near C hC
  obtain ⟨K1, hK1, G1⟩ := Cf.KK_near C hC
  have hC0 : 0 < C := by linarith
  have hE0 : 0 < E := by linarith
  let α := {s : Sol C E // 4 * (2 * C + K0) * s.e ≤ 1}
  let e : α → ℝ := fun i => i.1.e
  let h : α → ℝ := fun i => i.1.h
  let U : α → ℝ := fun i => 1 / i.1.w
  let H : α → ℝ := fun i => i.1.H
  let q : α → ℝ := fun i => i.1.q
  let κ : α → ℝ := fun i => kap i.1.t i.1.W i.1.Φ i.1.z i.1.H
  let F0 : α → ℝ := fun i => i.1.Φ i.1.z
  let F1 : α → ℝ := fun i => i.1.Φ1 i.1.z
  let F2 : α → ℝ := fun i => i.1.Φ2 i.1.z
  let kz : α → ℝ := fun i => kapz i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z i.1.H
  let kx : α → ℝ := fun i => kapx i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z i.1.H
  let k0 : α → ℝ := fun i => KKz i.1.t i.1.W i.1.Φ i.1.z i.1.H
  let k1 : α → ℝ := fun i => KKzz i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z i.1.H
  let a : α → ℝ := fun i => i.1.α
  let b : α → ℝ := fun i => i.1.β
  let X1 : α → ℝ := fun i => i.1.H1
  let X2 : α → ℝ := fun i => i.1.H2
  let u : α → ℝ := fun i => (1 - i.1.q)⁻¹
  let y : α → ℝ := fun i => (i.1.q)⁻¹
  have ep : ∀ i, 0 < e i := fun i => i.1.e0
  have hp : ∀ i, 0 < h i := fun i => i.1.h0
  have Up : ∀ i, 0 < U i := fun i => one_div_pos.2 i.1.w0
  have e1 : ∀ i, e i ≤ 1 := fun i => i.1.e1
  have hle : ∀ i, h i ≤ e i := fun i => i.1.he
  have h1 : ∀ i, h i ≤ 1 := fun i => (hle i).trans (e1 i)
  have Ueh : ∀ i, U i ≤ e i * h i := fun i => (i.1.wh).trans (by
    have := hp i; have := ep i; have := h1 i; show e i * h i ^ 2 ≤ _; gcongr; nlinarith)
  have q0 : ∀ i, 1 / E ≤ q i := fun i => i.1.q0
  have qp : ∀ i, 0 < q i := fun i => (one_div_pos.2 hE0).trans_le (q0 i)
  have q1 : ∀ i, q i ≤ 1 / 3 := fun i => i.1.q1
  have oU : ∀ i, |U i| = U i := fun i => abs_of_pos (Up i)
  have oh : ∀ i, |h i| = h i := fun i => abs_of_pos (hp i)
  have oe : ∀ i, |e i| = e i := fun i => abs_of_pos (ep i)
  have oU2 : ∀ i, |U i ^ 2| = U i ^ 2 := fun i => abs_of_pos (pow_pos (Up i) 2)
  have U2 : ∀ i : α, 1 / i.1.w ^ 2 = U i ^ 2 := fun i => (one_div_pow _ _).symm
  have divU : ∀ i : α, ∀ K, K / i.1.w = K * U i := fun i K => div_eq_mul_one_div _ _
  have heO : e =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oe]; simpa using e1 i
  have hO1 : h =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oh]; simpa using h1 i
  have hOe : h =O[⊤] e := bO 1 fun i => by rw [oh, oe, one_mul]; exact hle i
  have qO : q =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [abs_of_pos (qp i)]; simpa using (q1 i).trans (by norm_num)
  have uO : u =O[⊤] fun _ => (1:ℝ) := bO 2 fun i => by
    have := q1 i
    rw [abs_one, mul_one, abs_inv, abs_of_pos (show 0 < 1 - i.1.q by linarith [this] )]
    rw [inv_le_comm₀ (by linarith) two_pos]; show (2:ℝ)⁻¹ ≤ 1 - q i; linarith
  have yO : y =O[⊤] fun _ => (1:ℝ) := bO E fun i => by
    rw [abs_one, mul_one, abs_inv, abs_of_pos (show 0 < i.1.q from qp i), inv_le_comm₀ (qp i) hE0, ← one_div]; exact q0 i
  have one : (fun _ : α => (1:ℝ)) =O[⊤] fun _ => (1:ℝ) := isBigO_refl _ _
  have aO : a =O[⊤] U := bO E fun i => by rw [oU, ← divU, abs_of_nonneg i.1.a0]; exact i.1.a1
  have bO_ : b =O[⊤] U := bO E fun i => by rw [oU, ← divU, abs_of_nonneg i.1.b0]; exact i.1.b1
  have F0O : F0 =O[⊤] h := bO C fun i => by
    rw [oh]; have := i.1.S.lo _ i.1.hz; have q := i.1.S.hi _ i.1.hz
    rw [abs_of_nonneg ((div_nonneg i.1.h0.le hC0.le).trans this)]; exact q
  have hu0 : ∀ i : α, (1 - i.1.q) ≠ 0 := fun i => by have := q1 i; exact ne_of_gt (show 0 < 1 - q i by linarith)
  have hq0 : ∀ i : α, i.1.q ≠ 0 := fun i => (qp i).ne'
  have H0 : ∀ i, 0 ≤ H i := fun i => i.1.Hm.1
  have H11 : ∀ i, H i ≤ 1 := fun i => i.1.Hm.2
  have HO1 : H =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [abs_of_nonneg (H0 i)]; simpa using H11 i
  have kap0 : ∀ i, 1 / 2 ≤ κ i := fun i => by
    have g := (G0 i.1.toCf i.1.H i.1.Hm).1
    have g1 := (abs_le.1 g).1
    have g2 : |(1 / 2 + H i) * F0 i| ≤ 3 / 2 * (C * h i) := by
      have := i.1.S.lo _ i.1.hz; have q := i.1.S.hi _ i.1.hz
      have p0 : 0 ≤ F0 i := (div_nonneg i.1.h0.le hC0.le).trans this
      rw [abs_mul, abs_of_nonneg p0, abs_of_nonneg (by have := H0 i; positivity)]
      exact mul_le_mul (by linarith [H11 i]) q p0 (by norm_num)
    have g3 := (abs_le.1 g2).1
    have g4 : 4 * (2 * C + K0) * e i ≤ 1 := i.2
    have g5 : C * h i ≤ C * e i := by gcongr; exact hle i
    have g6 : K0 * (e i * h i) ≤ K0 * (e i * 1) := by have := ep i; gcongr; exact h1 i
    have g7 : κ i - (1 + (1 / 2 + H i) * F0 i) ≥ -(K0 * (e i * h i)) := g1
    have := ep i
    nlinarith
  have eh1 : (fun i => e i * h i) =O[⊤] h := (heO.mul (isBigO_refl h ⊤)).congr_right fun i => one_mul _
  have ehe : (fun i => e i * h i) =O[⊤] fun i => e i * 1 := (isBigO_refl e ⊤).mul hO1
  have hOe1 : h =O[⊤] fun i => e i * 1 := hOe.congr_right fun i => (mul_one _).symm
  -- the value of `H`
  have A0 : (fun i => i.1.R - q i - q i * (1 + q i) / 2 * F0 i) =O[⊤] fun i => e i * h i := bO E fun i => by
    rw [abs_mul, oe, oh]; exact i.1.nA
  have KA : (fun i => i.1.R - (H i + (H i / 2 + H i ^ 2 / 2) * F0 i)) =O[⊤] fun i => e i * h i := bO K1 fun i => by
    rw [abs_mul, oe, oh, ← i.1.eq]; exact (G1 i.1.toCf i.1.H i.1.Hm).1
  have pq : (fun i => q i * (1 + q i) / 2) =O[⊤] fun _ => (1:ℝ) :=
    (((qO.mul (one.add qO)).congr_right (g₂ := fun _ => (1:ℝ)) fun i => mul_one _).const_mul_left (1 / 2)).congr_left fun i => by ring
  have pH : (fun i => H i / 2 + H i ^ 2 / 2) =O[⊤] fun _ => (1:ℝ) :=
    (((HO1.mul (one.add HO1)).congr_right (g₂ := fun _ => (1:ℝ)) fun i => mul_one _).const_mul_left (1 / 2)).congr_left fun i => by ring
  have Hq1 : (fun i => H i - q i) =O[⊤] h := by
    refine ((((A0.trans eh1).sub (KA.trans eh1)).add ((pq.mul F0O).congr_right fun i => one_mul _)).sub
      ((pH.mul F0O).congr_right fun i => one_mul _)).congr_left fun i => ?_
    ring
  have Hq2 : (fun i => H i - q i) =O[⊤] fun i => e i * h i := by
    have d1 : (fun i => (H i - q i) * (1 + q i + H i) / 2 * F0 i) =O[⊤] fun i => e i * h i := by
      have := (((Hq1.trans hOe).mul ((one.add qO).add HO1)).const_mul_left (1 / 2)).mul F0O
      exact (this.congr_left fun i => by ring).congr_right fun i => by ring
    refine ((A0.sub KA).sub d1).congr_left fun i => ?_
    ring
  have HN : Nr e H q (fun _ => 1) := ⟨Hq2.trans ehe, qO⟩
  have qN : Nr e q q (fun _ => 1) := Nr.refl qO
  have AN : Nr e (fun i => i.1.R) q (fun _ => 1) := by
    refine ⟨((A0.trans ehe).add (((pq.mul F0O).congr_right (g₂ := h) fun i => one_mul _).trans hOe1)).congr_left fun i => ?_, qO⟩
    ring
  have cc : ∀ r : ℝ, Nr e (fun _ => r) (fun _ => r) (fun _ => 1) := fun r => Nr.refl (bO |r| fun i => by simp)
  -- the coefficients
  have A1N : Nr e (fun i => i.1.R1) (fun i => -((a i * q i + b i) * u i)) U := by
    refine ⟨bO E fun i => ?_, ?_⟩
    · rw [abs_mul, oe, oU]; refine le_trans (le_of_eq ?_) i.1.nA1; congr 1
      show i.1.R1 - -((i.1.α * i.1.q + i.1.β) * (1 - i.1.q)⁻¹) = _; rw [div_eq_mul_inv]; ring
    · exact ((((aO.mul qO).congr_right fun i => mul_one _).add bO_).mul uO).neg_left.congr_right fun i => mul_one _
  have A2N : Nr e (fun i => i.1.R2) (fun i => 2 * b i * (a i + b i) * u i ^ 2) (fun i => U i ^ 2) := by
    refine ⟨bO E fun i => ?_, ?_⟩
    · rw [abs_mul, oe, oU2, ← U2]; refine le_trans (le_of_eq ?_) i.1.nA2; congr 1
      show i.1.R2 - 2 * i.1.β * (i.1.α + i.1.β) * (1 - i.1.q)⁻¹ ^ 2 = _; rw [div_eq_mul_inv, inv_pow]
    · exact ((((bO_.const_mul_left 2).mul (aO.add bO_))).mul (uO.pow 2)).congr_right fun i => by ring
  have F1N : Nr e F1 (fun i => -((a i + b i) * (y i * u i))) U := by
    refine ⟨bO E fun i => ?_, ?_⟩
    · rw [abs_mul, oe, oU]; refine le_trans (le_of_eq ?_) i.1.nF1; congr 1
      show F1 i - -((i.1.α + i.1.β) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹)) = _; rw [div_eq_mul_inv, mul_inv]; ring
    · exact ((aO.add bO_).mul (yO.mul uO)).neg_left.congr_right fun i => by ring
  have F2N : Nr e F2 (fun i => (1 - 2 * q i) * (a i ^ 2 - b i ^ 2) * (y i * u i) ^ 2) (fun i => U i ^ 2) := by
    refine ⟨bO E fun i => ?_, ?_⟩
    · rw [abs_mul, oe, oU2, ← U2]; refine le_trans (le_of_eq ?_) i.1.nF2; congr 1
      show F2 i - (1 - 2 * i.1.q) * (i.1.α ^ 2 - i.1.β ^ 2) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹) ^ 2 = _
      rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    · exact (((one.sub (qO.const_mul_left 2)).mul ((aO.pow 2).sub (bO_.pow 2))).mul ((yO.mul uO).pow 2)).congr_right fun i => by ring
  -- the kernel
  have U0 : ∀ i, U i ≠ 0 := fun i => (Up i).ne'
  have κN : Nr e κ (fun _ => 1) (fun _ => 1) := by
    have b1 : (fun i => κ i - (1 + (1 / 2 + H i) * F0 i)) =O[⊤] fun i => e i * h i := bO K0 fun i => by
      rw [abs_mul, oe, oh]; exact (G0 i.1.toCf i.1.H i.1.Hm).1
    have b2 : (fun i => (1 / 2 + H i) * F0 i) =O[⊤] h :=
      (((((cc (1 / 2)).2).add HO1)).mul F0O).congr_right fun i => one_mul _
    exact ⟨((b1.trans ehe).add (b2.trans hOe1)).congr_left fun i => by ring, one⟩
  have κI : Nr e (fun i => (κ i)⁻¹) (fun _ => 1) (fun _ => 1) :=
    (κN.inv heO (c := 1 / 2) (by norm_num) (fun i => by
      rw [abs_one, mul_one, abs_of_pos (lt_of_lt_of_le (by norm_num) (kap0 i))]; exact kap0 i)
      (fun i => by norm_num) (fun i => one_ne_zero)).congr (fun _ => rfl) (fun _ => inv_one) (fun _ => inv_one)
  have kxO : kx =O[⊤] fun i => e i * 1 := (bO K0 fun i => by
    rw [oh]; exact (G0 i.1.toCf i.1.H i.1.Hm).2.1 : kx =O[⊤] h).trans hOe1
  have kzN : Nr e kz (fun i => (1 / 2 + q i) * -((a i + b i) * (y i * u i))) U := by
    have m := (((cc (1 / 2)).add HN).mul heO F1N).congr (t := U) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _)
    refine ⟨((bO K0 fun i => ?_ : (fun i => kz i - (1 / 2 + H i) * F1 i) =O[⊤] fun i => e i * U i).add m.1).congr_left
      fun i => by ring, m.2⟩
    rw [abs_mul, oe, oU]; exact (G0 i.1.toCf i.1.H i.1.Hm).2.2.1
  have pN : Nr e (fun i => H i / 2 + H i ^ 2 / 2) (fun i => q i / 2 + q i ^ 2 / 2) (fun _ => 1) :=
    (((cc (1 / 2)).mul heO (HN.mul heO ((cc 1).add HN)))).congr (fun i => by ring) (fun i => by ring) (fun i => by ring)
  have k0N : Nr e k0 (fun i => (q i / 2 + q i ^ 2 / 2) * -((a i + b i) * (y i * u i))) U := by
    have m := (pN.mul heO F1N).congr (t := U) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _)
    refine ⟨((bO K1 fun i => ?_ : (fun i => k0 i - (H i / 2 + H i ^ 2 / 2) * F1 i) =O[⊤] fun i => e i * U i).add m.1).congr_left
      fun i => by ring, m.2⟩
    rw [abs_mul, oe, oU]; exact (G1 i.1.toCf i.1.H i.1.Hm).2.1
  have p3N : Nr e (fun i => H i ^ 3 / 3 + H i ^ 2 / 2 + H i / 6) (fun i => q i ^ 3 / 3 + q i ^ 2 / 2 + q i / 6) (fun _ => 1) :=
    (HN.mul heO (((((cc (1 / 3)).mul heO (HN.mul heO HN)).congr (t := fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)).add
      (((cc (1 / 2)).mul heO HN).congr (t := fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun i => by ring))).add (cc (1 / 6)))).congr
      (fun i => by ring) (fun i => by ring) (fun i => by ring)
  have k1N : Nr e k1 (fun i => (q i ^ 3 / 3 + q i ^ 2 / 2 + q i / 6) * (-((a i + b i) * (y i * u i))) ^ 2
      + (q i / 2 + q i ^ 2 / 2) * ((1 - 2 * q i) * (a i ^ 2 - b i ^ 2) * (y i * u i) ^ 2)) (fun i => U i ^ 2) := by
    have m1 := (p3N.mul heO (F1N.mul heO F1N)).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    have m2 := (pN.mul heO F2N).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _)
    have m := m1.add m2
    refine ⟨((bO K1 fun i => ?_ : (fun i => k1 i - ((H i ^ 3 / 3 + H i ^ 2 / 2 + H i / 6) * F1 i ^ 2
      + (H i / 2 + H i ^ 2 / 2) * F2 i)) =O[⊤] fun i => e i * U i ^ 2).add m.1).congr_left fun i => by ring,
      m.2.congr_left fun i => by ring⟩
    rw [abs_mul, oe, oU2, ← U2]; exact (G1 i.1.toCf i.1.H i.1.Hm).2.2
  -- first derivative
  have κ0 : ∀ i, κ i ≠ 0 := fun i => (lt_of_lt_of_le (by norm_num) (kap0 i)).ne'
  have ex1 : ∀ i, X1 i = (i.1.R1 - k0 i) * (κ i)⁻¹ := fun i => by
    have e2 : k0 i = κ i - pf i.1.t i.1.W i.1.Φ i.1.z - F0 i * i.1.R := by
      show κ i - _ - _ * KK i.1.t i.1.W i.1.z i.1.H = _; rw [i.1.eq]
    have e3 : X1 i = (i.1.R1 + pf i.1.t i.1.W i.1.Φ i.1.z + F0 i * i.1.R) / κ i - 1 := rfl
    rw [e2, e3]; have := κ0 i; field_simp; ring
  have X1N : Nr e X1 (fun i => (a i - b i) / 2) U := by
    refine ((A1N.sub k0N).mul heO κI).congr (fun i => (ex1 i).symm) (fun i => ?_) (fun i => mul_one _)
    show (-((i.1.α * i.1.q + i.1.β) * (1 - i.1.q)⁻¹) - (i.1.q / 2 + i.1.q ^ 2 / 2) *
      -((i.1.α + i.1.β) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹))) * 1 = (i.1.α - i.1.β) / 2
    have := hu0 i; have := hq0 i; field_simp; ring
  -- second derivative
  have ex2 : ∀ i, X2 i = (i.1.R2 - kx i * X1 i ^ 2 - 2 * kz i * X1 i - k1 i) * (κ i)⁻¹ := fun i => by
    have e2 : k0 i = κ i - pf i.1.t i.1.W i.1.Φ i.1.z - F0 i * i.1.R := by
      show κ i - _ - _ * KK i.1.t i.1.W i.1.z i.1.H = _; rw [i.1.eq]
    have e3 : k1 i = kz i - pf1 i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z - F1 i * i.1.R - F0 i * k0 i := by
      show kz i - _ - _ * KK i.1.t i.1.W i.1.z i.1.H - _ = _; rw [i.1.eq]
    have e4 : kz i = kx i - F0 i * κ i := by
      show (_ + _ * (_ - _)) * _ = (_ + _) * _ - _ * (_ * _); ring
    have e5 : X2 i = (i.1.R2 + pf1 i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z + F1 i * i.1.R + F0 i * i.1.R1
      - (1 + X1 i) * ((1 + X1 i) * kx i - F0 i * κ i)) / κ i := rfl
    have e6 : X1 i * κ i = i.1.R1 - k0 i := by rw [ex1 i, mul_assoc, inv_mul_cancel₀ (κ0 i), mul_one]
    rw [e5, div_eq_mul_inv]; congr 1
    rw [e3, e4]
    linear_combination -F0 i * e6
  have X2N : Nr e X2 (fun i => -((1 - 2 * q i) * (a i + b i) ^ 2 * (y i * u i) / 6)) (fun i => U i ^ 2) := by
    have z1 : Nr e (fun i => kx i * X1 i ^ 2) (fun _ => 0) (fun i => U i ^ 2) := by
      refine ⟨?_, bO 0 fun i => by simp⟩
      exact ((kxO.mul ((X1N.big heO).pow 2)).congr_right (g₂ := fun i => e i * U i ^ 2) fun i => by ring).congr_left fun i => by ring
    have z2 := (((cc 2).mul heO kzN).mul heO X1N).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    refine ((((A2N.sub z1).sub z2).sub k1N).mul heO κI).congr (fun i => (ex2 i).symm) (fun i => ?_) (fun i => mul_one _)
    show (2 * i.1.β * (i.1.α + i.1.β) * (1 - i.1.q)⁻¹ ^ 2 - 0 - 2 * ((1 / 2 + i.1.q) * -((i.1.α + i.1.β) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹)))
      * ((i.1.α - i.1.β) / 2) - ((i.1.q ^ 3 / 3 + i.1.q ^ 2 / 2 + i.1.q / 6) * (-((i.1.α + i.1.β) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹))) ^ 2
      + (i.1.q / 2 + i.1.q ^ 2 / 2) * ((1 - 2 * i.1.q) * (i.1.α ^ 2 - i.1.β ^ 2) * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹) ^ 2))) * 1
      = -((1 - 2 * i.1.q) * (i.1.α + i.1.β) ^ 2 * ((i.1.q)⁻¹ * (1 - i.1.q)⁻¹) / 6)
    have := hu0 i; have := hq0 i; field_simp; ring
  obtain ⟨M1, m1, T1⟩ := bO' Hq2
  obtain ⟨M2, m2, T2⟩ := bO' X1N.1
  obtain ⟨M3, m3, T3⟩ := bO' X2N.1
  refine ⟨4 * (2 * C + K0) + M1 + M2 + M3, by linarith, fun s hs => ?_⟩
  have a1 : 0 < s.e := s.e0
  have a2 := s.h0
  have a3 : 0 < 1 / s.w := one_div_pos.2 s.w0
  let i : α := ⟨s, le_trans (by gcongr; linarith) hs⟩
  have g1 := T1 i; have g2 := T2 i; have g3 := T3 i
  rw [abs_of_pos (mul_pos (ep i) (hp i))] at g1
  rw [abs_of_pos (mul_pos (ep i) (Up i))] at g2
  rw [abs_of_pos (mul_pos (ep i) (pow_pos (Up i) 2)), ← U2] at g3
  refine ⟨kap0 i, g1.trans ?_, g2.trans ?_, ?_⟩
  · show M1 * (s.e * s.h) ≤ _; gcongr; linarith
  · show M2 * (s.e * (1 / s.w)) ≤ _; gcongr; linarith
  · refine le_trans (le_of_eq ?_) (g3.trans (?_ : M3 * (s.e * (1 / s.w ^ 2)) ≤ _))
    · congr 1
      show _ = s.H2 - -((1 - 2 * s.q) * (s.α + s.β) ^ 2 * ((s.q)⁻¹ * (1 - s.q)⁻¹) / 6)
      have := hu0 i; have := hq0 i
      have h1 : s.q ≠ 0 := hq0 i
      have h2 : 1 - s.q ≠ 0 := hu0 i
      field_simp; ring
    · gcongr; linarith

end Sol
end Corner
