module

public import FixedProof.Corner.CalcTwoB

@[expose] public section

/-! `H` for a raised `D`. All errors are relative to `Δ / N`. -/
open Finset
namespace Corner

/-- difference of two tails -/
theorem Tw.om_diff {C : ℝ} (c : Tw C) : |om c.V c.z (c.t + 1) - om c.W c.z (c.t + 1)| ≤ (c.w⁻¹) ^ 100 * ((c.t + 1) * c.δ₁) := by
  have hz := c.z0
  have l1 := c.S.mem_l hz (le_refl (c.t + 1)); have l2 := c.S.mem_z hz
  have t0 : (0:ℝ) ≤ c.t := Nat.cast_nonneg _
  have o1 := c.S.om_tail hz; have o2 := c.T.om_tail hz
  have key := c.S.mvt (f := fun u => Real.log (c.V u) - Real.log (c.W u)) (f' := fun u => c.Ψ u - c.Φ u) (K := c.δ₁)
    (fun u hu => (c.T.dlog hu).fun_sub (c.S.dlog hu)) l1 l2 (fun u hu => c.d1 u ⟨by linarith [l1.1, hu.1], by linarith [l2.2, hu.2]⟩)
    (by push_cast; linarith)
  have e1 := c.S.om_eq hz (le_refl (c.t + 1)); have e2 := c.T.om_eq hz (le_refl (c.t + 1))
  rw [e1] at o1 ⊢
  rw [e2] at o2 ⊢
  set u := -(Real.log (c.V c.z) - Real.log (c.V (c.z - (c.t + 1 : ℕ))))
  set v := -(Real.log (c.W c.z) - Real.log (c.W (c.z - (c.t + 1 : ℕ))))
  have huv : |u - v| ≤ (c.t + 1) * c.δ₁ := by
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq (by push_cast; ring)))
    rw [← abs_neg]; congr 1; simp only [u, v]; ring
  have ex : ∀ a b : ℝ, a ≤ b → Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := fun a b hab => by
    have := Real.add_one_le_exp (a - b)
    have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos b]
  have p0 : 0 ≤ (c.t + 1) * c.δ₁ := (abs_nonneg _).trans huv
  rcases le_total u v with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h))]
    refine (ex u v h).trans (mul_le_mul o1 ?_ (by linarith) (by have := c.S.w0; positivity))
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at huv; exact huv
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h))]
    refine (ex v u h).trans (mul_le_mul o2 ?_ (by linarith) (by have := c.S.w0; positivity))
    rw [abs_of_nonneg (by linarith)] at huv; exact huv

set_option maxHeartbeats 1000000 in
/-- **raising `D`** -/
theorem H_raise (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (P : Dat r) (s : ℕ) (D Δ : ℝ), WF K P (s + 1) D → WF K P (s + 1) (D + Δ) →
    0 ≤ Δ → Δ ≤ 3 * P.et * P.t → E * P.et ≤ 1 → ∀ z, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t →
    |P.H s (D + Δ) z - P.H s D z - Δ / (P.n - (s + 1) : ℕ) / 2| ≤ E * (P.et * (Δ / (P.n - (s + 1) : ℕ))) := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  obtain ⟨E1, hE1, H1⟩ := H_near r K hK
  obtain ⟨C, hC, H2⟩ := shift_D q0 q3
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C * (K + 12 * r + 1) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have BC : C ≤ B := by rw [hB]; exact le_mul_of_one_le_right C0.le (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1000 + 2 * r + 2 * B := ⟨_, rfl⟩
  have A1 : 1000 ≤ A := by rw [hA]; linarith
  obtain ⟨E2, hE2, H3⟩ := two_core K E1 (10 * A) hK hE1 (by linarith)
  have AE : 0 < A * E1 := by positivity
  have KE : 0 < E2 * K := by positivity
  have Ar : 0 < 12 * r * A := by positivity
  refine ⟨E2 * K + E1 + 12 * r * A, by linarith, fun P s D Δ wf wf' hΔ hΔ1 hE z hz => ?_⟩
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he; have iw := sm.iw1; have h1 := sm.h1; have e2 := sm.e2
  have U0 : 0 < 1 / P.w := by positivity
  have g1 : E1 * P.et ≤ 1 := by nlinarith
  have g2 : E2 * (K * P.et) ≤ 1 := by nlinarith
  have g3 : 12 * r * A * P.et ≤ 1 := by nlinarith
  have hf := H1 P s D wf g1 z hz
  have hf' := H1 P s (D + Δ) wf' g1 z hz
  have eb := wf.eb
  let c : Hc r K := ⟨P, s, D, z, wf, hz.trans (by linarith)⟩
  let c' : Hc r K := ⟨P, s, D + Δ, z, wf', hz.trans (by linarith)⟩
  have N2 := wf.N2
  have v2r : 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 2 * r := by
    have : 1 / 2 ≤ 1 - 1 / (r:ℝ) := by linarith
    calc 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 1 / (1 / (r:ℝ) * (1 / 2)) := by gcongr
      _ = _ := by field_simp
  have v0 : 0 < 1 / (r:ℝ) * (1 - 1 / r) := mul_pos q0 (by linarith)
  have iN : 1 / ((P.n - (s + 1) : ℕ) : ℝ) ≤ 2 * (1 / P.w) := c.iN
  have N0 : 0 < ((P.n - (s + 1) : ℕ) : ℝ) := c.N0
  have Ns : (P.n:ℝ) - s = ((P.n - (s + 1) : ℕ) : ℝ) + 1 := c.Ns
  have wide := wf.wide; have wide' := wf'.wide
  set Nn : ℕ := P.n - (s + 1) with hNn
  set N' : ℝ := (Nn : ℝ) with hN'
  have iN00 : 0 < 1 / N' := by positivity
  set θ := Δ / N' with hθ
  have θe : θ = Δ * (1 / N') := div_eq_mul_one_div _ _
  have θ0 : 0 ≤ θ := by positivity
  have tU : P.t * (1 / P.w) ≤ 2 * r * P.h := by rw [mul_one_div, div_le_iff₀ w0]; linarith [wf.thi]
  have ΔN : Δ * (1 / N') ≤ 12 * r * (P.et * P.h) := by
    calc _ ≤ 3 * P.et * P.t * (2 * (1 / P.w)) := by gcongr
      _ = 6 * P.et * (P.t * (1 / P.w)) := by ring
      _ ≤ 6 * P.et * (2 * r * P.h) := by gcongr
      _ = _ := by ring
  have iNe : 1 / N' ≤ P.et * P.h := iN.trans (by
    calc 2 * (1 / P.w) ≤ 2 * (P.et * P.h ^ 2) := by gcongr; exact sm.iw
      _ = P.et * P.h * (2 * P.h) := by ring
      _ ≤ P.et * P.h * 1 := by gcongr; linarith
      _ = _ := mul_one _)
  have w6' : 6 ≤ 1 / (r:ℝ) * (2 * N') := le_trans sm.w6 (by gcongr; linarith)
  have dF : ∀ y ∈ Set.Ioo (P.x (s + 1) - 3 * P.t) (P.x (s + 1) + P.t / (16 * r)),
      |f0 (s + 1) Nn (D + Δ) y - f0 (s + 1) Nn D y - Δ * (1 / N') / (1 / r * (1 - 1 / r))| ≤ B * (P.h * θ) ∧
      |f1 (s + 1) Nn (D + Δ) y - f1 (s + 1) Nn D y| ≤ C * θ * (1 / N') := fun y hy => by
    obtain ⟨-, -, w2⟩ := wide y hy
    obtain ⟨-, -, w3⟩ := wide' y hy
    have i2 : 1 / (2 * N') = 1 / 2 * (1 / N') := by field_simp
    obtain ⟨a, b⟩ := H2 (K * P.h) D Δ y (2 * N') (s + 1) Nn sm.Kh w6' (by linarith) hΔ w2 w3
    rw [i2] at a b
    have hhh : 1 / N' ≤ P.h := iNe.trans (mul_le_of_le_one_left h0.le (by linarith))
    constructor
    · refine a.trans ?_
      have x1 : (Δ + 1) * (1 / 2 * (1 / N')) ≤ (12 * r + 1) * P.h := by
        have : 12 * r * (P.et * P.h) ≤ 12 * r * (1 * P.h) := by gcongr; linarith
        nlinarith
      calc _ ≤ C * (Δ * (1 * (1 / N'))) * (K * P.h + (12 * r + 1) * P.h) := by gcongr; norm_num
        _ = _ := by rw [hB, θe]; ring
    · refine b.trans ?_
      calc _ ≤ C * (Δ * (1 * (1 / N'))) * (1 * (1 / N')) := by gcongr <;> norm_num
        _ = _ := by rw [θe]; ring
  have hθθ : P.h * θ ≤ P.et * θ := by gcongr
  have hθ1 : P.h * θ ≤ θ := mul_le_of_le_one_left θ0 (by linarith)
  let T : Tw K :=
    { c.cf with
      V := P.W (s + 1) (D + Δ)
      Ψ := f0 (s + 1) Nn (D + Δ)
      Ψ1 := f1 (s + 1) Nn (D + Δ)
      Ψ2 := f2 (s + 1) Nn (D + Δ)
      Ψ3 := f3 (s + 1) Nn (D + Δ)
      δ₁ := A * θ
      δ₂ := C * θ * (1 / N')
      T := wf'.S
      tw := wf.tw
      dh := by
        show A * θ ≤ P.h
        rw [θe]
        calc _ ≤ A * (12 * r * (P.et * P.h)) := by gcongr
          _ = 12 * r * A * P.et * P.h := by ring
          _ ≤ 1 * P.h := by gcongr
          _ = _ := one_mul _
      d1 := fun y hy => by
        have h := (dF y hy).1
        have m0 : 0 ≤ Δ * (1 / N') / (1 / r * (1 - 1 / r)) := by positivity
        have m : Δ * (1 / N') / (1 / r * (1 - 1 / r)) ≤ 2 * r * θ := by
          rw [div_eq_mul_one_div, ← θe, mul_comm]; gcongr
        have h2 : B * (P.h * θ) ≤ B * θ := by gcongr
        have h3 : A * θ = 1000 * θ + 2 * r * θ + 2 * (B * θ) := by rw [hA]; ring
        have h4 : 0 ≤ B * θ := by positivity
        have h := abs_le.1 h
        show |f0 (s + 1) Nn (D + Δ) y - f0 (s + 1) Nn D y| ≤ A * θ
        rw [h3, abs_le]; constructor <;> linarith [h.1, h.2]
      d2 := fun y hy => (dF y hy).2 }
  obtain ⟨va, vb⟩ := wf.va z (hz.trans (by linarith))
  obtain ⟨-, vb'⟩ := wf'.va z (hz.trans (by linarith))
  have Keh : K * (P.et * P.h) ≤ P.h := by
    calc _ = K * P.et * P.h := by ring
      _ ≤ 1 * P.h := by gcongr; exact sm.Ke
      _ = _ := one_mul _
  have va := abs_le.1 (va.trans Keh); have vb := abs_le.1 (vb.trans Keh); have vb' := abs_le.1 (vb'.trans Keh)
  rw [← hNn, ← hN'] at vb vb'
  set M : ℝ := ((s + 1 : ℕ) : ℝ) with hM
  set a := z / M with ha
  set bh := (D - z) / N' with hbh
  set bh' := (D + Δ - z) / N' with hbh'
  set b := (D - z) / (N' + 1) with hb
  set b' := (D + Δ - z) / (N' + 1) with hb'
  have iN1 : 1 / (N' + 1) ≤ 1 / N' := one_div_le_one_div_of_le N0 (by linarith)
  have iN10 : 0 < 1 / (N' + 1) := by positivity
  have hhh : 1 / N' ≤ P.h := iNe.trans (mul_le_of_le_one_left h0.le (by linarith))
  have gen : ∀ u : ℝ, 0 ≤ u / N' ∧ u / N' ≤ 1 → |u / N' - (1 / r + P.h)| ≤ P.h → |u / (N' + 1) - 1 / r| ≤ 3 * P.h := fun u hu hu2 => by
    have e : u / (N' + 1) = u / N' - u / N' * (1 / (N' + 1)) := by field_simp; ring
    have d1 : u / N' * (1 / (N' + 1)) ≤ P.h := (mul_le_of_le_one_left iN10.le hu.2).trans (iN1.trans hhh)
    have d2 : 0 ≤ u / N' * (1 / (N' + 1)) := mul_nonneg hu.1 iN10.le
    have := abs_le.1 hu2
    rw [e, abs_le]; constructor <;> linarith
  have gb := gen (D - z) ⟨by linarith, by linarith⟩ (abs_le.2 vb)
  have gb' := gen (D + Δ - z) ⟨by linarith, by linarith⟩ (abs_le.2 vb')
  rw [← hb] at gb; rw [← hb'] at gb'
  have ga : |a - 1 / r| ≤ 3 * P.h := by rw [abs_le]; constructor <;> linarith
  have ey : b' - b = θ - θ * (1 / (N' + 1)) := by rw [hb', hb, hθ]; field_simp; ring
  have ey0 : 0 ≤ b' - b := by rw [hb', hb, ← sub_div]; apply div_nonneg <;> linarith
  have eys : θ * (1 / (N' + 1)) ≤ P.et * θ := by
    rw [mul_comm]; gcongr
    exact iN1.trans (iNe.trans (mul_le_of_le_one_right e0.le (by linarith)))
  have eys0 : 0 ≤ θ * (1 / (N' + 1)) := by positivity
  have yb : |b' - b| ≤ θ := by rw [abs_of_nonneg ey0, ey]; linarith
  have rt := ro_two q0 q3 (by linarith) ga gb gb' (a' := a)
  rw [sub_self, abs_zero, zero_add, neg_zero, zero_mul, zero_add] at rt
  have rt := rt.trans (show _ ≤ 36 * (P.et * θ) by
    calc 12 * (3 * P.h) * |b' - b| ≤ 12 * (3 * P.et) * θ := by gcongr
      _ = _ := by ring)
  -- the tails
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have t1 : (1:ℝ) ≤ P.t := by have := P.t3; exact_mod_cast (by omega : 1 ≤ P.t)
  have h1' : z - (P.t + 2) ≤ z - (P.t + 1 : ℕ) := by push_cast; linarith
  have h2' : z - (P.t + 1 : ℕ) ≤ z + 2 := by push_cast; linarith
  obtain ⟨b1, b2⟩ := c.bb h1' h2'
  have b3 := c.ob h1' h2'
  have b3' := c'.ob h1' h2'
  have od := T.om_diff
  have o1 := c'.wf.S.om_tail c'.cf.z0; have o2 := c'.wf.S.om_pos c'.cf.z0 (le_refl (P.t + 1))
  have o1 : om (P.W (s + 1) (D + Δ)) z (P.t + 1) ≤ (P.w⁻¹) ^ 100 := o1
  have o2 : 0 < om (P.W (s + 1) (D + Δ)) z (P.t + 1) := o2
  have od : |om (P.W (s + 1) (D + Δ)) z (P.t + 1) - om (P.W (s + 1) D) z (P.t + 1)| ≤ (P.w⁻¹) ^ 100 * ((P.t + 1) * (A * θ)) := od
  have eD : P.R0 s (D + Δ) z - P.R0 s D z = ((1 - a) * b' / (1 - b') - (1 - a) * b / (1 - b))
      - (ro (P.al s) (P.be s) (D + Δ) (z - (P.t + 1 : ℕ)) - ro (P.al s) (P.be s) D (z - (P.t + 1 : ℕ))) * om (P.W (s + 1) (D + Δ)) z (P.t + 1)
      - ro (P.al s) (P.be s) D (z - (P.t + 1 : ℕ)) * (om (P.W (s + 1) (D + Δ)) z (P.t + 1) - om (P.W (s + 1) D) z (P.t + 1)) := by
    have r1 : ro (P.al s) (P.be s) D z = (1 - a) * b / (1 - b) := by rw [ro, Dat.al, Dat.be, Ns, ← hM, ha, hb]; ring_nf
    have r2 : ro (P.al s) (P.be s) (D + Δ) z = (1 - a) * b' / (1 - b') := by rw [ro, Dat.al, Dat.be, Ns, ← hM, ha, hb']; ring_nf
    rw [← r1, ← r2, Dat.R0, Dat.R0, Rs, Rs]; ring
  set z' := z - (P.t + 1 : ℕ) with hz'
  have b1 : |P.be s * (D - z')| ≤ 1 / 2 := b1
  have b2 : |1 - P.al s * z'| ≤ 2 := b2
  have b3 : 1 / 2 ≤ 1 - P.be s * (D - z') := b3
  have b3' : 1 / 2 ≤ 1 - P.be s * (D + Δ - z') := b3'
  have p3 : 0 < 1 - P.be s * (D - z') := by linarith
  have p3' : 0 < 1 - P.be s * (D + Δ - z') := by linarith
  have be0 : 0 < P.be s := c.be0
  have beN : P.be s ≤ 1 / N' := by rw [Dat.be, Ns]; exact iN1
  have q1 : |ro (P.al s) (P.be s) D z'| ≤ 2 := by
    rw [ro, abs_div, abs_mul, abs_of_pos p3, div_le_iff₀ p3]
    exact (mul_le_mul b2 b1 (abs_nonneg _) (by norm_num)).trans (by linarith)
  have q2 : |ro (P.al s) (P.be s) (D + Δ) z' - ro (P.al s) (P.be s) D z'| ≤ 8 * θ := by
    have e : ro (P.al s) (P.be s) (D + Δ) z' - ro (P.al s) (P.be s) D z'
        = (1 - P.al s * z') * (P.be s * Δ) / ((1 - P.be s * (D + Δ - z')) * (1 - P.be s * (D - z'))) := by
      rw [ro, ro]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.be s * Δ), abs_of_pos (mul_pos p3' p3), div_le_iff₀ (mul_pos p3' p3)]
    have f1 : 1 / 2 * (1 / 2) ≤ (1 - P.be s * (D + Δ - z')) * (1 - P.be s * (D - z')) := mul_le_mul b3' b3 (by norm_num) p3'.le
    have f2 : P.be s * Δ ≤ θ := by rw [θe, mul_comm]; gcongr
    calc _ ≤ 2 * θ := by gcongr
      _ = 8 * θ * (1 / 2 * (1 / 2)) := by ring
      _ ≤ _ := by gcongr
  have w100 : (P.w⁻¹) ^ 100 ≤ P.et * (1 / P.w) := by
    have u1 : 1 / P.w ≤ 1 := by rw [div_le_one w0]; exact sm.w1
    calc (P.w⁻¹) ^ 100 = (1 / P.w) ^ 100 := by rw [one_div]
      _ ≤ (1 / P.w) ^ 2 := pow_le_pow_of_le_one U0.le u1 (by norm_num)
      _ = 1 / P.w * (1 / P.w) := sq _
      _ ≤ P.et * (1 / P.w) := by gcongr; exact iw.trans (mul_le_of_le_one_right e0.le (by linarith))
  have w100' : (P.w⁻¹) ^ 100 ≤ P.et := w100.trans (mul_le_of_le_one_right e0.le (by rw [div_le_one w0]; exact sm.w1))
  have T1 : |(ro (P.al s) (P.be s) (D + Δ) z' - ro (P.al s) (P.be s) D z') * om (P.W (s + 1) (D + Δ)) z (P.t + 1)| ≤ 8 * (P.et * θ) := by
    rw [abs_mul, abs_of_pos o2]
    calc _ ≤ 8 * θ * P.et := by gcongr; exact o1.trans w100'
      _ = _ := by ring
  have T2 : |ro (P.al s) (P.be s) D z' * (om (P.W (s + 1) (D + Δ)) z (P.t + 1) - om (P.W (s + 1) D) z (P.t + 1))| ≤ 4 * A * (P.et * θ) := by
    rw [abs_mul]
    calc _ ≤ 2 * (P.et * (1 / P.w) * ((P.t + 1) * (A * θ))) := by
          gcongr
          refine od.trans ?_
          gcongr
      _ = 2 * A * (P.et * θ) * ((P.t + 1) * (1 / P.w)) := by ring
      _ ≤ 2 * A * (P.et * θ) * 2 := by
          gcongr; rw [mul_one_div, div_le_iff₀ w0]; linarith [wf.tw]
      _ = _ := by ring
  have eθ0 : 0 ≤ P.et * θ := by positivity
  have up : ∀ {X : ℝ}, X ≤ 10 * A * (P.et * θ) → X ≤ 10 * A * (K * P.et * θ) := fun hX => hX.trans (by
    have : P.et * θ ≤ K * (P.et * θ) := le_mul_of_one_le_left eθ0 hK
    rw [mul_assoc K]; gcongr)
  have A10 : 1 ≤ 10 * A := by linarith
  have Aθ : 1000 * (P.et * θ) ≤ A * (P.et * θ) := mul_le_mul_of_nonneg_right (by linarith) eθ0
  have res := H3 T (1 / r) (P.H s D z) (P.H s (D + Δ) z) θ 0 θ g2 q0 q3 hf.mem hf'.mem (by
      refine hf.near.trans ?_
      show E1 * (P.et * P.h) ≤ E1 * (K * P.et)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc P.et * P.h ≤ 1 * P.et := by rw [mul_comm]; gcongr; linarith
        _ ≤ K * P.et := by gcongr) θ0
    (by rw [abs_zero]; positivity) (by rw [abs_of_nonneg θ0]; exact le_mul_of_one_le_left θ0 A10)
    (by show A * θ ≤ 10 * A * θ; gcongr; linarith) (by
      show C * θ * (1 / N') / P.h ≤ 10 * A * (K * P.et * θ)
      refine up ?_
      rw [div_le_iff₀ h0]
      calc _ ≤ C * θ * (P.et * P.h) := by gcongr
        _ = C * (P.et * θ) * P.h := by ring
        _ ≤ 10 * A * (P.et * θ) * P.h := by gcongr; linarith) (by
      show |KK P.t (P.W (s + 1) (D + Δ)) z (P.H s (D + Δ) z) - KK P.t (P.W (s + 1) D) z (P.H s D z) - _| ≤ 10 * A * (K * P.et * θ)
      refine up ?_
      rw [hf'.kk, hf.kk, eD]
      have T1 := abs_le.1 T1; have T2 := abs_le.1 T2; have rt := abs_le.1 rt
      have e5 : (b' - b) / (1 - 1 / r) = (-0 * (1 / r) + θ) / (1 - 1 / r) - θ * (1 / (N' + 1)) * (1 / (1 - 1 / r)) := by
        rw [ey]; ring
      have e6 : 0 ≤ θ * (1 / (N' + 1)) * (1 / (1 - 1 / r)) ∧ θ * (1 / (N' + 1)) * (1 / (1 - 1 / r)) ≤ 2 * (P.et * θ) := by
        have u0 : 0 < 1 - 1 / (r:ℝ) := by linarith
        have u1 : 1 / (1 - 1 / (r:ℝ)) ≤ 2 := by rw [div_le_iff₀ u0]; linarith
        refine ⟨by positivity, ?_⟩
        calc _ ≤ P.et * θ * 2 := by gcongr
          _ = _ := by ring
      rw [e5] at rt
      rw [abs_le]; constructor <;> linarith [T1.1, T1.2, T2.1, T2.2, rt.1, rt.2, e6.1, e6.2]) (by
      show |f0 (s + 1) Nn (D + Δ) z - f0 (s + 1) Nn D z - _| ≤ 10 * A * (K * P.et * θ)
      refine up ?_
      have h := (dF z (wf.S.mem_z c.cf.z0)).1
      rw [← θe] at h
      rw [sub_zero]
      refine h.trans ?_
      calc _ ≤ B * (P.et * θ) := by gcongr
        _ ≤ _ := by gcongr; rw [hA]; linarith)
  rw [zero_add] at res
  refine res.trans ?_
  show E2 * (K * P.et * θ) ≤ _
  calc _ = E2 * K * (P.et * θ) := by ring
    _ ≤ _ := by gcongr; linarith
end Corner
