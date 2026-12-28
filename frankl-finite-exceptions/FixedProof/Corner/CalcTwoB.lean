module

public import FixedProof.Corner.CalcTwo

@[expose] public section

/-! `H` at neighbouring widths and for a raised `D`: the leading terms. -/
open Finset
namespace Corner

/-- elementary consequences of `WF` used below -/
structure Sm {r : ℕ} (K : ℝ) (P : Dat r) : Prop where
  r3 : (3:ℝ) ≤ r
  h0 : 0 < P.h
  w0 : 0 < P.w
  e0 : 0 < P.et
  K0 : 1 ≤ K
  he : P.h ≤ P.et
  e1 : P.et ≤ 1 / (100 * r)
  e2 : P.et ≤ 1 / 300
  h1 : P.h ≤ 1 / 300
  Kh : K * P.h ≤ 1 / r / 100
  Ke : K * P.et ≤ 1
  iw : 1 / P.w ≤ P.et * P.h ^ 2
  iw1 : 1 / P.w ≤ P.et * P.h
  iw2 : 1 / P.w ≤ P.h / 300
  w6 : 6 ≤ 1 / r * P.w
  w1 : 1 ≤ P.w

theorem WF.sm {r : ℕ} {K : ℝ} {P : Dat r} {m : ℕ} {D : ℝ} (wf : WF K P m D) : Sm K P := by
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast P.r3
  have h0 := wf.S.h0; have w0 := wf.S.w0; have K1 := wf.S.C1; have e0 := wf.e0
  have K0 : 0 < K := by linarith
  have e1 : P.et ≤ 1 / (100 * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc P.et * (100 * r) ≤ P.et * K := by gcongr; exact wf.kr
      _ ≤ 1 := by linarith [wf.er2]
  have e2 : P.et ≤ 1 / 300 := e1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have he : P.h ≤ P.et := wf.h2.trans (by nlinarith)
  have h1 : P.h ≤ 1 / 300 := he.trans e2
  have iw1 : 1 / P.w ≤ P.et * P.h := wf.iw.trans (by gcongr; nlinarith)
  have iw2 : 1 / P.w ≤ P.h / 300 := iw1.trans (by nlinarith)
  refine ⟨r3, h0, w0, e0, K1, he, e1, e2, h1, ?_, wf.er2, wf.iw, iw1, iw2, ?_, wf.S.w1⟩
  · calc K * P.h ≤ K * P.et ^ 2 := by gcongr; exact wf.h2
      _ = K * P.et * P.et := by ring
      _ ≤ 1 * (1 / (100 * r)) := by gcongr; exact wf.er2
      _ = _ := by field_simp
  · have : 1 / P.w ≤ 1 / (100 * r) := iw1.trans ((mul_le_of_le_one_right e0.le (by linarith)).trans e1)
    have := (one_div_le_one_div w0 (by positivity)).1 this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- the recurrence coefficient up to a negligible tail -/
theorem Hc.R0_tail {r : ℕ} {K : ℝ} (c : Hc r K) : |c.P.R0 c.s c.D c.z - ro (c.P.al c.s) (c.P.be c.s) c.D c.z| ≤ 2 * (c.P.w⁻¹) ^ 100 := by
  have t0 : (0:ℝ) ≤ c.P.t := Nat.cast_nonneg _
  have h1 : c.z - (c.P.t + 2) ≤ c.z - (c.P.t + 1 : ℕ) := by push_cast; linarith
  have h2 : c.z - (c.P.t + 1 : ℕ) ≤ c.z + 2 := by push_cast; linarith
  obtain ⟨b1, b2⟩ := c.bb h1 h2
  have b3 := c.ob h1 h2
  have o1 : om (c.P.W (c.s + 1) c.D) c.z (c.P.t + 1) ≤ (c.P.w⁻¹) ^ 100 := c.wf.S.om_tail c.cf.z0
  have o2 : 0 < om (c.P.W (c.s + 1) c.D) c.z (c.P.t + 1) := c.wf.S.om_pos c.cf.z0 (le_refl (c.P.t + 1))
  have e : c.P.R0 c.s c.D c.z - ro (c.P.al c.s) (c.P.be c.s) c.D c.z
      = -(ro c.al c.be c.D (c.z - (c.P.t + 1 : ℕ)) * om (c.P.W (c.s + 1) c.D) c.z (c.P.t + 1)) := by
    have e : ∀ X Y : ℝ, X - Y - X = -Y := fun X Y => by ring
    rw [Dat.R0, Rs]; exact e _ _
  rw [e, abs_neg, abs_mul, abs_of_pos o2]
  refine mul_le_mul ?_ o1 o2.le (by norm_num)
  rw [ro, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - c.be * (c.D - (c.z - (c.P.t + 1 : ℕ)))), div_le_iff₀ (by linarith)]
  exact (mul_le_mul b2 b1 (abs_nonneg _) (by norm_num)).trans (by linarith)

section
variable {r : ℕ} {K : ℝ} {P : Dat r}

theorem x_succ (P : Dat r) (m : ℕ) : P.x (m + 1) = P.x m + 1 / r := by rw [Dat.x, Dat.x]; push_cast; ring

/-- the configuration with one label more, moved to the same place -/
theorem WF.S' {m : ℕ} {D : ℝ} (wf : WF K P (m + 1) D) : Sys K P.h P.w P.t (P.x m - 3 * P.t) (P.x m + P.t / (16 * r))
    (fun y => P.W (m + 1) D (y + 1 / r)) (fun y => f0 (m + 1) (P.n - (m + 1) : ℕ) D (y + 1 / r))
    (fun y => f1 (m + 1) (P.n - (m + 1) : ℕ) D (y + 1 / r)) (fun y => f2 (m + 1) (P.n - (m + 1) : ℕ) D (y + 1 / r))
    (fun y => f3 (m + 1) (P.n - (m + 1) : ℕ) D (y + 1 / r)) := by
  have h := wf.S.translate (1 / r)
  have e1 : P.x (m + 1) - 3 * P.t - 1 / r = P.x m - 3 * P.t := by rw [x_succ]; ring
  have e2 : P.x (m + 1) + P.t / (16 * r) - 1 / r = P.x m + P.t / (16 * r) := by rw [x_succ]; ring
  rwa [e1, e2] at h
end

set_option maxHeartbeats 1000000 in
/-- **one label more** -/
theorem H_step (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (P : Dat r) (s : ℕ) (D : ℝ), WF K P (s + 1) D → WF K P (s + 1 + 1) D →
    E * P.et ≤ 1 → ∀ z, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t →
    |P.H (s + 1) D (z + 1 / r) - P.H s D z
      - ((1 / r - z / (s + 1 : ℕ)) / (s + 1 + 1 : ℕ) + ((D - z) / (P.n - s) - 1 / r) / (P.n - (s + 1) : ℕ)) / 2| ≤ E * (P.et * (P.h / P.w)) := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  obtain ⟨E1, hE1, H1⟩ := H_near r K hK
  obtain ⟨C, hC, H2⟩ := shift_m q0 q3
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1000 + 16 * r + 8 * K * r + C * (K ^ 2 + 1) := ⟨_, rfl⟩
  have A0 : 0 < 8 * K * r := by positivity
  have A00 : 0 < C * (K ^ 2 + 1) := by positivity
  have A1 : 1000 ≤ A := by rw [hA]; linarith
  obtain ⟨E2, hE2, H3⟩ := two_core K E1 A hK hE1 (by linarith)
  have AE : 0 < A * E1 := by positivity
  have KE : 0 < E2 * K := by positivity
  refine ⟨E2 * K + E1 + A, by linarith, fun P s D wf wf' hE z hz => ?_⟩
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he; have iw := sm.iw1; have h1 := sm.h1; have e2 := sm.e2
  have U0 : 0 < 1 / P.w := by positivity
  have g1 : E1 * P.et ≤ 1 := by nlinarith
  have g2 : E2 * (K * P.et) ≤ 1 := by nlinarith
  have g3 : A * P.et ≤ 1 := by nlinarith
  have hf := H1 P s D wf g1 z hz
  have hz' : |z + 1 / r - P.x (s + 1 + 1)| ≤ 5 / 2 * P.et * P.t := by rw [x_succ]; convert hz using 2; ring
  have hf' := H1 P (s + 1) D wf' g1 _ hz'
  have eb := wf.eb
  let c : Hc r K := ⟨P, s, D, z, wf, hz.trans (by linarith)⟩
  let c' : Hc r K := ⟨P, s + 1, D, z + 1 / r, wf', hz'.trans (by linarith)⟩
  set θ := P.h / P.w with hθ
  have θe : θ = P.h * (1 / P.w) := div_eq_mul_one_div _ _
  have θ0 : 0 < θ := by positivity
  have U2 : (1 / P.w) ^ 2 ≤ P.et * θ := by rw [sq, θe, ← mul_assoc]; gcongr
  have gU : (K * P.h) ^ 2 * (1 / P.w) ≤ K ^ 2 * (P.et * θ) := by
    calc _ = K ^ 2 * (P.h * (P.h * (1 / P.w))) := by ring
      _ ≤ _ := by rw [θe]; gcongr
  obtain ⟨N, hN⟩ : ∃ N, P.n - (s + 1) = N + 1 := ⟨P.n - (s + 1) - 1, by have := wf'.mn; omega⟩
  have hN2 : P.n - (s + 1 + 1) = N := by omega
  have M2 := wf.m2; have N2 := wf.N2
  have v2r : 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 2 * r := by
    have : 1 / 2 ≤ 1 - 1 / (r:ℝ) := by linarith
    calc 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 1 / (1 / (r:ℝ) * (1 / 2)) := by gcongr
      _ = _ := by field_simp
  have v0 : 0 < 1 / (r:ℝ) * (1 - 1 / r) := mul_pos q0 (by linarith)
  have im := c.im; have iN := c.iN
  have im : 1 / ((s + 1 : ℕ) : ℝ) ≤ 2 * (1 / P.w) := im
  have iN : 1 / ((P.n - (s + 1) : ℕ) : ℝ) ≤ 2 * (1 / P.w) := iN
  have m0 : 0 < ((s + 1 : ℕ) : ℝ) := c.m0
  have N0 : 0 < ((P.n - (s + 1) : ℕ) : ℝ) := c.N0
  -- `ΔΦ` on the whole interval
  have dF : ∀ y ∈ Set.Ioo (P.x (s + 1) - 3 * P.t) (P.x (s + 1) + P.t / (16 * r)),
      |f0 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r) - f0 (s + 1) (P.n - (s + 1) : ℕ) D y
        - ((y / (s + 1 : ℕ) - 1 / r) * (1 / (s + 1 : ℕ)) + ((D - y) / (P.n - (s + 1) : ℕ) - 1 / r) * (1 / (P.n - (s + 1) : ℕ))) / (1 / r * (1 - 1 / r))|
        ≤ C * (K ^ 2 + 1) * (P.et * θ) ∧
      |f1 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r) - f1 (s + 1) (P.n - (s + 1) : ℕ) D y| ≤ C * (1 / P.w) ^ 2 := fun y hy => by
    obtain ⟨-, w1, w2⟩ := wf.wide y hy
    rw [hN] at N2 w2 ⊢
    rw [hN2]
    obtain ⟨a, b⟩ := H2 (K * P.h) D y P.w (s + 1) N sm.Kh sm.w6 M2 N2 w1 w2
    refine ⟨a.trans ?_, b⟩
    calc _ ≤ C * (K ^ 2 * (P.et * θ) + P.et * θ) := by gcongr
      _ = _ := by ring
  have eθ : P.et * θ ≤ θ := mul_le_of_le_one_left θ0.le (by linarith)
  let T : Tw K :=
    { c.cf with
      V := fun y => P.W (s + 1 + 1) D (y + 1 / r)
      Ψ := fun y => f0 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r)
      Ψ1 := fun y => f1 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r)
      Ψ2 := fun y => f2 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r)
      Ψ3 := fun y => f3 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r)
      δ₁ := A * θ
      δ₂ := A * (1 / P.w) ^ 2
      T := wf'.S'
      tw := wf.tw
      dh := by
        show A * θ ≤ P.h
        have : A * (1 / P.w) ≤ 1 := le_trans (by gcongr; exact iw.trans (mul_le_of_le_one_right e0.le (by linarith))) g3
        calc A * θ = A * (1 / P.w) * P.h := by rw [θe]; ring
          _ ≤ 1 * P.h := by gcongr
          _ = _ := one_mul _
      d1 := fun y hy => by
        obtain ⟨-, w1, w2⟩ := wf.wide y hy
        have h := (dF y hy).1
        have m : |((y / (s + 1 : ℕ) - 1 / r) * (1 / (s + 1 : ℕ)) + ((D - y) / (P.n - (s + 1) : ℕ) - 1 / r) * (1 / (P.n - (s + 1) : ℕ))) / (1 / r * (1 - 1 / r))|
            ≤ 8 * K * r * θ := by
          rw [abs_div, abs_of_pos v0, div_eq_mul_one_div]
          calc _ ≤ (K * P.h * (2 * (1 / P.w)) + K * P.h * (2 * (1 / P.w))) * (2 * r) := by
                refine mul_le_mul ((abs_add_le _ _).trans ?_) v2r (by positivity) (by positivity)
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((s + 1 : ℕ) : ℝ)), abs_of_pos (by positivity : 0 < 1 / ((P.n - (s + 1) : ℕ) : ℝ))]
                gcongr
            _ = _ := by rw [θe]; ring
        have h2 : C * (K ^ 2 + 1) * (P.et * θ) ≤ C * (K ^ 2 + 1) * θ := by gcongr
        have h3 : A * θ = 1000 * θ + 16 * r * θ + 8 * K * r * θ + C * (K ^ 2 + 1) * θ := by rw [hA]; ring
        have h4 : 0 ≤ 16 * r * θ := by positivity
        have h := abs_le.1 h; have m := abs_le.1 m
        show |f0 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (y + 1 / r) - f0 (s + 1) (P.n - (s + 1) : ℕ) D y| ≤ A * θ
        rw [h3, abs_le]; constructor <;> linarith [h.1, h.2, m.1, m.2]
      d2 := fun y hy => (dF y hy).2.trans (by
        gcongr; rw [hA]
        have : C * 1 ≤ C * (K ^ 2 + 1) := by gcongr; nlinarith
        linarith) }
  -- the proportions at `z`
  obtain ⟨va, vb⟩ := wf.va z (hz.trans (by linarith))
  have Ke := sm.Ke
  have Keh : K * (P.et * P.h) ≤ P.h := by
    calc _ = K * P.et * P.h := by ring
      _ ≤ 1 * P.h := by gcongr
      _ = _ := one_mul _
  have va := abs_le.1 (va.trans Keh); have vb := abs_le.1 (vb.trans Keh)
  have Ns : (P.n:ℝ) - s = ((P.n - (s + 1) : ℕ) : ℝ) + 1 := c.Ns
  have Ns' : (P.n:ℝ) - (s + 1 : ℕ) = ((P.n - (s + 1) : ℕ) : ℝ) := wf.cN.symm
  set M : ℝ := ((s + 1 : ℕ) : ℝ) with hM
  set N' : ℝ := ((P.n - (s + 1) : ℕ) : ℝ) with hN'
  have eM : ((s + 1 + 1 : ℕ) : ℝ) = M + 1 := by rw [hM]; push_cast; ring
  rw [eM, Ns]
  set a := z / M with ha
  set bh := (D - z) / N' with hbh
  set b := (D - z) / (N' + 1) with hb
  have ebb : b = bh - bh * (1 / (N' + 1)) := by rw [hb, hbh]; field_simp; ring
  have iN1 : 1 / (N' + 1) ≤ 2 * (1 / P.w) := (one_div_le_one_div_of_le N0 (by linarith)).trans iN
  have iN10 : 0 < 1 / (N' + 1) := by positivity
  have iN00 : 0 < 1 / N' := by positivity
  have im1 : 1 / (M + 1) ≤ 2 * (1 / P.w) := (one_div_le_one_div_of_le m0 (by linarith)).trans im
  have im10 : 0 < 1 / (M + 1) := by positivity
  have iw2 := sm.iw2
  have bh1 : 0 ≤ bh ∧ bh ≤ 1 := ⟨by linarith, by linarith⟩
  have dbb : 0 ≤ bh * (1 / (N' + 1)) ∧ bh * (1 / (N' + 1)) ≤ 2 * (1 / P.w) :=
    ⟨mul_nonneg bh1.1 iN10.le, (mul_le_of_le_one_left iN10.le bh1.2).trans iN1⟩
  have ga : |a - 1 / r| ≤ 3 * P.h := by rw [abs_le]; constructor <;> linarith
  have gb : |b - 1 / r| ≤ 3 * P.h := by rw [abs_le, ebb]; constructor <;> linarith [dbb.1, dbb.2]
  set a' := (z + 1 / r) / (M + 1) with ha'
  set b' := (D - (z + 1 / r)) / N' with hb'
  have eb' : b' = bh - 1 / r * (1 / N') := by rw [hb', hbh]; ring
  have dbb' : 0 ≤ 1 / r * (1 / N') ∧ 1 / r * (1 / N') ≤ 2 * (1 / P.w) :=
    ⟨by positivity, (mul_le_of_le_one_left iN00.le (by linarith)).trans iN⟩
  have gb' : |b' - 1 / r| ≤ 3 * P.h := by rw [abs_le, eb']; constructor <;> linarith [dbb'.1, dbb'.2]
  set x := (1 / r - a) / (M + 1) with hx
  set y := (b - 1 / r) / N' with hy
  have ex : a' - a = x := by rw [ha', ha, hx, ha]; field_simp; ring
  have ey : b' - b = y := by rw [hb', hy, hb]; field_simp; ring
  have xb : |x| ≤ 6 * θ := by
    rw [hx, div_eq_mul_one_div, abs_mul, abs_of_pos im10, abs_sub_comm, θe]
    calc _ ≤ 3 * P.h * (2 * (1 / P.w)) := by gcongr
      _ = _ := by ring
  have yb : |y| ≤ 6 * θ := by
    rw [hy, div_eq_mul_one_div, abs_mul, abs_of_pos iN00, θe]
    calc _ ≤ 3 * P.h * (2 * (1 / P.w)) := by gcongr
      _ = _ := by ring
  have rt := ro_two q0 q3 (by linarith) ga gb gb' (a' := a')
  rw [ex, ey] at rt
  -- the coefficients
  have t1 := c.R0_tail; have t2 := c'.R0_tail
  have r1 : ro (P.al s) (P.be s) D z = (1 - a) * b / (1 - b) := by
    rw [ro, Dat.al, Dat.be, Ns, ← hM, ha, hb]; ring_nf
  have r2 : ro (P.al (s + 1)) (P.be (s + 1)) D (z + 1 / r) = (1 - a') * b' / (1 - b') := by
    rw [ro, Dat.al, Dat.be, Ns', eM, ha', hb']; ring_nf
  have t1 : |P.R0 s D z - (1 - a) * b / (1 - b)| ≤ 2 * (P.w⁻¹) ^ 100 := by rw [← r1]; exact t1
  have t2 : |P.R0 (s + 1) D (z + 1 / r) - (1 - a') * b' / (1 - b')| ≤ 2 * (P.w⁻¹) ^ 100 := by rw [← r2]; exact t2
  have w100 : (P.w⁻¹) ^ 100 ≤ P.et * θ := by
    refine le_trans ?_ U2
    rw [← one_div]; exact pow_le_pow_of_le_one U0.le (by rw [div_le_one w0]; exact sm.w1) (by norm_num)
  have ehθ : 12 * (3 * P.h) * (|x| + |y|) ≤ 432 * (P.et * θ) := by
    calc _ ≤ 12 * (3 * P.et) * (6 * θ + 6 * θ) := by gcongr
      _ = _ := by ring
  have eθ0 : 0 ≤ P.et * θ := by positivity
  have up : ∀ {X : ℝ}, X ≤ A * (P.et * θ) → X ≤ A * (K * P.et * θ) := fun hX => hX.trans (by
    have : P.et * θ ≤ K * (P.et * θ) := le_mul_of_one_le_left eθ0 hK
    rw [mul_assoc K]; gcongr)
  have res := H3 T (1 / r) (P.H s D z) (P.H (s + 1) D (z + 1 / r)) θ x y g2 q0 q3 hf.mem hf'.mem (by
      refine hf.near.trans ?_
      show E1 * (P.et * P.h) ≤ E1 * (K * P.et)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc P.et * P.h ≤ 1 * P.et := by rw [mul_comm]; gcongr; linarith
        _ ≤ K * P.et := by gcongr) θ0.le
    (xb.trans (by gcongr; linarith)) (yb.trans (by gcongr; linarith)) le_rfl (by
      show A * (1 / P.w) ^ 2 / P.h ≤ A * (K * P.et * θ)
      refine up ?_
      rw [mul_div_assoc]; gcongr
      rw [div_le_iff₀ h0, sq, θe]
      calc 1 / P.w * (1 / P.w) ≤ P.et * P.h ^ 2 * (1 / P.w) := by gcongr; exact sm.iw
        _ = _ := by ring) (by
      have k1 : KK P.t (fun y => P.W (s + 1 + 1) D (y + 1 / r)) z (P.H (s + 1) D (z + 1 / r)) = P.R0 (s + 1) D (z + 1 / r) := by
        rw [KK_translate]; exact hf'.kk
      have k2 := hf.kk
      show |KK P.t (fun y => P.W (s + 1 + 1) D (y + 1 / r)) z (P.H (s + 1) D (z + 1 / r)) - KK P.t (P.W (s + 1) D) z (P.H s D z) - _| ≤ A * (K * P.et * θ)
      refine up ?_
      rw [k1, k2]
      have t1 := abs_le.1 t1; have t2 := abs_le.1 t2; have rt := abs_le.1 (rt.trans ehθ)
      have := mul_le_mul_of_nonneg_right A1 eθ0
      rw [abs_le]; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, rt.1, rt.2]) (by
      show |f0 (s + 1 + 1) (P.n - (s + 1 + 1) : ℕ) D (z + 1 / r) - f0 (s + 1) (P.n - (s + 1) : ℕ) D z - _| ≤ A * (K * P.et * θ)
      refine up ?_
      have h := (dF z (wf.S.mem_z c.cf.z0)).1
      rw [← ha, ← hbh] at h
      have e1 : (y - x) / (1 / (r:ℝ) * (1 - 1 / r)) = ((a - 1 / r) * (1 / M) + (bh - 1 / r) * (1 / N')) / (1 / (r:ℝ) * (1 - 1 / r))
          - ((a - 1 / r) * (1 / (M + 1)) * (1 / M) + bh * (1 / (N' + 1)) * (1 / N')) * (1 / (1 / (r:ℝ) * (1 - 1 / r))) := by
        have n : y - x = ((a - 1 / r) * (1 / M) + (bh - 1 / r) * (1 / N'))
            - ((a - 1 / r) * (1 / (M + 1)) * (1 / M) + bh * (1 / (N' + 1)) * (1 / N')) := by
          rw [hx, hy, ebb]; field_simp; ring
        rw [n, sub_div, div_eq_mul_one_div (_ + _) (1 / (r:ℝ) * (1 - 1 / r)), div_eq_mul_one_div (_ + _) (1 / (r:ℝ) * (1 - 1 / r))]
      have s1 : |((a - 1 / r) * (1 / (M + 1)) * (1 / M) + bh * (1 / (N' + 1)) * (1 / N')) * (1 / (1 / (r:ℝ) * (1 - 1 / r)))| ≤ 16 * r * (P.et * θ) := by
        rw [abs_mul, abs_of_pos (one_div_pos.2 v0)]
        have i1 : 0 < 1 / M := by positivity
        calc _ ≤ (1 * (2 * (1 / P.w)) * (2 * (1 / P.w)) + 1 * (2 * (1 / P.w)) * (2 * (1 / P.w))) * (2 * r) := by
              refine mul_le_mul ((abs_add_le _ _).trans ?_) v2r (by positivity) (by positivity)
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos im10, abs_of_pos i1, abs_of_pos iN10, abs_of_pos iN00, abs_of_nonneg bh1.1]
              gcongr
              · linarith
              · exact bh1.2
          _ = 16 * r * (1 / P.w) ^ 2 := by ring
          _ ≤ _ := by gcongr
      rw [e1]
      have h := abs_le.1 h; have s1 := abs_le.1 s1
      have e2 : A * (P.et * θ) = 1000 * (P.et * θ) + 16 * r * (P.et * θ) + 8 * K * r * (P.et * θ) + C * (K ^ 2 + 1) * (P.et * θ) := by rw [hA]; ring
      have e3 : 0 ≤ 8 * K * r * (P.et * θ) := by positivity
      rw [e2, abs_le]; constructor <;> linarith [h.1, h.2, s1.1, s1.2])
  refine res.trans ?_
  show E2 * (K * P.et * θ) ≤ _
  calc _ = E2 * K * (P.et * θ) := by ring
    _ ≤ _ := by gcongr; linarith
end Corner
