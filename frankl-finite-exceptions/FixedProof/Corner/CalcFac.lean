module

public import FixedProof.Corner.CalcG0

@[expose] public section

/-! All facts of the local calculus on `H` in one structure. -/
open Finset
namespace Corner
variable {r : ℕ}

theorem W3.mono {P : Dat r} {m : ℕ} {D : ℝ} (h : |(m:ℝ) - P.w| ≤ 3 * P.et * P.w) (h0 : (P.d:ℝ) ≤ D) (h1 : D ≤ P.d + 3 * P.et * P.t) : W3 P m D := ⟨h, h0, h1⟩

/-- the facts with constants `C₀, K, E`. The number `δ` is as small as we like. -/
structure Fac (C₀ K E δ : ℝ) (P : Dat r) : Prop where
  B : Base r C₀ δ P
  K1 : 1 ≤ K
  E1 : 1 ≤ E
  Ke : 4 * K * P.et ≤ 1
  Ee : 16 * E * P.et ≤ 1
  wf : ∀ {m D}, W3 P m D → WF K P m D
  hf : ∀ {s D}, W3 P (s + 1) D → ∀ {z}, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t → HF E P s D z
  step : ∀ {s D}, W3 P (s + 1) D → W3 P (s + 1 + 1) D → ∀ {z}, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t →
    P.h / P.w / 16 ≤ P.H (s + 1) D (z + 1 / r) - P.H s D z ∧ P.H (s + 1) D (z + 1 / r) - P.H s D z ≤ 5 * (P.h / P.w)
  rais : ∀ {s D Δ}, W3 P (s + 1) D → W3 P (s + 1) (D + Δ) → 0 ≤ Δ → ∀ {z}, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t →
    0 ≤ P.H s (D + Δ) z - P.H s D z ∧ P.H s (D + Δ) z - P.H s D z ≤ Δ / (P.n - (s + 1) : ℕ) ∧
      P.H s (D + Δ) z - P.H s D z ≤ 2 * (Δ / P.w)
  g0 : ∀ s : ℕ, |(s:ℝ) - P.w| ≤ 2 → |P.g s P.d| ≤ E * P.h ^ 2

theorem Fac.eb {C₀ K E δ : ℝ} {P : Dat r} (F : Fac C₀ K E δ P) (hδ : δ ≤ 1 / 100) : 100 ≤ P.et * P.t := by
  refine le_trans ?_ (F.B.et_big (by linarith))
  rw [le_div_iff₀ F.B.d0]; linarith

set_option maxHeartbeats 400000 in
theorem fac_ev (r : ℕ) : ∃ C₀ K E : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ 1 ≤ E ∧ ∀ δ : ℝ, 0 < δ → Ev r (Fac C₀ K E δ) := by
  obtain ⟨C, hC, HB⟩ := base_ev r
  obtain ⟨K, hK, HW⟩ := win_ev r
  obtain ⟨E1, h1, H1⟩ := H_near r K hK
  obtain ⟨E2, h2, H2⟩ := H_step r K hK
  obtain ⟨E3, h3, H3⟩ := H_raise r K hK
  obtain ⟨E4, h4, H4⟩ := g_zero r K C hK hC
  obtain ⟨E, hE, e1, e2, e3, e4⟩ : ∃ E : ℝ, 1 ≤ E ∧ E1 ≤ E ∧ E2 ≤ E ∧ E3 ≤ E ∧ E4 ≤ E :=
    ⟨E1 + E2 + E3 + E4, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C, K, E, hC, hK, hE, fun δ hδ => ?_⟩
  have K0 : 0 < K := by linarith
  have E0 : 0 < E := by linarith
  set δ' := min δ (min (1 / (4 * K)) (min (1 / (16 * E)) (1 / 100))) with hδ'
  have d0 : 0 < δ' := by simp only [hδ', lt_min_iff]; refine ⟨hδ, by positivity, by positivity, by norm_num⟩
  have l1 : δ' ≤ δ := min_le_left _ _
  have l2 : δ' ≤ 1 / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : δ' ≤ 1 / (16 * E) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : δ' ≤ 1 / 100 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine (((HB δ' d0).and (HW δ' d0)).and (ev_t r (1 / δ))).imp fun P hP => ?_
  obtain ⟨⟨B, ed, wf⟩, tt⟩ := hP
  have e0 := B.t0; have h0 := B.h0; have w0 := B.w0; have he := B.h_e
  have B' : Base r C δ P := { B with ed := B.ed.trans l1, tt := tt }
  have Ke : 4 * K * P.et ≤ 1 := by
    calc _ ≤ 4 * K * (1 / (4 * K)) := by gcongr; exact ed.trans l2
      _ = 1 := by field_simp
  have Ee : 16 * E * P.et ≤ 1 := by
    calc _ ≤ 16 * E * (1 / (16 * E)) := by gcongr; exact ed.trans l3
      _ = 1 := by field_simp
  have sml : ∀ {F}, F ≤ E → F * P.et ≤ 1 := fun {F} hF => by
    have : F * P.et ≤ E * P.et := by gcongr
    linarith [mul_pos E0 e0]
  refine ⟨B', hK, hE, Ke, Ee, fun {m D} h => wf m D h, fun {s D} h {z} hz => ?_, fun {s D} h h' {z} hz => ?_, fun {s D Δ} h h' hΔ {z} hz => ?_, fun s hs => ?_⟩
  · have g := H1 P s D (wf _ _ h) (sml e1) z hz
    have up : ∀ {X Y : ℝ}, 0 ≤ Y → X ≤ E1 * Y → X ≤ E * Y := fun hY hX => hX.trans (by gcongr)
    exact ⟨g.mem, g.eq, g.kk, up (by positivity) g.near, up (by positivity) g.near1, up (by positivity) g.near2, g.kap0⟩
  · have g := H2 P s D (wf _ _ h) (wf _ _ h') (sml e2) z hz
    have w1 := wf _ _ h; have w2 := wf _ _ h'
    have sm := w1.sm
    have eb := w1.eb
    have iw2 := sm.iw2
    obtain ⟨va, vb⟩ := w1.va z (hz.trans (by linarith))
    have Keh : K * (P.et * P.h) ≤ P.h / 4 := by
      calc _ = 4 * K * P.et * (P.h / 4) := by ring
        _ ≤ 1 * (P.h / 4) := by gcongr
        _ = _ := one_mul _
    have va := abs_le.1 (va.trans Keh); have vb := abs_le.1 (vb.trans Keh)
    have θ0 : 0 < P.h / P.w := by positivity
    have g : |_| ≤ 1 / 16 * (P.h / P.w) := g.trans (by
      calc E2 * (P.et * (P.h / P.w)) ≤ E * (P.et * (P.h / P.w)) := by gcongr
        _ = 16 * E * P.et * (1 / 16 * (P.h / P.w)) := by ring
        _ ≤ 1 * (1 / 16 * (P.h / P.w)) := by gcongr
        _ = _ := one_mul _)
    have m2 := w2.m2; have m3 := w2.m3
    have N2 := w1.N2
    have cN := w1.cN
    have N0 : 0 < ((P.n - (s + 1) : ℕ) : ℝ) := by linarith
    have Ns : (P.n:ℝ) - s = ((P.n - (s + 1) : ℕ) : ℝ) + 1 := by rw [cN]; push_cast; ring
    rw [Ns] at g
    set N' : ℝ := ((P.n - (s + 1) : ℕ) : ℝ)
    have m0 : 0 < ((s + 1 + 1 : ℕ) : ℝ) := by linarith
    set b := (D - z) / N' with hb
    have eb' : (D - z) / (N' + 1) = b - b * (1 / (N' + 1)) := by rw [hb]; field_simp; ring
    have iN : 1 / (N' + 1) ≤ 2 * (1 / P.w) := by
      calc _ ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = _ := by field_simp
    have iN0 : 0 < 1 / (N' + 1) := by positivity
    have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
    have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
    have hh1 := sm.h1
    have b0 : 0 ≤ b := by linarith
    have db : b * (1 / (N' + 1)) ≤ 2 * (1 / P.w) := (mul_le_of_le_one_left iN0.le (by linarith)).trans iN
    have db0 : 0 ≤ b * (1 / (N' + 1)) := by positivity
    rw [eb'] at g
    set X := (1 / (r:ℝ) - z / (s + 1 : ℕ)) / (s + 1 + 1 : ℕ) with hX
    set Y := (b - b * (1 / (N' + 1)) - 1 / r) / N' with hY
    have X1 : P.h / P.w / 4 ≤ X := by
      rw [hX, le_div_iff₀ m0]
      calc P.h / P.w / 4 * ((s + 1 + 1 : ℕ) : ℝ) ≤ P.h / P.w / 4 * (2 * P.w) := by gcongr
        _ = P.h / 2 := by field_simp; ring
        _ ≤ _ := by linarith
    have X2 : X ≤ 4 * (P.h / P.w) := by
      rw [hX, div_le_iff₀ m0]
      calc _ ≤ 2 * P.h := by linarith
        _ = 4 * (P.h / P.w) * (P.w / 2) := by field_simp; ring
        _ ≤ _ := by gcongr
    have Y1 : 0 ≤ Y := div_nonneg (by linarith) N0.le
    have Y2 : Y ≤ 4 * (P.h / P.w) := by
      rw [hY, div_le_iff₀ N0]
      calc _ ≤ 2 * P.h := by linarith
        _ = 4 * (P.h / P.w) * (P.w / 2) := by field_simp; ring
        _ ≤ _ := by gcongr
    have g := abs_le.1 g
    constructor <;> linarith [g.1, g.2]
  · have g := H3 P s D Δ (wf _ _ h) (wf _ _ h') hΔ (by linarith [h'.D1, h.D0]) (sml e3) z hz
    have w1 := wf _ _ h
    have N2 := w1.N2
    have N0 : 0 < ((P.n - (s + 1) : ℕ) : ℝ) := by linarith
    set θ := Δ / ((P.n - (s + 1) : ℕ) : ℝ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have g := abs_le.1 (g.trans (show _ ≤ 1 / 16 * θ by
      calc E3 * (P.et * θ) ≤ E * (P.et * θ) := by gcongr
        _ = 16 * E * P.et * (1 / 16 * θ) := by ring
        _ ≤ 1 * (1 / 16 * θ) := by gcongr
        _ = _ := one_mul _))
    have t1 : θ ≤ 2 * (Δ / P.w) := by
      rw [hθ, div_le_iff₀ N0]
      calc Δ = 2 * (Δ / P.w) * (P.w / 2) := by field_simp
        _ ≤ _ := by gcongr
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hs' := abs_le.1 hs
    have eb : 100 ≤ P.et * P.t := by
      refine le_trans ?_ (B.et_big (by linarith)); rw [le_div_iff₀ d0]; linarith
    have ew : P.et * P.t ≤ P.et * P.w := by gcongr; exact B.tw
    have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
    have w3 : W3 P (s + 1) P.d := ⟨by push_cast; rw [abs_le]; constructor <;> linarith, le_rfl, by linarith⟩
    refine (H4 P s (wf _ _ w3) (sml e4) hs B.a1 B.b1).trans ?_
    gcongr
end Corner
