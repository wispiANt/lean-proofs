module

public import FixedProof.Corner.CalcRaise
public import FixedProof.Corner.CalcRowC
public import FixedProof.Corner.CalcTDef
public import FixedProof.Corner.CalcRowQ

@[expose] public section

/-! Lemma 11 (c), the lower bounds: `row_raise`. -/
open Finset
namespace Corner

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `rw_ev` with the weights of the window and the neighbourhood bounds exported as well -/
theorem rw_ev' (r : ℕ) : ∃ K K₂ M C B : ℝ, 1 ≤ K ∧ 1 ≤ K₂ ∧ 1 ≤ M ∧ 1 ≤ C ∧ 1 ≤ B ∧ Ev r fun P =>
    2 * M * P.h ≤ 1 ∧ B * P.et ≤ 1 ∧ 3 * P.et ≤ 1 ∧ 1 ≤ P.et * P.w ∧ (∀ m D', P.Win m D' → WF K P m D') ∧
    (∀ m D' y, WF K P m D' → |y - P.x m| ≤ 5 * P.et * P.t → Nb M P m D' y) ∧ ∀ s D u v z l, P.Row s D u v z l → Rw K K₂ M C P s D u v z l ∧ RwB B P s D u v z l := by
  obtain ⟨C₀, K, E, hC₀, hK, hE, HF⟩ := fac_ev r
  obtain ⟨K₂, hK₂, HP⟩ := pro_cmp K hK
  obtain ⟨M, hM, HN⟩ := nb_all K hK
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hC : 1 ≤ 2 * K + K ^ 2 + 8 * r * K := by nlinarith
  obtain ⟨B, hB, HB⟩ := rowB r K K₂ M (2 * K + K ^ 2 + 8 * r * K) hK hK₂ hM hC
  refine ⟨K, K₂, M, 2 * K + K ^ 2 + 8 * r * K, B, hK, hK₂, hM, hC, hB, ?_⟩
  set δ := 1 / (200 * C₀ * K * K₂ * M * B) with hδ
  have p : 0 < 200 * C₀ * K * K₂ * M * B := by positivity
  have δ0 : 0 < δ := by positivity
  refine (HF δ δ0).imp fun P F => ?_
  have e0 := F.B.t0; have ed := F.B.ed; have h0 := F.B.h0; have he := F.B.h_e
  have one : ∀ X : ℝ, 1 ≤ X → X ≤ 200 * C₀ * K * K₂ * M * B → X * P.et ≤ 1 := fun X h1 h2 => by
    calc X * P.et ≤ (200 * C₀ * K * K₂ * M * B) * δ := mul_le_mul h2 ed e0.le p.le
      _ = 1 := by rw [hδ]; field_simp
  have b1 : 1 ≤ C₀ * K := one_le_mul_of_one_le_of_one_le hC₀ hK
  have b2 : 1 ≤ C₀ * K * K₂ := one_le_mul_of_one_le_of_one_le b1 hK₂
  have b3 : 1 ≤ C₀ * K * K₂ * M := one_le_mul_of_one_le_of_one_le b2 hM
  have b4 : 1 ≤ C₀ * K * K₂ * M * B := one_le_mul_of_one_le_of_one_le b3 hB
  have le1 : ∀ a b : ℝ, 1 ≤ a → 0 ≤ b → b ≤ a * b := fun a b ha hb => le_mul_of_one_le_left hb ha
  have hM2 : 2 * M * P.et ≤ 1 := one _ (by linarith) (by
    have : M ≤ C₀ * K * K₂ * M := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ C₀ * K * K₂ * M := by gcongr
    nlinarith)
  have hMe : M * P.et ≤ 1 := by nlinarith
  have hBe : B * P.et ≤ 1 := one _ hB (by
    have : B ≤ C₀ * K * K₂ * M * B := le1 _ _ b3 (by linarith)
    nlinarith)
  have hKe : K₂ * (K * P.et) ≤ 1 := by
    rw [← mul_assoc]
    exact one _ (one_le_mul_of_one_le_of_one_le hK₂ hK) (by
      have : K₂ * K ≤ C₀ * K * K₂ := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C₀ * K * K₂) (by linarith : (0:ℝ) ≤ M)) (by linarith : (0:ℝ) ≤ B)])
  have hδ1 : 200 * C₀ * K * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one p]
    have : 200 * C₀ * K * 1 ≤ 200 * C₀ * K * (K₂ * M * B) := by
      gcongr; nlinarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₂ hM) hB]
    linarith
  have lo := (rank_small F hδ1).1
  have eb := F.eb (by
    rw [hδ, div_le_div_iff₀ p (by norm_num)]; nlinarith)
  have ew : 1 ≤ P.et * P.w := by nlinarith [F.B.tw]
  have e3 : 3 * P.et ≤ 1 := one 3 (by norm_num) (by linarith)
  refine ⟨by nlinarith, hBe, e3, ew, fun m D' hw' => F.wf (hw'.w3 (K := K) e0.le ew).1, fun m D' y wfm hy => HN r P m D' y wfm hMe hy,
    fun s D u v z l row => ?_⟩
  obtain ⟨w3, w3'⟩ := row.win.w3 (K := K) e0.le ew
  have wf := F.wf w3
  have hz : |z - P.x s| ≤ 3 * P.et * P.t := row.rz.trans (by nlinarith)
  have hzl : |z - l - P.x s| ≤ 3 * P.et * P.t := row.rl.trans (by nlinarith)
  have topv : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → v j = 0 := fun j hj =>
    le_antisymm ((row.vu j).trans (row.top j hj).le) ((row.u0 _).trans (row.uv j))
  have pu : Pro K K₂ P s D u z := ⟨wf, lo, hKe, hz, row.u0, row.u1, row.top, row.hz.symm⟩
  have pv : Pro K K₂ P s D v (z - l) := ⟨wf, lo, hKe, hzl, fun j => (row.u0 _).trans (row.uv j),
    fun j => (row.vu j).trans (row.u1 j), topv, row.hl.symm⟩
  obtain ⟨c1, c2, c3, c4⟩ := HP r P s D u z pu
  obtain ⟨d1, d2, d3, d4⟩ := HP r P s D v (z - l) pv
  have R : Rw K K₂ M (2 * K + K ^ 2 + 8 * r * K) P s D u v z l :=
    ⟨row, pu, pv, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩, HN r P s D z wf hMe (hz.trans (by have : 0 ≤ P.et * P.t := mul_nonneg e0.le (Nat.cast_nonneg _); linarith)),
      fun y hy => wf.rqf le_rfl hy⟩
  exact ⟨R, HB P s D u v z l R hBe⟩

/-- the numbers behind the lower bounds -/
theorem raise_num {X y t A Cf η M h χ τ : ℝ} (ht : |t - X| ≤ A * η * (|X| + y) + 4 * τ) (hX : -y ≤ X) (y0 : 0 ≤ y) (yτ : y ≤ τ)
    (τχ : τ ≤ χ) (A0 : 0 ≤ A) (e0 : 0 ≤ η) (Ae : A * η ≤ 1) (h0 : 0 ≤ h) (he : h ≤ η) (M0 : 0 ≤ M) (Mh : M * h ≤ 1 / 2)
    (hCf : A + M + 14 ≤ Cf) (Cfe : Cf * η ≤ 1) :
    ((1 - Cf * η) * X - Cf * χ) + M * h * |(1 - Cf * η) * X - Cf * χ| ≤ t ∧ -(Cf * χ) + M * h * (Cf * χ) ≤ t := by
  have ht := abs_le.1 ht
  have τ0 : 0 ≤ τ := y0.trans yτ
  have χ0 : 0 ≤ χ := τ0.trans τχ
  have Cf0 : 0 ≤ Cf := by linarith
  have Cχ : 0 ≤ Cf * χ := mul_nonneg Cf0 χ0
  have Ay : A * η * y ≤ y := by nlinarith
  have MC : M * h ≤ M * η := mul_le_mul_of_nonneg_left he M0
  have c14 : 14 * τ ≤ Cf * χ := by nlinarith
  rcases le_total 0 X with hX0 | hX0
  · rw [abs_of_nonneg hX0] at ht
    have tl : (1 - A * η) * X - 5 * τ ≤ t := by nlinarith
    have k0 : 0 ≤ (1 - Cf * η) * X := mul_nonneg (by linarith) hX0
    have ab : |(1 - Cf * η) * X - Cf * χ| ≤ (1 - Cf * η) * X + Cf * χ := by
      rw [abs_le]; constructor <;> linarith
    have m1 : M * h * |(1 - Cf * η) * X - Cf * χ| ≤ M * h * ((1 - Cf * η) * X + Cf * χ) :=
      mul_le_mul_of_nonneg_left ab (by positivity)
    have m2 : M * h * ((1 - Cf * η) * X) ≤ M * η * X := by
      have : (1 - Cf * η) * X ≤ X := by have := mul_nonneg (mul_nonneg Cf0 e0) hX0; linarith
      calc M * h * ((1 - Cf * η) * X) ≤ M * h * X := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ M * η * X := mul_le_mul_of_nonneg_right MC hX0
    have m3 : M * h * (Cf * χ) ≤ 1 / 2 * (Cf * χ) := mul_le_mul_of_nonneg_right Mh Cχ
    have m4 : (A + M) * η * X ≤ Cf * η * X := by
      have : (A + M) * η ≤ Cf * η := mul_le_mul_of_nonneg_right (by linarith) e0
      exact mul_le_mul_of_nonneg_right this hX0
    have AX : A * η * X ≤ X := by nlinarith
    constructor
    · nlinarith
    · have : 0 ≤ (1 - A * η) * X := mul_nonneg (by linarith) hX0
      linarith
  · rw [abs_of_nonpos hX0] at ht
    have tl : -(7 * τ) ≤ t := by
      have : A * η * (-X) ≤ -X := by nlinarith
      linarith
    have k0 : (1 - Cf * η) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hX0
    have ab : |(1 - Cf * η) * X - Cf * χ| = -((1 - Cf * η) * X - Cf * χ) := abs_of_nonpos (by linarith)
    rw [ab]
    have m3 : M * h * (-((1 - Cf * η) * X - Cf * χ)) ≤ 1 / 2 * (-((1 - Cf * η) * X - Cf * χ)) :=
      mul_le_mul_of_nonneg_right Mh (by linarith)
    have m4 : M * h * (Cf * χ) ≤ 1 / 2 * (Cf * χ) := mul_le_mul_of_nonneg_right Mh Cχ
    constructor <;> linarith

/-- a lower bound for a radius from a lower bound for the mass increment -/
theorem raise_step {r : ℕ} {K M : ℝ} {P : Dat r} {s : ℕ} {D' c z' κ T : ℝ} (wf : WF K P s D') (nb : Nb M P s D' c)
    (hκ : |κ| ≤ 3) (hc : |c + κ - P.x s| ≤ 6 * P.et * P.t) (hz : |z' - P.x s| ≤ 6 * P.et * P.t)
    (hF : P.F s D' z' = P.F s D' c + T) (hT : κ + M * P.h * |κ| ≤ T / P.W s D' c) : c + κ ≤ z' := by
  by_contra hlt
  push_neg at hlt
  have lt := (wf.lt hz hc).2 hlt
  have sl := abs_le.1 (nb.slope (y := c) (y' := c + κ) (by simp) (by rw [add_sub_cancel_left]; exact hκ))
  rw [add_sub_cancel_left] at sl
  have W0 := nb.pos
  rw [le_div_iff₀ W0] at hT
  have : (κ + M * P.h * |κ|) * P.W s D' c = κ * P.W s D' c + M * P.h * P.W s D' c * |κ| := by ring
  linarith

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Lemma 11 (c), the lower bounds: raising `D` by `Δ` moves the radius of `u` up by `(1 - Cη) (Δ/(vN)) 𝒬/W`, that of `v` not down -/
theorem row_raise (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ P.h →
    P.Win s (D + Δ) →
    (∀ z', P.Rk s z' → P.F s (D + Δ) z' = ∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j →
      z + (1 - C * P.et) * (Δ / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z) - C * P.chi ≤ z') ∧
    (∀ y', P.Rk s y' → P.F s (D + Δ) y' = ∑ j ∈ range (s + 1), P.W s (D + Δ) j * v j → z - l - C * P.chi ≤ y') := by
  obtain ⟨K, K₂, M, C, B, hK, hK₂, hM, hC, hB, H⟩ := rw_ev' r
  obtain ⟨A, hA, HR⟩ := raise_core r K K₂ hK hK₂
  set Cf := A + M + 14 + B with hCf
  have Cf1 : 1 ≤ Cf := by linarith
  have p : 0 < 4 * Cf * (100 * r + 1) := by positivity
  refine ⟨Cf, Cf1, (H.and (ev_et r (δ := 1 / (4 * Cf * (100 * r + 1))) (by positivity))).imp
    fun P ⟨⟨hM2, hBe, e3, ew, HWF, HNb, H⟩, ⟨_, _, _, eδ, _, _⟩⟩ => fun s D u v z l row Δ Δ0 Δh hwΔ => ?_⟩
  obtain ⟨R, RB⟩ := H s D u v z l row
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he
  have et0 := wf.et0
  have wf' := HWF s (D + Δ) hwΔ
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have Cfe4 : 4 * Cf * P.et ≤ 1 := by
    have := (le_div_iff₀ p).1 eδ
    nlinarith
  have Cfe : Cf * P.et ≤ 1 := by nlinarith
  have Ae : A * P.et ≤ 1 := by
    have : A ≤ Cf := by rw [hCf]; linarith
    nlinarith
  have Mh : M * P.h ≤ 1 / 2 := by linarith
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have w3 : 3 ≤ P.w := by nlinarith
  have t2 := P.ts2 (by linarith)
  have tsχ : P.ts ≤ P.chi := by nlinarith
  have χ0 : 0 ≤ P.chi := by linarith
  -- `Cf χ ≤ 1`
  have Cfχ : Cf * P.chi ≤ 1 := by
    have : P.chi ≤ 1 / P.w := by
      rw [Dat.chi, one_div]
      exact inv_anti₀ w0 (by calc P.w = P.w ^ 1 := (pow_one _).symm
                                _ ≤ P.w ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num))
    have : Cf * (1 / P.w) ≤ 1 := by
      rw [mul_one_div, div_le_one w0]; nlinarith
    nlinarith
  set N := ((P.n - s : ℕ) : ℝ) with hN
  have N2 := wf.N2
  set a₀ := Δ / (P.v * N) with ha₀
  have v0 : 0 < P.v := by
    have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
    have q1 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
    rw [Dat.v]; exact mul_pos q0 (by linarith)
  have a00 : 0 ≤ a₀ := by positivity
  -- `2 a₀ w τ ≤ τ`
  have r3 : (3:ℝ) ≤ r := sm.r3
  have ir : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  have rh : (r:ℝ) * P.h ≤ 1 / 100 := by
    have h1 : P.h ≤ K * P.h := le_mul_of_one_le_left h0.le hK
    have h2 : (r:ℝ) * (K * P.h) ≤ r * (1 / r / 100) := mul_le_mul_of_nonneg_left sm.Kh r0
    have e : (r:ℝ) * (1 / r / 100) = 1 / 100 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 r0
    linarith
  have aw3 : a₀ * P.w ≤ 3 * r * P.h := by
    have vr : 1 / P.v ≤ 3 / 2 * r := by
      rw [div_le_iff₀ v0, Dat.v]
      have : 3 / 2 * (r:ℝ) * (1 / r * (1 - 1 / r)) = 3 / 2 * (1 - 1 / r) := by field_simp
      rw [this]; linarith
    have e : a₀ * P.w = Δ * (1 / P.v) * (P.w / N) := by rw [ha₀]; field_simp
    rw [e]
    have wN : P.w / N ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : Δ * (1 / P.v) ≤ P.h * (3 / 2 * r) := mul_le_mul Δh vr (by positivity) h0.le
    have h2 : Δ * (1 / P.v) * (P.w / N) ≤ P.h * (3 / 2 * r) * 2 := mul_le_mul h1 wN (by positivity) (by positivity)
    linarith
  have aw : 2 * (a₀ * P.w) ≤ 1 := by linarith
  -- the two sections
  have key : ∀ (a : ℕ → ℝ) (c : ℝ), Pro K K₂ P s D a c → Cmp K₂ P s D a c →
      ∃ t : ℝ, t = (∑ j ∈ range (s + 1), P.W s (D + Δ) j * a j - P.F s (D + Δ) c) / P.W s (D + Δ) c ∧
      |t - a₀ * P.Qu s D a c / P.W s D c| ≤ A * P.et * (|a₀ * P.Qu s D a c / P.W s D c| + 2 * (a₀ * P.w) * P.ts) + 4 * P.ts ∧
      -(2 * (a₀ * P.w) * P.ts) ≤ a₀ * P.Qu s D a c / P.W s D c := fun a c pa ca => by
    have core := HR P s D Δ a c pa ca wf' Δ0 Δh Ae
    have Wc := (pa.wf.S.pos _ (pa.wf.S.mem_z (pa.wf.mem c (pa.hz.trans (by linarith)))))
    have Wc' := (wf'.S.pos _ (wf'.S.mem_z (wf'.mem c (pa.hz.trans (by linarith)))))
    refine ⟨_, rfl, ?_, ?_⟩
    · have e : (∑ j ∈ range (s + 1), P.W s (D + Δ) j * a j - P.F s (D + Δ) c) / P.W s (D + Δ) c
          = ((∑ j ∈ range (s + 1), P.W s (D + Δ) j * a j - P.F s (D + Δ) c) / (P.W s (D + Δ) c / P.W s D c)) / P.W s D c := by
        field_simp
      rw [e, ← ha₀] at *
      have e2 : (∑ j ∈ range (s + 1), P.W s (D + Δ) j * a j - P.F s (D + Δ) c) / (P.W s (D + Δ) c / P.W s D c) / P.W s D c
          - a₀ * P.Qu s D a c / P.W s D c
          = ((∑ j ∈ range (s + 1), P.W s (D + Δ) j * a j - P.F s (D + Δ) c) / (P.W s (D + Δ) c / P.W s D c)
            - a₀ * P.Qu s D a c) / P.W s D c := by ring
      rw [e2, abs_div, abs_of_pos Wc, div_le_iff₀ Wc]
      have e3 : (A * P.et * (|a₀ * P.Qu s D a c / P.W s D c| + 2 * (a₀ * P.w) * P.ts) + 4 * P.ts) * P.W s D c
          = A * P.et * a₀ * (|P.Qu s D a c| + 2 * P.w * P.ts * P.W s D c) + 4 * P.ts * P.W s D c := by
        rw [abs_div, abs_mul, abs_of_nonneg a00, abs_of_pos Wc]; field_simp
      rw [e3]; exact core
    · have c2 := ca.c2
      obtain ⟨k1, -, -, -, k5, -, -⟩ := pa.wf.kk pa.hz
      have Wk : 0 < P.W s D ⌈c⌉₊ := pa.wf.Wpos (Nat.cast_nonneg _) (by linarith [(abs_le.1 k5).2])
      have : 0 ≤ (c - (⌈c⌉₊ - 1)) * (⌈c⌉₊ - c) * P.W s D ⌈c⌉₊ / 100 := by
        have : 0 ≤ c - (⌈c⌉₊ - 1) := by linarith [k1.1]
        have : 0 ≤ (⌈c⌉₊:ℝ) - c := by linarith [k1.2]
        positivity
      have Q0 : -(2 * P.w * P.ts * P.W s D c) ≤ P.Qu s D a c := by
        have : P.ta s D c = P.ts * P.W s D c := rfl
        rw [this] at c2; linarith
      rw [le_div_iff₀ Wc]
      have := mul_le_mul_of_nonneg_left Q0 a00
      nlinarith
  have rz : |z - P.x s| ≤ 2 * P.et * P.t := row.rz
  have rl : |z - l - P.x s| ≤ 2 * P.et * P.t := row.rl
  have nbu := HNb s (D + Δ) z wf' (rz.trans (by linarith))
  have nbv := HNb s (D + Δ) (z - l) wf' (rl.trans (by linarith))
  have τ2 : 2 * (a₀ * P.w) * P.ts ≤ P.ts := by nlinarith
  constructor
  · intro z' hz' hF
    obtain ⟨t, ht, tb, tX⟩ := key u z R.pu R.cu
    have q1 := RB.q1
    have l1 := RB.l1
    set X := a₀ * P.Qu s D u z / P.W s D z with hX
    obtain ⟨n1, -⟩ := raise_num (X := X) (y := 2 * (a₀ * P.w) * P.ts) (t := t) (A := A) (Cf := Cf) (η := P.et) (M := M) (h := P.h)
      (χ := P.chi) (τ := P.ts) tb tX (by positivity) τ2 tsχ (by linarith) e0.le Ae h0.le he (by linarith) Mh (by rw [hCf]; linarith) Cfe
    -- `X ≤ 1`
    have W0 := R.nb.pos
    have X1 : X ≤ 1 := by
      have : P.Qu s D u z ≤ B * P.w * (|1 - l| + P.ts) * P.W s D z := by
        have : P.Qp s D u z = P.Qu s D u z + 2 * P.w * P.ta s D z := rfl
        have : 0 ≤ 2 * P.w * P.ta s D z := by rw [Dat.ta]; positivity
        linarith
      have el : |1 - l| + P.ts ≤ 3 := by
        have := RB.l0
        have : B * P.ts ≤ 1 := by nlinarith
        have : P.ts ≤ 1 := by nlinarith
        have : |1 - l| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
        linarith
      rw [hX, div_le_one W0]
      have : a₀ * P.Qu s D u z ≤ a₀ * (B * P.w * (|1 - l| + P.ts) * P.W s D z) := mul_le_mul_of_nonneg_left this a00
      have : a₀ * (B * P.w * (|1 - l| + P.ts) * P.W s D z) ≤ 1 * P.W s D z := by
        have : a₀ * (B * P.w * (|1 - l| + P.ts)) ≤ 1 := by
          have B0 : 0 ≤ B := by linarith
          have b1 : B * P.h ≤ P.et := by
            calc B * P.h ≤ B * P.et ^ 2 := mul_le_mul_of_nonneg_left wf.h2 B0
              _ = B * P.et * P.et := by ring
              _ ≤ 1 * P.et := mul_le_mul_of_nonneg_right hBe e0.le
              _ = _ := one_mul _
          have b2 : 100 * r * P.et ≤ 1 := by have := sm.e1; rw [le_div_iff₀ (by positivity)] at this; linarith
          have b3 : r * (B * P.h) ≤ r * P.et := mul_le_mul_of_nonneg_left b1 r0
          have b4 : B * (a₀ * P.w) ≤ B * (3 * r * P.h) := mul_le_mul_of_nonneg_left aw3 B0
          have b5 : B * (a₀ * P.w) * (|1 - l| + P.ts) ≤ B * (3 * r * P.h) * 3 :=
            mul_le_mul b4 el (by positivity) (by positivity)
          linarith
        calc a₀ * (B * P.w * (|1 - l| + P.ts) * P.W s D z) = a₀ * (B * P.w * (|1 - l| + P.ts)) * P.W s D z := by ring
          _ ≤ 1 * P.W s D z := mul_le_mul_of_nonneg_right this W0.le
      linarith
    have Xl : -(P.ts) ≤ X := by linarith
    have κ3 : |(1 - Cf * P.et) * X - Cf * P.chi| ≤ 3 := by
      have : 0 ≤ 1 - Cf * P.et := by linarith
      have : (1 - Cf * P.et) * X ≤ 1 := by nlinarith
      have c1 : 0 ≤ (1 - Cf * P.et) * (X + P.ts) := mul_nonneg (by linarith) (by linarith)
      have c2 : 0 ≤ Cf * P.et * P.ts := by positivity
      have c3 : P.ts ≤ 1 := by have := le_mul_of_one_le_left χ0 Cf1; linarith
      have c4 : 0 ≤ Cf * P.chi := by positivity
      rw [abs_le]; constructor <;> linarith
    have hc : |z + ((1 - Cf * P.et) * X - Cf * P.chi) - P.x s| ≤ 6 * P.et * P.t := by
      have := abs_le.1 κ3; have := abs_le.1 rz; have := wf.eb
      rw [abs_le]; constructor <;> linarith
    have hF' : P.F s (D + Δ) z' = P.F s (D + Δ) z + (∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j - P.F s (D + Δ) z) := by
      rw [hF]; ring
    have st := raise_step wf' nbu κ3 hc (hz'.trans (by linarith)) hF' (by rw [← ht]; exact n1)
    have eQ : P.Qrow s D u z = P.Qu s D u z := rfl
    have e : z + (1 - Cf * P.et) * (Δ / (P.v * N)) * (P.Qrow s D u z / P.W s D z) - Cf * P.chi
        = z + ((1 - Cf * P.et) * X - Cf * P.chi) := by rw [eQ, hX, ha₀]; ring
    rw [e]; exact st
  · intro y' hy' hF
    obtain ⟨t, ht, tb, tX⟩ := key v (z - l) R.pv R.cv
    obtain ⟨-, n2⟩ := raise_num (y := 2 * (a₀ * P.w) * P.ts) (t := t) (A := A) (Cf := Cf) (η := P.et) (M := M) (h := P.h)
      (χ := P.chi) (τ := P.ts) tb tX (by positivity) τ2 tsχ (by linarith) e0.le Ae h0.le he (by linarith) Mh (by rw [hCf]; linarith) Cfe
    have κ3 : |-(Cf * P.chi)| ≤ 3 := by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
    have hc : |z - l + -(Cf * P.chi) - P.x s| ≤ 6 * P.et * P.t := by
      have := abs_le.1 rl; have := wf.eb; have : 0 ≤ Cf * P.chi := by positivity
      rw [abs_le]; constructor <;> linarith
    have hF' : P.F s (D + Δ) y' = P.F s (D + Δ) (z - l) + (∑ j ∈ range (s + 1), P.W s (D + Δ) j * v j - P.F s (D + Δ) (z - l)) := by
      rw [hF]; ring
    have n2' : -(Cf * P.chi) + M * P.h * |-(Cf * P.chi)| ≤ t := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact n2
    have st := raise_step wf' nbv κ3 hc (hy'.trans (by linarith)) hF' (by rw [← ht]; exact n2')
    linarith
end Corner
