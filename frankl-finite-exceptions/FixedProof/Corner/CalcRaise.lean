module

public import FixedProof.Corner.CalcRowB

@[expose] public section

/-! Raising `D` for one sequence, sharp: with `T = Σ W_s(D+Δ, j) u_j - F_s(D+Δ, c)` and `ψ = W_s(D+Δ, c) / W_s(D, c)`,
`T/ψ = (Δ/(vN)) 𝒬 (1 + O(η)) + O(Δ/(vN) · w τ W + τ W)`. The ratio `g = W(D+Δ)/W(D)` is compared with its tangent
at `c`; its slope is `Δ/(vN)` up to the relative error `O(h + 1/N)` (`shift_D` with `w := 2N`). -/
open Finset
namespace Corner

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem raise_core (r : ℕ) (K K₂ : ℝ) (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (P : Dat r) (s : ℕ) (D Δ : ℝ) (u : ℕ → ℝ) (c : ℝ),
    Pro K K₂ P s D u c → Cmp K₂ P s D u c → WF K P s (D + Δ) → 0 ≤ Δ → Δ ≤ P.h → A * P.et ≤ 1 →
    |(∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j - P.F s (D + Δ) c) / (P.W s (D + Δ) c / P.W s D c)
      - Δ / (P.v * ((P.n - s : ℕ) : ℝ)) * P.Qu s D u c|
      ≤ A * P.et * (Δ / (P.v * ((P.n - s : ℕ) : ℝ))) * (|P.Qu s D u c| + 2 * P.w * P.ts * P.W s D c) + 4 * P.ts * P.W s D c := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  obtain ⟨Cs, hCs, HS⟩ := shift_D q0 q3
  set κ₂ := 2 + 2 * Cs with hκ₂
  set A := Cs * (K + 1) + 22 * K₂ * κ₂ with hA
  have A1 : 1 ≤ A := by rw [hA]; nlinarith
  have AC : Cs * (K + 1) ≤ A := by
    rw [hA]; have : 0 ≤ 22 * K₂ * κ₂ := by rw [hκ₂]; positivity
    linarith
  refine ⟨A, A1, fun P s D Δ u c pa ca wf' Δ0 Δh hAe => ?_⟩
  have wf := pa.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have et0 := wf.et0
  have S := wf.S; have S' := wf'.S
  set N := ((P.n - s : ℕ) : ℝ) with hN
  have N2 := wf.N2
  have N0 : 0 < N := by linarith
  have Kh := sm.Kh; have iw1 := sm.iw1; have he := sm.he; have h1 := sm.h1
  have rh : (r:ℝ) * P.h ≤ 1 / 100 := by
    have : P.h ≤ K * P.h := le_mul_of_one_le_left h0.le hK
    have : (r:ℝ) * (K * P.h) ≤ r * (1 / r / 100) := mul_le_mul_of_nonneg_left Kh (by linarith)
    have e : (r:ℝ) * (1 / r / 100) = 1 / 100 := by field_simp
    nlinarith
  set q : ℝ := 1 / r with hq
  set v := q * (1 - q) with hv
  have v0 : 0 < v := by rw [hv]; exact mul_pos q0 (by linarith)
  have vr : 1 / v ≤ 3 / 2 * r := by
    rw [hv, hq, div_le_iff₀ (by positivity)]
    have : (1:ℝ) / r * (1 - 1 / r) * r = 1 - 1 / r := by field_simp
    nlinarith
  have hPv : P.v = v := rfl
  set a₀ := Δ / (v * N) with ha₀
  have a00 : 0 ≤ a₀ := by positivity
  have hvh : P.h / v ≤ 3 / 200 := by
    rw [div_eq_mul_one_div]
    calc P.h * (1 / v) ≤ P.h * (3 / 2 * r) := mul_le_mul_of_nonneg_left vr h0.le
      _ = 3 / 2 * (r * P.h) := by ring
      _ ≤ 3 / 2 * (1 / 100) := by gcongr
      _ = 3 / 200 := by norm_num
  have iN : 1 / N ≤ 2 * (1 / P.w) := by
    calc 1 / N ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) N2
      _ = _ := by field_simp
  have iNe : 1 / N ≤ 2 * (P.et * P.h) := iN.trans (by linarith)
  have iNh : 1 / N ≤ P.et := by nlinarith
  -- `w a₀ ≤ 2 Δ / v`, and `4 w a₀ ≤ 1`
  have wa : P.w * a₀ ≤ 2 * (Δ / v) := by
    rw [ha₀, show P.w * (Δ / (v * N)) = Δ / v * (P.w / N) by field_simp]
    have : P.w / N ≤ 2 := by rw [div_le_iff₀ N0]; linarith
    calc Δ / v * (P.w / N) ≤ Δ / v * 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have Δv : Δ / v ≤ 3 / 200 := (div_le_div_of_nonneg_right Δh v0.le).trans hvh
  have wa1 : 8 * (P.w * a₀) ≤ 1 / 4 := by linarith
  have Na : N * a₀ = Δ / v := by rw [ha₀]; field_simp
  set I := Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) with hI
  set f0' := f0 s (P.n - s : ℕ) (D + Δ)
  set f0d := f0 s (P.n - s : ℕ) D
  set f1' := f1 s (P.n - s : ℕ) (D + Δ)
  set f1d := f1 s (P.n - s : ℕ) D
  set ε₁ := Cs * (K + 1) * P.et with hε₁
  have bd : ∀ y ∈ I, |f0' y - f0d y - a₀| ≤ ε₁ * a₀ ∧ |f1' y - f1d y| ≤ Cs * a₀ * (1 / N) := fun y hy => by
    have w1 := (wf.wide y hy).2.2
    have w2 := (wf'.wide y hy).2.2
    obtain ⟨b1, b2⟩ := HS (K * P.h) D Δ y (2 * N) s (P.n - s) Kh (by nlinarith [sm.w6]) (by linarith) Δ0 w1 w2
    have e1 : Δ * (1 / N) / (1 / r * (1 - 1 / r)) = a₀ := by rw [ha₀, hv, hq]; field_simp
    have e2 : Δ * (1 / (2 * N)) = v * a₀ / 2 := by rw [ha₀]; field_simp
    rw [e1, e2] at b1
    rw [e2] at b2
    have v4 : v ≤ 1 / 4 := by rw [hv]; nlinarith [sq_nonneg (q - 1 / 2)]
    constructor
    · refine b1.trans ?_
      have : (Δ + 1) * (1 / (2 * N)) ≤ 1 / N := by
        rw [show (Δ + 1) * (1 / (2 * N)) = (Δ + 1) / 2 * (1 / N) by field_simp]
        have : (Δ + 1) / 2 ≤ 1 := by linarith
        nlinarith [show 0 < 1 / N by positivity]
      have k : K * P.h ≤ K * P.et := mul_le_mul_of_nonneg_left he (by linarith)
      calc Cs * (v * a₀ / 2) * (K * P.h + (Δ + 1) * (1 / (2 * N))) ≤ Cs * (a₀) * (K * P.et + P.et) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) (by linarith) (by positivity) (by positivity)
        _ = _ := by rw [hε₁]; ring
    · refine b2.trans ?_
      have h2 : (1:ℝ) / (2 * N) ≤ 1 / N := one_div_le_one_div_of_le N0 (by linarith)
      have h3 : Cs * (v * a₀ / 2) ≤ Cs * a₀ := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      exact mul_le_mul h3 h2 (by positivity) (by positivity)
  have ε1 : ε₁ ≤ 1 := by
    rw [hε₁]
    exact (mul_le_mul_of_nonneg_right AC e0.le).trans hAe
  -- normalised ratio
  have mc := wf.mem c (pa.hz.trans (by linarith))
  have cI : c ∈ I := S.mem_z mc
  have Wc := S.pos _ cI; have Wc' := S'.pos _ cI
  set ψc := P.W s (D + Δ) c / P.W s D c with hψc
  have ψc0 : 0 < ψc := div_pos Wc' Wc
  set g : ℝ → ℝ := fun y => P.W s (D + Δ) y / P.W s D y / ψc with hg
  set g1 : ℝ → ℝ := fun y => g y * (f0' y - f0d y) with hg1
  set g2 : ℝ → ℝ := fun y => g y * ((f0' y - f0d y) ^ 2 + (f1' y - f1d y)) with hg2
  have dg : ∀ y ∈ I, HasDerivAt g (g1 y) y := fun y hy => by
    have p := S.pos _ hy
    refine ((((S'.dW y hy).fun_div (S.dW y hy) p.ne')).div_const ψc).congr_deriv ?_
    simp only [hg1, hg]; field_simp
  have dg1 : ∀ y ∈ I, HasDerivAt g1 (g2 y) y := fun y hy => by
    refine ((dg y hy).fun_mul ((S'.d1 y hy).fun_sub (S.d1 y hy))).congr_deriv ?_
    simp only [hg1, hg2]; ring
  have gc : g c = 1 := by rw [hg]; simp only; rw [← hψc]; exact div_self ψc0.ne'
  have gpos : ∀ y ∈ I, 0 < g y := fun y hy => div_pos (div_pos (S'.pos _ hy) (S.pos _ hy)) ψc0
  have f02 : ∀ y ∈ I, |f0' y - f0d y| ≤ 2 * a₀ := fun y hy => by
    have := abs_le.1 (bd y hy).1
    have : ε₁ * a₀ ≤ a₀ := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have g2b : ∀ y ∈ I, g y ≤ 2 := fun y hy => by
    have far : |y - c| ≤ 4 * P.w := by
      have := (abs_le.1 pa.hz); have := wf.tw; have := hy.1; have := hy.2
      have : (P.t:ℝ) / (16 * r) ≤ P.t := div_le_self (Nat.cast_nonneg _) (by nlinarith)
      have : P.et * P.t ≤ P.t / 300 := by nlinarith [sm.e2, (Nat.cast_nonneg P.t : (0:ℝ) ≤ P.t)]
      rw [abs_le]; constructor <;> linarith
    have L : ∀ u ∈ I, HasDerivAt (fun u => Real.log (P.W s (D + Δ) u) - Real.log (P.W s D u)) (f0' u - f0d u) u :=
      fun u hu => (S'.dlog hu).fun_sub (S.dlog hu)
    have key : |(Real.log (P.W s (D + Δ) y) - Real.log (P.W s D y)) - (Real.log (P.W s (D + Δ) c) - Real.log (P.W s D c))|
        ≤ 2 * a₀ * |y - c| := by
      rcases le_total y c with h | h
      · have := S.mvt L hy cI (fun u hu => f02 u ⟨hy.1.trans_le hu.1, hu.2.trans_lt cI.2⟩) h
        rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (by linarith : 0 ≤ c - y)]; exact this
      · have := S.mvt L cI hy (fun u hu => f02 u ⟨cI.1.trans_le hu.1, hu.2.trans_lt hy.2⟩) h
        rw [abs_of_nonneg (by linarith : 0 ≤ y - c)]; exact this
    have k2 : 2 * a₀ * |y - c| ≤ 1 / 4 := by
      calc 2 * a₀ * |y - c| ≤ 2 * a₀ * (4 * P.w) := mul_le_mul_of_nonneg_left far (by positivity)
        _ = 8 * (P.w * a₀) := by ring
        _ ≤ 1 / 4 := wa1
    have eg : g y = Real.exp ((Real.log (P.W s (D + Δ) y) - Real.log (P.W s D y)) - (Real.log (P.W s (D + Δ) c) - Real.log (P.W s D c))) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (S'.pos _ hy), Real.exp_log (S.pos _ hy), Real.exp_log Wc', Real.exp_log Wc]
    have := exp_sub_one_le (x := (Real.log (P.W s (D + Δ) y) - Real.log (P.W s D y)) - (Real.log (P.W s (D + Δ) c) - Real.log (P.W s D c)))
      (key.trans (k2.trans (by norm_num)))
    rw [← eg] at this
    have := (abs_le.1 this).2
    linarith
  -- second derivative
  have g2b' : ∀ y ∈ I, |g2 y| ≤ κ₂ * a₀ * (1 / N) := fun y hy => by
    rw [hg2, abs_mul, abs_of_pos (gpos y hy)]
    have b := bd y hy
    have a4 : 4 * a₀ ≤ 1 / N := by
      have : 4 * (N * a₀) ≤ 1 := by rw [Na]; linarith
      rw [le_div_iff₀ N0]; linarith
    have x1 : |(f0' y - f0d y) ^ 2 + (f1' y - f1d y)| ≤ (1 + Cs) * a₀ * (1 / N) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow]
      have : |f0' y - f0d y| ^ 2 ≤ (2 * a₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (f02 y hy) 2
      have : (2 * a₀) ^ 2 ≤ a₀ * (1 / N) := by nlinarith
      nlinarith [b.2]
    calc _ ≤ 2 * ((1 + Cs) * a₀ * (1 / N)) := mul_le_mul (g2b y hy) x1 (abs_nonneg _) (by norm_num)
      _ = _ := by rw [hκ₂]; ring
  -- the tangent at `c`
  set sl := g1 c with hsl
  have slv : sl = f0' c - f0d c := by rw [hsl, hg1]; simp only; rw [gc, one_mul]
  have sla : |sl - a₀| ≤ ε₁ * a₀ := by rw [slv]; exact (bd c cI).1
  have sl2 : |sl| ≤ 2 * a₀ := by rw [slv]; exact f02 c cI
  set gr : ℝ → ℝ := fun y => g y - sl * y with hgr
  set gr1 : ℝ → ℝ := fun y => g1 y - sl with hgr1
  have dgr : ∀ y ∈ I, HasDerivAt gr (gr1 y) y := fun y hy =>
    ((dg y hy).fun_sub ((hasDerivAt_id' y).const_mul sl)).congr_deriv (by rw [hgr1]; ring)
  have dgr1 : ∀ y ∈ I, HasDerivAt gr1 (g2 y) y := fun y hy =>
    ((dg1 y hy).fun_sub (hasDerivAt_const y sl)).congr_deriv (by ring)
  have slope : ∀ y ∈ I, |gr1 y| ≤ κ₂ * a₀ * (1 / N) * |y - c| := fun y hy => by
    have e : gr1 y = g1 y - g1 c := by rw [hgr1]
    rw [e]
    rcases le_total y c with h | h
    · have := S.mvt dg1 hy cI (fun u hu => g2b' u ⟨hy.1.trans_le hu.1, hu.2.trans_lt cI.2⟩) h
      rw [abs_sub_comm, abs_of_nonpos (by linarith : y - c ≤ 0), neg_sub]; exact this
    · have := S.mvt dg1 cI hy (fun u hu => g2b' u ⟨cI.1.trans_le hu.1, hu.2.trans_lt hy.2⟩) h
      rw [abs_of_nonneg (by linarith : 0 ≤ y - c)]; exact this
  set δ₀ := κ₂ * a₀ * (1 / N) with hδ₀
  set δ := κ₂ * a₀ * (18 * P.et + 2 * (1 / N) / P.h) with hδ
  have κ0 : 0 ≤ κ₂ := by rw [hκ₂]; linarith
  have δ00 : 0 ≤ δ₀ := by positivity
  have hδ1 : δ₀ + δ₀ / P.h ≤ δ := by
    rw [hδ₀, hδ]
    have : (1 / N) ≤ (1 / N) / P.h := le_div_self (by positivity) h0 (by linarith)
    have : κ₂ * a₀ * (1 / N) ≤ κ₂ * a₀ * ((1 / N) / P.h) := mul_le_mul_of_nonneg_left this (by positivity)
    have : 0 ≤ κ₂ * a₀ * (18 * P.et) := by positivity
    have e : κ₂ * a₀ * (1 / N) / P.h = κ₂ * a₀ * ((1 / N) / P.h) := by ring
    have e2 : κ₂ * a₀ * (18 * P.et + 2 * (1 / N) / P.h) = κ₂ * a₀ * (18 * P.et) + 2 * (κ₂ * a₀ * ((1 / N) / P.h)) := by ring
    linarith
  have hδ2 : δ₀ ≤ δ * P.h := by
    rw [hδ₀, hδ]
    have : κ₂ * a₀ * (18 * P.et + 2 * (1 / N) / P.h) * P.h = κ₂ * a₀ * (18 * P.et * P.h) + 2 * (κ₂ * a₀ * (1 / N)) := by
      field_simp
    have : 0 ≤ κ₂ * a₀ * (18 * P.et * P.h) := by positivity
    have : 0 ≤ κ₂ * a₀ * (1 / N) := by positivity
    linarith
  have δe : δ ≤ 22 * κ₂ * P.et * a₀ := by
    rw [hδ]
    have : 2 * (1 / N) / P.h ≤ 4 * P.et := by rw [div_le_iff₀ h0]; linarith
    have : κ₂ * a₀ * (18 * P.et + 2 * (1 / N) / P.h) ≤ κ₂ * a₀ * (18 * P.et + 4 * P.et) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hB := (wf.mem (P.x s + 6 * P.et * P.t) (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)])).2
  have sub : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ∈ I := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk pa.hz
  have lowD' := wf'.low pa.lo pa.hz
  have Wn : ∀ j : ℕ, (j:ℝ) ≤ P.x s + 6 * P.et * P.t → 0 < P.W s D j ∧ 0 < P.W s (D + Δ) j := fun j hj =>
    ⟨wf.Wpos (Nat.cast_nonneg j) hj, wf'.Wpos (Nat.cast_nonneg j) hj⟩
  have g1n : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ≤ ⌈c⌉₊ → |gr1 y| ≤ δ₀ + δ₀ * (⌈c⌉₊ - y) :=
    fun y hy hk => by
      refine (slope y (sub y hy)).trans ?_
      have : |y - c| ≤ 1 + (⌈c⌉₊ - y) := by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
      calc δ₀ * |y - c| ≤ δ₀ * (1 + (⌈c⌉₊ - y)) := mul_le_mul_of_nonneg_left this δ00
        _ = _ := by ring
  have g1f : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), P.x s - 6 * P.et * P.t ≤ y → |gr1 y| ≤ δ := fun y hy hy6 => by
    refine (slope y (sub y hy)).trans ?_
    have hc := abs_le.1 pa.hz
    have : |y - c| ≤ 9 * P.et * P.t := by rw [abs_le]; constructor <;> linarith [hy.2]
    have tN : (P.t:ℝ) ≤ 2 * N := by linarith [wf.tw]
    have : |y - c| ≤ 18 * P.et * N := this.trans (by nlinarith)
    have e : δ₀ * (18 * P.et * N) = κ₂ * a₀ * (18 * P.et) := by rw [hδ₀]; field_simp
    have h1 : δ₀ * |y - c| ≤ κ₂ * a₀ * (18 * P.et) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left this δ00
    have h2 : 0 ≤ 2 * (1 / N) / P.h := by positivity
    have h3 : κ₂ * a₀ * (18 * P.et) ≤ δ := by
      rw [hδ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have θb : ∑ j ∈ range (⌈c⌉₊ - P.tt), P.W s D j * |gr j - gr ⌈c⌉₊| ≤ 4 * P.ta s D c := by
    have et3 : 4 * P.et * P.t + 2 < 3 * P.t := by
      have := wf.eb; have := sm.e2
      have : P.et * P.t ≤ 1 / 300 * P.t := mul_le_mul_of_nonneg_right sm.e2 (Nat.cast_nonneg _)
      nlinarith
    have kI : (⌈c⌉₊:ℝ) ∈ I := sub _ ⟨by linarith [(abs_le.1 a5).1], by linarith [(abs_le.1 a5).2]⟩
    have gk := g2b _ kI; have gk0 := gpos _ kI
    have ks : (⌈c⌉₊:ℝ) ≤ 2 * P.w := by
      have : (⌈c⌉₊:ℝ) ≤ s := by exact_mod_cast a3
      linarith [wf.m3]
    have e1 : ∀ j ∈ range (⌈c⌉₊ - P.tt), P.W s D j * |gr j - gr ⌈c⌉₊| ≤ P.W s (D + Δ) j / ψc + 3 * P.W s D j := fun j hj => by
      have h := mem_range.1 hj
      have hj1 : (j:ℝ) ≤ ⌈c⌉₊ := by exact_mod_cast (by omega : j ≤ ⌈c⌉₊)
      obtain ⟨p1, p2⟩ := Wn j (by linarith [(abs_le.1 a5).2])
      have gj : 0 ≤ g j := by positivity
      have sj : |sl * ((j:ℝ) - ⌈c⌉₊)| ≤ 1 := by
        rw [abs_mul]
        have : |(j:ℝ) - ⌈c⌉₊| ≤ 2 * P.w := by
          rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        calc |sl| * |(j:ℝ) - ⌈c⌉₊| ≤ 2 * a₀ * (2 * P.w) := mul_le_mul sl2 this (abs_nonneg _) (by positivity)
          _ = 4 * (P.w * a₀) := by ring
          _ ≤ 1 := by linarith
      have : |gr j - gr ⌈c⌉₊| ≤ g j + 3 := by
        have e : gr j - gr ⌈c⌉₊ = (g j - g ⌈c⌉₊) - sl * ((j:ℝ) - ⌈c⌉₊) := by rw [hgr]; ring
        rw [e]
        have := abs_le.1 sj
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ P.W s D j * (g j + 3) := by gcongr
        _ = _ := by rw [hg]; field_simp
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib, ← sum_div, ← mul_sum]
    have lowD := wf.low pa.lo pa.hz
    have t1 : (∑ j ∈ range (⌈c⌉₊ - P.tt), P.W s (D + Δ) j) / ψc ≤ P.ta s (D + Δ) c / ψc := by gcongr
    have t2 : P.ta s (D + Δ) c / ψc = P.ta s D c := by
      rw [Dat.ta, Dat.ta, hψc]; field_simp
    linarith
  have cmp := ca.c1 gr gr1 g2 δ₀ δ₀ δ₀ δ (4 * P.ta s D c) δ00 δ00 δ00 hδ1 hδ2
    (fun y hy => dgr y (sub y hy)) (fun y hy => dgr1 y (sub y hy)) g1n g1f
    (fun y hy _ => (g2b' y (sub y hy))) θb
  -- back to `W(D + Δ)`
  have lp := lin_part (t := P.t) (W := P.W s D) (g := g) (u := u) (n := s + 1) (z := c) sl
  have s1 : ∑ j ∈ range (s + 1), P.W s D j * u j * g j = (∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j) / ψc := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : P.x s + 2 * P.et * P.t < j
    · rw [pa.top j h]; ring
    · have p := (Wn j (by linarith)).1
      rw [hg]; field_simp
  have s2 : lat P.t (fun y => P.W s D y * g y) c = P.F s (D + Δ) c / ψc := by
    rw [Dat.F, lat, sum_div]
    refine sum_congr rfl fun l hl => ?_
    have p := S.pos _ (S.mem_l mc (Nat.le_of_lt (mem_range.1 hl)))
    show P.W s D (c - l) * g (c - l) = _
    rw [hg]; field_simp
  rw [s1, s2] at lp
  have eQ : (∑ j ∈ range (s + 1), P.W s D j * u j * j - lat P.t (fun y => P.W s D y * y) c) = P.Qu s D u c := rfl
  rw [eQ] at lp
  have eT : (∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j - P.F s (D + Δ) c) / ψc
      = (∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j) / ψc - P.F s (D + Δ) c / ψc := sub_div _ _ _
  have hgr' : (fun y => P.W s D y * (g y - sl * y)) = (fun y => P.W s D y * gr y) := rfl
  -- assemble
  set Qu := P.Qu s D u c with hQu
  set Rm := ∑ j ∈ range (s + 1), P.W s D j * u j * gr j - lat P.t (fun y => P.W s D y * gr y) c with hRm
  have lp' : (∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j - P.F s (D + Δ) c) / ψc = Rm + sl * Qu := by
    rw [eT, lp]
  have Qp0 : 0 ≤ Qu + 2 * P.w * P.ta s D c := by
    have c2 := ca.c2
    have k1 : 0 ≤ c - (⌈c⌉₊ - 1) := by linarith [a1.1]
    have k2 : 0 ≤ (⌈c⌉₊:ℝ) - c := by linarith [a1.2]
    have : 0 ≤ (c - (⌈c⌉₊ - 1)) * (⌈c⌉₊ - c) * P.W s D ⌈c⌉₊ / 100 := by
      have := (Wn ⌈c⌉₊ (by linarith [(abs_le.1 a5).2])).1
      positivity
    linarith
  have ta : P.ta s D c = P.ts * P.W s D c := rfl
  rw [lp', hPv, ← ha₀]
  have Rb : |Rm| ≤ K₂ * δ * (Qu + 2 * P.w * P.ta s D c) + 4 * P.ta s D c := cmp
  have e : Rm + sl * Qu - a₀ * Qu = Rm + (sl - a₀) * Qu := by ring
  rw [e]
  have Qp1 : Qu + 2 * P.w * P.ta s D c ≤ |Qu| + 2 * P.w * P.ts * P.W s D c := by
    rw [ta]; have := le_abs_self Qu; linarith
  have t1 : |(sl - a₀) * Qu| ≤ ε₁ * a₀ * |Qu| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right sla (abs_nonneg _)
  have t2 : K₂ * δ * (Qu + 2 * P.w * P.ta s D c) ≤ K₂ * (22 * κ₂ * P.et * a₀) * (|Qu| + 2 * P.w * P.ts * P.W s D c) :=
    mul_le_mul (mul_le_mul_of_nonneg_left δe (by linarith)) Qp1 Qp0 (by positivity)
  have t3 : ε₁ * a₀ * |Qu| ≤ Cs * (K + 1) * P.et * a₀ * (|Qu| + 2 * P.w * P.ts * P.W s D c) := by
    rw [hε₁]
    have : 0 ≤ 2 * P.w * P.ts * P.W s D c := by rw [Dat.ts]; positivity
    have : 0 ≤ Cs * (K + 1) * P.et * a₀ := by positivity
    nlinarith
  have e2 : A * P.et * a₀ * (|Qu| + 2 * P.w * P.ts * P.W s D c)
      = Cs * (K + 1) * P.et * a₀ * (|Qu| + 2 * P.w * P.ts * P.W s D c)
        + K₂ * (22 * κ₂ * P.et * a₀) * (|Qu| + 2 * P.w * P.ts * P.W s D c) := by rw [hA]; ring
  calc |Rm + (sl - a₀) * Qu| ≤ |Rm| + |(sl - a₀) * Qu| := abs_add_le _ _
    _ ≤ _ := by
      rw [e2]
      have : 4 * P.ta s D c = 4 * P.ts * P.W s D c := by rw [ta]; ring
      linarith
end Corner
