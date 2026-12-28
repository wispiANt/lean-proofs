module

public import FixedProof.Corner.CalcSolve
public import FixedProof.Corner.CalcRowC

@[expose] public section

/-! Lemma 11 (c): raising `D` moves a radius by `O((D' - D) |1 - l|)`. -/
open Finset
namespace Corner

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **raising `D`**, for one sequence -/
theorem raise_gen (r : ℕ) (K K₂ M : ℝ) (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (P : Dat r) (s : ℕ) (D D' : ℝ) (a : ℕ → ℝ) (c : ℝ),
    Pro K K₂ P s D a c → Cmp K₂ P s D a c → WF K P s D' → Nb M P s D' c → D ≤ D' → D' ≤ D + P.h → A * P.h ≤ 1 → 2 * M * P.h ≤ 1 →
    2 * (K₂ * (A * ((D' - D) / P.w)) * P.Qp s D a c + 3 * P.ta s D c) ≤ 3 * P.W s D c →
    ∃ c', |c' - c| ≤ 2 * (K₂ * (A * ((D' - D) / P.w)) * P.Qp s D a c + 3 * P.ta s D c) / P.W s D c ∧
      P.F s D' c' = ∑ j ∈ range (s + 1), P.W s D' j * a j := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  obtain ⟨Cs, hCs, HS⟩ := shift_D q0 q3
  set c₁ := 4 * r + Cs with hc₁
  have c13 : 3 ≤ c₁ := by rw [hc₁]; linarith
  refine ⟨2 * c₁ + 2 * (c₁ ^ 2 + Cs), by nlinarith, fun P s D D' a c pa ca wf' nb hD hD' hA hM hsmall => ?_⟩
  set A := 2 * c₁ + 2 * (c₁ ^ 2 + Cs) with hAdef
  have wf := pa.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have et0 := wf.et0
  have S := wf.S; have S' := wf'.S
  set Δ := D' - D with hΔ
  have Δ0 : 0 ≤ Δ := by linarith
  have Δh : Δ ≤ P.h := by linarith
  have eD : D' = D + Δ := by ring
  set N := ((P.n - s : ℕ) : ℝ) with hN
  have N2 := wf.N2
  have iN : 1 / N ≤ 2 * (1 / P.w) := by
    calc 1 / N ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) N2
      _ = _ := by field_simp
  have v3 : 0 < 1 - 1 / (r:ℝ) := by linarith
  have v2 : 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 2 * r := by
    have : 1 / 2 ≤ 1 - 1 / (r:ℝ) := by linarith
    calc 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 1 / (1 / (r:ℝ) * (1 / 2)) := by gcongr
      _ = _ := by field_simp
  set I := Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) with hI
  set f0' := f0 s (P.n - s : ℕ) D'
  set f0d := f0 s (P.n - s : ℕ) D
  set f1' := f1 s (P.n - s : ℕ) D'
  set f1d := f1 s (P.n - s : ℕ) D
  have iw : 0 < 1 / P.w := by positivity
  have small1 : K * P.h + (Δ + 1) * (1 / P.w) ≤ 1 := by
    have := sm.Kh; have := sm.iw2; have := sm.h1
    have q1 : (1:ℝ) / r / 100 ≤ 1 / 300 := by linarith
    nlinarith
  have bd : ∀ y ∈ I, |f0' y - f0d y| ≤ c₁ * (Δ / P.w) ∧ |f1' y - f1d y| ≤ Cs * (Δ / P.w) * (1 / P.w) := fun y hy => by
    have w1 := (wf.wide y hy).2.2
    have w2 := (wf'.wide y hy).2.2
    rw [eD] at w2
    obtain ⟨b1, b2⟩ := HS (K * P.h) D Δ y P.w s (P.n - s) sm.Kh sm.w6 N2 Δ0 w1 w2
    rw [← eD] at b1 b2
    constructor
    · have m1 : Δ * (1 / N) / (1 / r * (1 - 1 / r)) ≤ 4 * r * (Δ / P.w) := by
        rw [div_eq_mul_one_div]
        calc Δ * (1 / N) * (1 / (1 / (r:ℝ) * (1 - 1 / r))) ≤ Δ * (2 * (1 / P.w)) * (2 * r) := by gcongr
          _ = _ := by ring
      have m0 : 0 ≤ Δ * (1 / N) / (1 / r * (1 - 1 / r)) := by positivity
      have m2 : Cs * (Δ * (1 / P.w)) * (K * P.h + (Δ + 1) * (1 / P.w)) ≤ Cs * (Δ / P.w) := by
        have dw : Δ / P.w = Δ * (1 / P.w) := by ring
        rw [dw]
        calc _ ≤ Cs * (Δ * (1 / P.w)) * 1 := mul_le_mul_of_nonneg_left small1 (by positivity)
          _ = _ := mul_one _
      have b1 := abs_le.1 b1
      rw [abs_le, hc₁]; constructor <;> nlinarith
    · rw [div_eq_mul_one_div]; exact b2
  -- `ψ = W' / W` normalised at `c`
  have mc := wf.mem c (pa.hz.trans (by linarith))
  have cI : c ∈ I := S.mem_z mc
  have Wc := S.pos _ cI; have Wc' := S'.pos _ cI
  set ψc := P.W s D' c / P.W s D c with hψc
  have ψc0 : 0 < ψc := div_pos Wc' Wc
  set g : ℝ → ℝ := fun y => P.W s D' y / P.W s D y / ψc with hg
  set g1 : ℝ → ℝ := fun y => g y * (f0' y - f0d y) with hg1
  set g2 : ℝ → ℝ := fun y => g y * ((f0' y - f0d y) ^ 2 + (f1' y - f1d y)) with hg2
  have dg : ∀ y ∈ I, HasDerivAt g (g1 y) y := fun y hy => by
    have p := S.pos _ hy
    refine ((((S'.dW y hy).fun_div (S.dW y hy) p.ne')).div_const ψc).congr_deriv ?_
    simp only [hg1, hg]; field_simp
  have dg1 : ∀ y ∈ I, HasDerivAt g1 (g2 y) y := fun y hy => by
    refine ((dg y hy).fun_mul ((S'.d1 y hy).fun_sub (S.d1 y hy))).congr_deriv ?_
    simp only [hg1, hg2]; ring
  -- `g ≤ 2` on `I`
  have gpos : ∀ y ∈ I, 0 < g y := fun y hy => div_pos (div_pos (S'.pos _ hy) (S.pos _ hy)) ψc0
  have g2b : ∀ y ∈ I, g y ≤ 2 := fun y hy => by
    have far : |y - c| ≤ 4 * P.w := by
      have := (abs_le.1 pa.hz); have := wf.tw; have := hy.1; have := hy.2
      have : (P.t:ℝ) / (16 * r) ≤ P.t := div_le_self (Nat.cast_nonneg _) (by nlinarith)
      have et3 : 3 * P.et * P.t ≤ 1 * P.t := mul_le_mul_of_nonneg_right (by linarith [sm.e2]) (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have L : ∀ u ∈ I, HasDerivAt (fun u => Real.log (P.W s D' u) - Real.log (P.W s D u)) (f0' u - f0d u) u :=
      fun u hu => (S'.dlog hu).fun_sub (S.dlog hu)
    have key : |(Real.log (P.W s D' y) - Real.log (P.W s D y)) - (Real.log (P.W s D' c) - Real.log (P.W s D c))| ≤ c₁ * (Δ / P.w) * |y - c| := by
      rcases le_total y c with h | h
      · have := S.mvt L hy cI (fun u hu => (bd u ⟨hy.1.trans_le hu.1, hu.2.trans_lt cI.2⟩).1) h
        rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (by linarith : 0 ≤ c - y)]; exact this
      · have := S.mvt L cI hy (fun u hu => (bd u ⟨cI.1.trans_le hu.1, hu.2.trans_lt hy.2⟩).1) h
        rw [abs_of_nonneg (by linarith : 0 ≤ y - c)]; exact this
    have k2 : c₁ * (Δ / P.w) * |y - c| ≤ 4 * c₁ * Δ := by
      calc _ ≤ c₁ * (Δ / P.w) * (4 * P.w) := by gcongr
        _ = _ := by field_simp
    have k3 : 8 * c₁ * Δ ≤ 1 := by
      have : 8 * c₁ ≤ A := by rw [hAdef]; nlinarith
      calc 8 * c₁ * Δ ≤ A * P.h := mul_le_mul this Δh Δ0 (by linarith)
        _ ≤ 1 := hA
    have eg : g y = Real.exp ((Real.log (P.W s D' y) - Real.log (P.W s D y)) - (Real.log (P.W s D' c) - Real.log (P.W s D c))) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (S'.pos _ hy), Real.exp_log (S.pos _ hy), Real.exp_log Wc', Real.exp_log Wc]
    have := exp_sub_one_le (x := (Real.log (P.W s D' y) - Real.log (P.W s D y)) - (Real.log (P.W s D' c) - Real.log (P.W s D c)))
      (key.trans (k2.trans (by linarith)))
    rw [← eg] at this
    have := (abs_le.1 this).2
    linarith
  set δ₀ := 2 * c₁ * (Δ / P.w) with hδ₀
  set δ₂ := 2 * (c₁ ^ 2 + Cs) * (Δ / P.w) * (1 / P.w) with hδ₂
  have Dw0 : 0 ≤ Δ / P.w := by positivity
  have g1b : ∀ y ∈ I, |g1 y| ≤ δ₀ := fun y hy => by
    rw [hg1, abs_mul, abs_of_pos (gpos y hy)]
    calc _ ≤ 2 * (c₁ * (Δ / P.w)) := mul_le_mul (g2b y hy) (bd y hy).1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have g2b' : ∀ y ∈ I, |g2 y| ≤ δ₂ := fun y hy => by
    rw [hg2, abs_mul, abs_of_pos (gpos y hy)]
    have b := bd y hy
    have Δw : Δ / P.w ≤ 1 / P.w := by gcongr; linarith [sm.h1]
    have x1 : |(f0' y - f0d y) ^ 2 + (f1' y - f1d y)| ≤ (c₁ ^ 2 + Cs) * (Δ / P.w) * (1 / P.w) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow]
      have : |f0' y - f0d y| ^ 2 ≤ (c₁ * (Δ / P.w)) ^ 2 := by gcongr; exact b.1
      have : (c₁ * (Δ / P.w)) ^ 2 ≤ c₁ ^ 2 * (Δ / P.w) * (1 / P.w) := by
        rw [mul_pow, sq (Δ / P.w), ← mul_assoc]; gcongr
      nlinarith [b.2]
    calc _ ≤ 2 * ((c₁ ^ 2 + Cs) * (Δ / P.w) * (1 / P.w)) := mul_le_mul (g2b y hy) x1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hδ : δ₀ + 0 / P.h ≤ A * (Δ / P.w) := by rw [zero_div, add_zero, hδ₀, hAdef]; nlinarith
  have hδ2 : δ₂ ≤ A * (Δ / P.w) * P.h := by
    rw [hδ₂]
    have : 1 / P.w ≤ P.h := sm.iw2.trans (by linarith)
    calc _ ≤ 2 * (c₁ ^ 2 + Cs) * (Δ / P.w) * P.h := by gcongr
      _ ≤ _ := by gcongr; rw [hAdef]; nlinarith
  have hB := (wf.mem (P.x s + 6 * P.et * P.t) (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)])).2
  have sub : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ∈ I := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the low ranks
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk pa.hz
  have lowD := wf.low pa.lo pa.hz
  have lowD' := wf'.low pa.lo pa.hz
  have Wn : ∀ j : ℕ, (j:ℝ) ≤ P.x s + 6 * P.et * P.t → 0 < P.W s D j ∧ 0 < P.W s D' j := fun j hj =>
    ⟨wf.Wpos (Nat.cast_nonneg j) hj, wf'.Wpos (Nat.cast_nonneg j) hj⟩
  have θb : ∑ j ∈ range (⌈c⌉₊ - P.tt), P.W s D j * |g j - g ⌈c⌉₊| ≤ 3 * P.ta s D c := by
    have t6 := wf.t6; have t3 := P.t3'
    have kI : (⌈c⌉₊:ℝ) ∈ I := sub _ ⟨by linarith [(abs_le.1 a5).1], by linarith [(abs_le.1 a5).2]⟩
    have gk := g2b _ kI; have gk0 := gpos _ kI
    have e1 : ∀ j ∈ range (⌈c⌉₊ - P.tt), P.W s D j * |g j - g ⌈c⌉₊| ≤ P.W s D' j / ψc + 2 * P.W s D j := fun j hj => by
      have h := mem_range.1 hj
      have hj1 : (j:ℝ) ≤ ⌈c⌉₊ := by exact_mod_cast (by omega : j ≤ ⌈c⌉₊)
      obtain ⟨p1, p2⟩ := Wn j (by linarith [(abs_le.1 a5).2])
      have gj : 0 ≤ g j := by positivity
      have : |g j - g ⌈c⌉₊| ≤ g j + 2 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ P.W s D j * (g j + 2) := by gcongr
        _ = _ := by rw [hg]; field_simp
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib, ← sum_div, ← mul_sum]
    have t1 : (∑ j ∈ range (⌈c⌉₊ - P.tt), P.W s D' j) / ψc ≤ P.ta s D' c / ψc := by gcongr
    have t2 : P.ta s D' c / ψc = P.ta s D c := by
      rw [Dat.ta, Dat.ta, hψc]; field_simp
    linarith
  have cmp := ca.c1 g g1 g2 δ₀ 0 δ₂ (A * (Δ / P.w)) (3 * P.ta s D c) (by positivity) le_rfl (by positivity) hδ hδ2
    (fun y hy => dg y (sub y hy)) (fun y hy => dg1 y (sub y hy)) (fun y hy _ => by rw [zero_mul, add_zero]; exact g1b y (sub y hy))
    (fun y hy _ => (g1b y (sub y hy)).trans (by have h := hδ; rw [zero_div, add_zero] at h; exact h)) (fun y hy _ => g2b' y (sub y hy)) θb
  -- back to `W'`
  have s1 : ∑ j ∈ range (s + 1), P.W s D j * a j * g j = (∑ j ∈ range (s + 1), P.W s D' j * a j) / ψc := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : P.x s + 2 * P.et * P.t < j
    · rw [pa.top j h]; ring
    · have p := (Wn j (by linarith)).1
      rw [hg]; field_simp
  have s2 : lat P.t (fun y => P.W s D y * g y) c = P.F s D' c / ψc := by
    rw [Dat.F, sum_div]
    refine sum_congr rfl fun l hl => ?_
    have p := S.pos _ (S.mem_l mc (Nat.le_of_lt (mem_range.1 hl)))
    show P.W s D (c - l) * g (c - l) = _
    rw [hg]; field_simp
  rw [s1, s2, ← sub_div, abs_div, abs_of_pos ψc0, div_le_iff₀ ψc0] at cmp
  set E := K₂ * (A * (Δ / P.w)) * P.Qp s D a c + 3 * P.ta s D c with hE
  have cmp' : |∑ j ∈ range (s + 1), P.W s D' j * a j - P.F s D' c| ≤ 2 * E / P.W s D c * P.W s D' c / 2 := by
    refine cmp.trans (le_of_eq ?_)
    rw [hE, hψc, Dat.Qp]; field_simp
  have E0 : 0 ≤ 2 * E / P.W s D c := by
    have := (abs_nonneg _).trans cmp'
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg Wc'
    linarith
  obtain ⟨c', h1, h2⟩ := nb.solve hM E0 (by rw [div_le_iff₀ Wc]; linarith) cmp'
  exact ⟨c', h1, h2⟩
end Corner
