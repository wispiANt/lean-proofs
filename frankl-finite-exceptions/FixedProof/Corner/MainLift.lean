module

public import FixedProof.Corner.MainStep

@[expose] public section

/-! The lifts of the templates change little when labels are given away. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

theorem W_DD {m : ℕ} {D₁ D₂ y : ℝ} (hw₁ : P.Win m D₁) (hw₂ : P.Win m D₂) (hd : |D₁ - D₂| ≤ P.h) (hy : P.Rk m y) :
    P.W m D₁ y ≤ 2 * P.W m D₂ y := by
  have hs : |y - y| ≤ 3 := by simp
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  have hc := E.Ce'
  have p1 := E.K.Wpos hw₁ hy
  have p2 := E.K.Wpos hw₂ hy
  rcases le_total D₁ D₂ with h | h
  · have h3 := (abs_le.mp (E.K.near hw₁ hw₂ (Or.inl rfl) h (by linarith) hy hs)).1
    rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ p1] at h3
    have := mul_le_mul_of_nonneg_right hc p1.le
    linarith
  · have h3 := (abs_le.mp (E.K.near hw₂ hw₁ (Or.inl rfl) h (by linarith) hy hs)).2
    rw [sub_le_iff_le_add, div_le_iff₀ p2] at h3
    have := mul_le_mul_of_nonneg_right hc p2.le
    linarith

/-- masses for two close parameters -/
theorem mass_DD {m : ℕ} {D₁ D₂ y : ℝ} (hw₁ : P.Win m D₁) (hw₂ : P.Win m D₂) (hd : |D₁ - D₂| ≤ P.h) (hy : P.Rk m y)
    (hy1 : P.x m - P.et * P.t ≤ y) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset)
    (hs : ∀ I ∈ T, (I.card : ℝ) ≤ P.x m + 2 * P.et * P.t) :
    P.mass m D₁ T ≤ 2 * P.mass m D₂ T + P.chi * P.W m D₁ y := by
  rw [mass_eq P m D₁ hT, mass_eq P m D₂ hT]
  have hyx := (abs_le.mp hy).2
  have ett := E.ett
  have p0 : ∀ j : ℕ, ¬ (j:ℝ) ≤ P.x m + 2 * P.et * P.t → prop m T j = 0 := fun j hj => prop_zero fun I hI he => hj (by
    rw [← he]; exact hs I hI)
  have W0 : ∀ {D : ℝ}, P.Win m D → ∀ j : ℕ, (j:ℝ) ≤ P.x m + 2 * P.et * P.t → 0 < P.W m D j := fun hw j hj =>
    E.Wlow hw (Nat.cast_nonneg _) (by linarith)
  have key : ∀ j ∈ range (m + 1), P.W m D₁ j * prop m T j ≤ 2 * (P.W m D₂ j * prop m T j) +
      if (j:ℝ) < y - P.et * P.t then P.W m D₁ j else 0 := fun j _ => by
    by_cases hj : (j:ℝ) ≤ P.x m + 2 * P.et * P.t
    · have w1 := W0 hw₁ j hj
      have w2 := W0 hw₂ j hj
      have q0 := prop_nonneg m T j
      have q1 := prop_le_one hT j
      split
      · have := mul_le_of_le_one_right w1.le q1
        have : 0 ≤ P.W m D₂ j * prop m T j := by positivity
        linarith
      · rename_i h; push Not at h
        have := mul_le_mul_of_nonneg_right (E.W_DD hw₁ hw₂ hd (abs_le.mpr ⟨by linarith, by linarith⟩ : P.Rk m j)) q0
        linarith
    · rw [p0 j hj]
      split
      · rename_i h; exact absurd (by linarith : (j:ℝ) ≤ P.x m + 2 * P.et * P.t) hj
      · simp
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  exact add_le_add le_rfl (E.K.low hw₁ hy)

theorem L_small : P.L ≤ 9 / 1000 := by
  have h1 := E.N.L_le; have h2 := E.rh; linarith

variable {x : Nd r} (hx : P.Ok x)
include hx

theorem lift_step (hD1 : x.D ≤ P.d + P.h) (i l : Fin r) :
    dd (lift P.n P.d x.m (x.S l)) (lift P.n P.d (P.child κ x i).m ((P.child κ x i).S l)) ≤
      (216 * r * (P.h * P.ll x l) + 6 * P.chi) * (lift P.n P.d x.m (x.S l)).card := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  have hwD := E.win_pred hx
  have hz := E.rk_z hx l
  have hXz := E.X_z' hx l
  have hl := E.ll_mem hx l
  have hee := E.abs_e hx l
  obtain ⟨hR, hRX⟩ := E.node hx hs l
  have hdom := hx.tm.dom l
  have hsub := hx.tm.sub l
  have hsz := hx.size l
  have hXR := hx.rX l
  have hS : (P.child κ x i).S l = if l = i then plus s (x.S l) else minus s (x.S l) := by
    change (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [hs1]
  have hm' : (P.child κ x i).m = s := hs1
  rw [hs1] at hwD hz
  rw [hS, hm', hs]
  rw [hs] at hdom hsub hsz hXR
  have hwd : P.Win s P.d := E.win_d hwD.1
  have hc := E.Cchi'
  have hchi0 := E.N.chi0
  have ett := E.ett
  have hq := P.r_inv
  have L0 := E.N.L0
  have Ls := E.L_small
  have hxs := P.x_succ s
  obtain ⟨X1, X2⟩ := abs_le.mp hXR
  obtain ⟨Z1, Z2⟩ := abs_le.mp hXz
  have hY : P.Rk s (P.XX x l) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY1 : P.x s - P.et * P.t ≤ P.XX x l := by linarith
  have hsm := E.win_le hwd
  have hDd : |x.D - P.d| ≤ P.h := by rw [abs_of_nonneg (by linarith [hx.D0])]; linarith
  have hdD : |(P.d:ℝ) - x.D| ≤ P.h := by rw [abs_sub_comm]; exact hDd
  -- sizes
  have sz1 : ∀ I ∈ minus s (x.S l), (I.card : ℝ) ≤ P.x s + 2 * P.et * P.t := fun I hI => by
    have := hsz I (mem_filter.mp hI).2; linarith
  have hsd : ∀ I ∈ minus s (x.S l), I.card ≤ P.d := fun I hI => by
    have h1 := sz1 I hI
    have h2 := (E.x_le hwd).1
    have h3 := (E.room hwd).2.1
    have : (I.card : ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  have hpm := plus_minus hdom hsub
  obtain ⟨R, hRd⟩ : ∃ R, R = minus s (x.S l) \ plus s (x.S l) := ⟨_, rfl⟩
  have hRm : R ⊆ minus s (x.S l) := hRd ▸ sdiff_subset
  have hRs := hRm.trans (minus_sub _ _)
  -- masses at `x.D`
  have m1 : P.F s x.D (P.zz x l) = P.mass s x.D (minus s (x.S l)) := by rw [hR.hz, mass_eq P s _ (minus_sub _ _)]
  have m2 : P.F s x.D (P.zz x l - P.ll x l) = P.mass s x.D (plus s (x.S l)) := by rw [hR.hl, mass_eq P s _ (plus_sub _ _)]
  have m3 : P.mass s x.D R = P.F s x.D (P.zz x l) - P.F s x.D (P.zz x l - P.ll x l) := by
    rw [m1, m2, hRd]
    unfold Dat.mass
    rw [← sum_sdiff hpm]; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = P.F s x.D (P.zz x l) := ⟨_, rfl⟩
  have Φ0 : 0 < Φ := hΦ ▸ E.Fpos hwD hz
  have m4 : P.mass s x.D R ≤ 2 * P.L * P.ll x l * Φ := by
    rw [m3, ← hΦ]
    have h1 := (E.growth hwD hR.rl hz (by linarith [hl.1])).2
    rw [← hΦ, sub_sub_cancel] at h1
    obtain ⟨g, hg⟩ : ∃ g, g = 2 * P.L * P.ll x l := ⟨_, rfl⟩
    rw [← hg] at h1 ⊢
    have h2 := Real.add_one_le_exp (-g)
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-g)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 Φ0.le
    linarith
  have wx : P.W s x.D (P.XX x l) ≤ Φ / 4 := by
    have h1 := (E.W_LF hwD hY).1
    have h2 : P.F s x.D (P.XX x l) ≤ 2 * Φ := by
      have hz2 : P.Rk s (P.zz x l + 1.1) := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 := E.F_le hwD hY hz2 (by linarith)
      have h4 := (E.growth hwD hz hz2 (by linarith)).2
      rw [← hΦ, add_sub_cancel_left] at h4
      have h5 : Real.exp (2 * P.L * 1.1) ≤ 2 := by
        have h6 : 2 * P.L * 1.1 ≤ 1 / 2 := by linarith
        have h7 := Real.add_one_le_exp (-(2 * P.L * 1.1))
        rw [Real.exp_neg] at h7
        have h8 : (Real.exp (2 * P.L * 1.1)) * (Real.exp (2 * P.L * 1.1))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        have h9 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ (Real.exp (2 * P.L * 1.1))⁻¹ by linarith) (Real.exp_pos (2 * P.L * 1.1)).le
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 Φ0.le
      linarith
    have h3 : P.L * P.F s x.D (P.XX x l) ≤ 9 / 1000 * (2 * Φ) := by
      have := E.Fpos hwD hY; gcongr
    linarith
  have wd : P.W s P.d (P.XX x l) ≤ Φ / 2 := by have := E.W_DD hwd hwD hdD hY; linarith
  have q1 := E.mass_DD hwd hwD hdD hY hY1 hRs fun I hI => sz1 I (hRm hI)
  have q2 := E.mass_DD hwD hwd hDd hY hY1 (minus_sub _ _) sz1
  rw [mass_card P hsm hRs fun I hI => hsd I (hRm hI)] at q1
  rw [mass_card P hsm (minus_sub _ _) hsd, ← m1, ← hΦ, lift_minus] at q2
  -- the difference of the lifts
  have d1 : lift P.n P.d s (x.S l) \ lift P.n P.d (s + 1) (x.S l) ⊆ lift P.n P.d s R := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hA
    rw [mem_lift_succ hdom hsub] at h2
    push Not at h2
    have h3 := (h2 h1).2
    have h4 : A ∈ lift P.n P.d s (minus s (x.S l)) := by rwa [lift_minus]
    rw [hRd]
    exact mem_lift.mpr ⟨(mem_lift.mp h1).1, mem_sdiff.mpr ⟨(mem_lift.mp h4).2, fun h => h3 (mem_lift.mpr ⟨(mem_lift.mp h1).1, h⟩)⟩⟩
  have d2 : lift P.n P.d (s + 1) (x.S l) ⊆ lift P.n P.d s (x.S l) := fun A hA => ((mem_lift_succ hdom hsub).mp hA).1
  have hq : dd (lift P.n P.d (s + 1) (x.S l)) (lift P.n P.d s (if l = i then plus s (x.S l) else minus s (x.S l))) ≤ (lift P.n P.d s R).card := by
    unfold dd
    split
    · have e1 : lift P.n P.d s (plus s (x.S l)) \ lift P.n P.d (s + 1) (x.S l) = ∅ := sdiff_eq_empty_iff_subset.mpr fun A hA =>
        (mem_lift_succ hdom hsub).mpr ⟨by
          rw [← lift_minus]; exact mem_lift.mpr ⟨(mem_lift.mp hA).1, hpm (mem_lift.mp hA).2⟩, fun _ => hA⟩
      rw [e1, card_empty, Nat.cast_zero, add_zero]
      refine Nat.cast_le.mpr (card_le_card fun A hA => ?_)
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hA
      have h4 : A ∈ lift P.n P.d s (minus s (x.S l)) := by rw [lift_minus]; exact d2 h1
      rw [hRd]
      exact mem_lift.mpr ⟨(mem_lift.mp h1).1, mem_sdiff.mpr ⟨(mem_lift.mp h4).2, fun h => h2 (mem_lift.mpr ⟨(mem_lift.mp h1).1, h⟩)⟩⟩
    · rw [lift_minus, sdiff_eq_empty_iff_subset.mpr d2, card_empty, Nat.cast_zero, zero_add]
      exact Nat.cast_le.mpr (card_le_card d1)
  have q3 : ((lift P.n P.d s (x.S l)).card : ℝ) ≤ (lift P.n P.d (s + 1) (x.S l)).card + (lift P.n P.d s R).card := by
    have h1 := card_le_card_sdiff_add_card (s := lift P.n P.d s (x.S l)) (t := lift P.n P.d (s + 1) (x.S l))
    have h2 := card_le_card d1
    exact_mod_cast (by omega : (lift P.n P.d s (x.S l)).card ≤ (lift P.n P.d (s + 1) (x.S l)).card + (lift P.n P.d s R).card)
  refine hq.trans ?_
  have hx1 := E.N.chi1
  have hLl : P.L * P.ll x l ≤ 9 * r * (P.h * P.ll x l) := by
    calc _ ≤ (9 * r * P.h) * P.ll x l := mul_le_mul_of_nonneg_right E.N.L_le hl.1
      _ = _ := by ring
  have hLs : P.L * P.ll x l ≤ 9 / 1000 * 1.1 := mul_le_mul Ls (by linarith) hl.1 (by norm_num)
  have hLl0 : 0 ≤ P.L * P.ll x l := mul_nonneg L0.le hl.1
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * (P.L * P.ll x l) + P.chi / 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; linarith
  have u1 : u ≤ 1 / 20 := by rw [hu]; linarith
  have t1 : P.chi * P.W s P.d (P.XX x l) ≤ P.chi * (Φ / 2) := mul_le_mul_of_nonneg_left wd hchi0.le
  have t2 : P.chi * P.W s x.D (P.XX x l) ≤ 1 / 100 * (Φ / 4) := mul_le_mul hx1 wx (E.K.Wpos hwD hY).le (by norm_num)
  have q4 : ((lift P.n P.d s R).card : ℝ) ≤ u * Φ := by rw [hu]; linarith
  have q5 : Φ ≤ 3 * (lift P.n P.d s (x.S l)).card := by linarith
  have q6 : u * Φ ≤ u * (3 * ((lift P.n P.d (s + 1) (x.S l)).card + (lift P.n P.d s R).card)) := mul_le_mul_of_nonneg_left (by linarith) u0
  have q7 : u * (lift P.n P.d s R).card ≤ 1 / 20 * (lift P.n P.d s R).card := mul_le_mul_of_nonneg_right u1 (Nat.cast_nonneg _)
  have q8 : ((lift P.n P.d s R).card : ℝ) ≤ 6 * u * (lift P.n P.d (s + 1) (x.S l)).card := by linarith
  refine q8.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [hu]; linarith

end Env
end Corner
