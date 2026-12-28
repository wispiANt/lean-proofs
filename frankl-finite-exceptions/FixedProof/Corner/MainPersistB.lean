module

public import FixedProof.Corner.MainPersist

@[expose] public section

/-! Lemma 17: if all drops at a node are close to `1`, then they are large at all children. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

open Classical in
theorem term_num {W q1 q2 q3 q4 b β η : ℝ} {low : Prop} (w : 0 ≤ W) (p2 : 0 ≤ q2) (p12 : q2 ≤ q1) (p1 : q1 ≤ 1) (p4 : 0 ≤ q4)
    (p34 : q4 ≤ q3) (p3 : q3 ≤ 1) (p23 : q2 ≤ q3) (c0 : 0 ≤ b) (c1 : b ≤ 1) (β0 : 0 ≤ β) (β1 : β ≤ 1) (hη : 0 ≤ η)
    (h : ¬ low → |b - β| ≤ 5 * η) :
    W * ((1 - b) * q1 + b * q2) - W * ((1 - b) * q3 + b * q4) ≤
      (1 - β + 5 * η) * (W * (q1 - q2)) + (β + 5 * η) * (W * (q3 - q4)) + if low then W else 0 := by
  have a0 : 0 ≤ q1 - q2 := by linarith
  have a1 : 0 ≤ q3 - q4 := by linarith
  have h1 : ((1 - b) * q1 + b * q2) - ((1 - b) * q3 + b * q4) ≤ (1 - b) * (q1 - q2) + b * (q3 - q4) := by
    have h2 := mul_le_mul_of_nonneg_left p23 (show 0 ≤ 1 - b by linarith)
    have h3 := mul_le_mul_of_nonneg_left p23 c0
    linarith
  split
  · have h2 : (1 - b) * (q1 - q2) + b * (q3 - q4) ≤ 1 := by
      have h3 : (1 - b) * (q1 - q2) ≤ (1 - b) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : b * (q3 - q4) ≤ b * 1 := mul_le_mul_of_nonneg_left (by linarith) c0
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) w
    have h4 : 0 ≤ (1 - β + 5 * η) * (W * (q1 - q2)) := mul_nonneg (by linarith) (mul_nonneg w a0)
    have h5 : 0 ≤ (β + 5 * η) * (W * (q3 - q4)) := mul_nonneg (by linarith) (mul_nonneg w a1)
    linarith
  · rename_i hl
    obtain ⟨v1, v2⟩ := abs_le.mp (h hl)
    have h3 : (1 - b) * (q1 - q2) ≤ (1 - β + 5 * η) * (q1 - q2) := mul_le_mul_of_nonneg_right (by linarith) a0
    have h4 : b * (q3 - q4) ≤ (β + 5 * η) * (q3 - q4) := mul_le_mul_of_nonneg_right (by linarith) a1
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h3 h4)) w
    linarith

namespace Env
variable (E : Env δ C P)
include E

/-- the last influence of the row `l` at a node, as a sum -/
theorem infl {c : Nd r} (hc : P.Ok c) {s : ℕ} (hs : c.m = s + 1) (l : Fin r) :
    ∑ j ∈ range (s + 1), P.W s c.D j * (prop s (minus s (c.S l)) j - prop s (plus s (c.S l)) j) =
      P.F s c.D (P.zz c l) - P.F s c.D (P.zz c l - P.ll c l) := by
  have h1 := (E.node hc hs l).1
  rw [h1.hz, h1.hl, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 800000 in
theorem persist {x : Nd r} (hx : P.Ok x) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hc : ∀ i, P.Ok (P.child κ x i)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : 1000 * r * θ ≤ 1) (hd : 10000 * r * (C * δ) ≤ 1) (he : ∀ l, 1 - P.ll x l ≤ θ) (i l : Fin r) : 3 / 4 ≤ P.ll (P.child κ x i) l := by
  classical
  obtain ⟨i', hi'⟩ : ∃ i' : Fin r, l ≠ i' := by
    have : 1 < Fintype.card (Fin r) := by rw [Fintype.card_fin]; have := P.r3; omega
    obtain ⟨i', h⟩ := Fintype.exists_ne_of_one_lt_card this l
    exact ⟨i', h.symm⟩
  obtain ⟨u, hu⟩ : ∃ u, x.m = u + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hm : ∀ i, (P.child κ x i).m = u := fun i => by change x.m - 1 = u; omega
  obtain ⟨s, hs⟩ : ∃ s, u = s + 1 := ⟨u - 1, by have := (hc l).m1; rw [hm] at this; omega⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = x.D + κ * P.h * P.pp x := ⟨_, rfl⟩
  have hDc : ∀ i, (P.child κ x i).D = D' := fun i => hD'.symm
  -- the two children
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = P.child κ x i' := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = P.child κ x l := ⟨_, rfl⟩
  have k₁ : P.Ok c₁ := hc₁ ▸ hc i'
  have k₂ : P.Ok c₂ := hc₂ ▸ hc l
  have S₁ : c₁.S l = minus u (x.S l) := by
    rw [hc₁]; change (if l = i' then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [if_neg hi', hu, Nat.add_sub_cancel]
  have S₂ : c₂.S l = plus u (x.S l) := by
    rw [hc₂]; change (if l = l then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [if_pos rfl, hu, Nat.add_sub_cancel]
  have m₁ : c₁.m = s + 1 := by rw [hc₁, hm, hs]
  have m₂ : c₂.m = s + 1 := by rw [hc₂, hm, hs]
  have D₁ : c₁.D = D' := by rw [hc₁, hDc]
  have D₂ : c₂.D = D' := by rw [hc₂, hDc]
  -- radii
  have hl := E.ll_mem hx l
  have hC0 := E.C0
  have hchi : 0 ≤ C * P.chi := mul_nonneg hC0.le E.N.chi0.le
  have hCc : C * P.chi ≤ C * δ := E.Cchi
  have hCe : C * P.et ≤ C * δ := E.Ce
  have hCe0 : 0 ≤ C * P.et := mul_nonneg hC0.le E.N.et0.le
  have hee : P.et ≤ C * P.et := le_mul_of_one_le_left E.N.et0.le E.K.C1
  have hcc : P.chi ≤ C * P.chi := le_mul_of_one_le_left E.N.chi0.le E.K.C1
  have hCh : C * (κ * P.h * P.pp x) ≤ 1 / 3000 := by
    have h1 : κ * P.h * P.pp x ≤ 1 / 2 * P.h * 2 := by
      have := E.N.h0; have := (E.pp_mem hx).1; have := E.pp2 hx; gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 hC0.le
    have h3 := mul_le_mul_of_nonneg_left E.N.hle hC0.le
    linarith [E.Cd]
  have hCh0 : 0 ≤ C * (κ * P.h * P.pp x) := by have := E.N.h0; have := (E.pp_mem hx).1; positivity
  have heabs : |1 - P.ll x l| ≤ θ + C * P.chi := abs_le.mpr ⟨by linarith, by linarith [he l]⟩
  have herr : C * (κ * P.h * P.pp x) * |1 - P.ll x l| + C * P.chi ≤ θ + 2 * (C * P.chi) := by
    have := mul_le_mul hCh heabs (abs_nonneg _) (by norm_num); linarith
  have w₁ := E.child_X hx hκ hκ1 i' l
  have w₂ := E.child_X hx hκ hκ1 l l
  rw [← hc₁, if_neg hi', D₁, S₁, hu, Nat.add_sub_cancel] at w₁
  rw [← hc₂, if_pos rfl, D₂, S₂, hu, Nat.add_sub_cancel] at w₂
  obtain ⟨a₁, R₁, F₁⟩ := w₁
  obtain ⟨a₂, R₂, F₂⟩ := w₂
  obtain ⟨z, hz⟩ : ∃ z, z = P.XX c₁ l := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = P.XX c₂ l := ⟨_, rfl⟩
  have zR := k₁.rX l
  have yR := k₂.rX l
  rw [← hz] at a₁ R₁ F₁ zR
  rw [← hy] at a₂ R₂ F₂ yR
  rw [m₁] at zR
  rw [m₂] at yR
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * θ + 4 * (C * P.chi) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have hzy : 1 - t ≤ z - y := by
    have h1 := (abs_le.mp (a₁.trans herr)).1
    have h2 := (abs_le.mp (a₂.trans herr)).2
    linarith [he l]
  have hr3 := P.r3'
  have hr0 := P.r0
  have hθ1 : θ ≤ 1 / 3000 := by
    have := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ r from hr3) hθ0; linarith
  have hCc1 := E.Cchi'
  have hCe1 := E.Ce'
  have t1 : t ≤ 1 / 100 := by linarith
  have ett := E.ett
  -- the windows
  have hWu : P.Win u D' := by have := E.win_self k₁; rwa [m₁, D₁, ← hs] at this
  have hWs : P.Win s D' := by have := E.win_pred k₁; rwa [m₁, D₁, Nat.add_sub_cancel] at this
  have L0 := E.N.L0
  have hxs := P.x_succ s
  have hq := P.r_inv
  -- the influence at width `u`
  have hz1 : P.Rk u (z - 1) := by
    rw [hs]; obtain ⟨h1, h2⟩ := abs_le.mp zR
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have W0 := E.K.Wpos hWu R₁
  have low : (1 - (P.chi + 5 * t)) * P.W u D' z ≤ P.mass u D' (minus u (x.S l)) - P.mass u D' (plus u (x.S l)) := by
    rw [← F₁, ← F₂]
    have h1 := (abs_le.mp (E.K.Fstep hWu R₁)).1
    have hz2 : P.Rk u (z - 1 + t) := by
      rw [hs]; obtain ⟨h1, h2⟩ := abs_le.mp zR
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := E.F_le hWu R₂ hz2 (by linarith)
    have h3 := E.F_diff hWu hz2 (l := t) (by rw [add_sub_cancel_right]; exact hz1) t0
    rw [add_sub_cancel_right] at h3
    have h4 : P.W u D' (z - 1 + t) ≤ 1.03 * P.W u D' z := by
      have h5 := (E.W_LF hWu hz2).1
      have h6 := (E.W_LF hWu R₁).2
      have h7 := mul_le_mul_of_nonneg_left (E.F_le hWu hz2 R₁ (by linarith)) L0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 t0
    have h6 := mul_nonneg t0 W0.le
    linarith
  -- in terms of width `s`
  have T₁ := k₁.tm
  have T₂ := k₂.tm
  rw [m₁] at T₁
  rw [m₂] at T₂
  have hsn : s < P.n := by have := (E.room hWs).1; have : (s:ℝ) < P.n := by linarith
                           exact_mod_cast this
  have M₁ := mass_succ P hsn D' T₁ l
  have M₂ := mass_succ P hsn D' T₂ l
  rw [S₁] at M₁
  rw [S₂] at M₂
  rw [hs] at low
  rw [hs] at M₁ M₂
  rw [M₁, M₂, ← sum_sub_distrib] at low
  have hdom := hx.tm.dom l
  have hsub := hx.tm.sub l
  rw [hu, hs] at hdom hsub
  have swap := plus_minus_swap hdom hsub
  have I₁ := E.infl k₁ m₁ l
  have I₂ := E.infl k₂ m₂ l
  have N₁ := (E.node k₁ m₁ l).1
  have N₂ := (E.node k₂ m₂ l).1
  have L₁ := E.ll_mem k₁ l
  have L₂ := E.ll_mem k₂ l
  have Z₁ := E.X_z' k₁ l
  have Z₂ := E.X_z' k₂ l
  have A₁ := E.abs_e k₁ l
  have A₂ := E.abs_e k₂ l
  rw [← hz] at Z₁
  rw [← hy] at Z₂
  rw [S₁, D₁, hs] at I₁ N₁
  rw [S₂, D₂, hs] at I₂ N₂
  obtain ⟨z₁, hz₁⟩ : ∃ q, q = P.zz c₁ l := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ q, q = P.zz c₂ l := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ q, q = P.ll c₁ l := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ q, q = P.ll c₂ l := ⟨_, rfl⟩
  rw [← hz₁, ← hl₁] at I₁ N₁
  rw [← hz₂, ← hl₂] at I₂ N₂
  rw [← hl₁] at L₁
  rw [← hl₂] at L₂
  rw [← hz₁] at Z₁
  rw [← hz₂] at Z₂
  obtain ⟨X, hX⟩ : ∃ X, X = P.F s D' z₁ - P.F s D' (z₁ - l₁) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P.F s D' z₂ - P.F s D' (z₂ - l₂) := ⟨_, rfl⟩
  rw [← hX] at I₁
  rw [← hY] at I₂
  rw [hs] at W0 R₁
  obtain ⟨B₁, B₂⟩ := abs_le.mp (Z₁.trans (add_le_add_left A₁ _))
  obtain ⟨B₃, B₄⟩ := abs_le.mp (Z₂.trans (add_le_add_left A₂ _))
  obtain ⟨B₅, B₆⟩ := abs_le.mp zR
  obtain ⟨B₇, B₈⟩ := abs_le.mp yR
  have hzy2 : z - y ≤ 1.1 := by
    have h1 := (abs_le.mp (a₁.trans herr)).2
    have h2 := (abs_le.mp (a₂.trans herr)).1
    linarith
  have hWu' : P.Win (s + 1) D' := hs ▸ hWu
  have nr : ∀ q, |q - z| ≤ 3 → P.W s D' q ≤ (1 + C * P.et) * P.W (s + 1) D' z := fun q hq => by
    have h1 := (abs_le.mp (E.K.near hWu' hWs (Or.inr (Or.inr rfl)) le_rfl (by linarith [E.N.h0]) R₁ hq)).2
    rw [sub_le_iff_le_add, div_le_iff₀ W0] at h1
    linarith
  have W₁ := nr z₁ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have W₂ := nr z₂ (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = P.W (s + 1) D' z := ⟨_, rfl⟩
  rw [← hW] at W₁ W₂ W0 low
  obtain ⟨e, hedef⟩ : ∃ e, e = 2 * (C * P.et) + 4 * (C * P.chi) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [hedef]; positivity
  have up : ∀ q v : ℝ, P.F s D' q - P.F s D' (q - v) ≤ (1 + 3 * (C * P.chi)) * P.W s D' q → P.W s D' q ≤ (1 + C * P.et) * W →
      P.F s D' q - P.F s D' (q - v) ≤ (1 + e) * W := fun q v h1 h2 => by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ W0.le
    have : C * P.chi * (C * P.et) ≤ C * P.chi * (1 / 3) := mul_le_mul_of_nonneg_left (by linarith) hchi
    rw [hedef]; linarith
  have R1 : P.Rk s (z₁ - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have R2 : P.Rk s (z₂ - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have Xup : X ≤ (1 + e) * W := hX ▸ up _ _ (E.F_diff_le hWs N₁.rz R1 N₁.rl L₁.2) W₁
  have Yup : Y ≤ (1 + e) * W := hY ▸ up _ _ (E.F_diff_le hWs N₂.rz R2 N₂.rl L₂.2) W₂
  obtain ⟨β, hβ⟩ : ∃ β, β = (D' - z₁) / (P.n - s) := ⟨_, rfl⟩
  have hz₁x := (abs_le.mp N₁.rz).2
  have β1 : 1 / r ≤ β := by rw [hβ]; exact E.share_low hWs (by linarith)
  have z₁0 : 0 ≤ z₁ := by
    have := E.tx hWs N₁.rz; have := P.t0; linarith
  have β2 : β ≤ 3 / 4 := by rw [hβ]; exact (E.share hWs z₁0 (by linarith)).2
  -- termwise
  have term : ∀ j ∈ range (s + 1),
      P.W s D' j * ((1 - (D' - j) / (P.n - s)) * prop s (minus s (minus (s + 1) (x.S l))) j + (D' - j) / (P.n - s) * prop s (plus s (minus (s + 1) (x.S l))) j) -
      P.W s D' j * ((1 - (D' - j) / (P.n - s)) * prop s (minus s (plus (s + 1) (x.S l))) j + (D' - j) / (P.n - s) * prop s (plus s (plus (s + 1) (x.S l))) j) ≤
      (1 - β + 5 * P.et) * (P.W s D' j * (prop s (minus s (minus (s + 1) (x.S l))) j - prop s (plus s (minus (s + 1) (x.S l))) j)) +
      (β + 5 * P.et) * (P.W s D' j * (prop s (minus s (plus (s + 1) (x.S l))) j - prop s (plus s (plus (s + 1) (x.S l))) j)) +
      if (j:ℝ) < z₁ - P.et * P.t then P.W s D' j else 0 := fun j _ => by
    have p1 := N₁.u0 j; have p2 := N₁.u1 j; have p3 := N₁.vu j
    have p4 := N₂.u0 j; have p5 := N₂.u1 j; have p6 := N₂.vu j
    have p7 := prop_nonneg s (plus s (minus (s + 1) (x.S l))) j
    have p8 := prop_nonneg s (plus s (plus (s + 1) (x.S l))) j
    have p9 := prop_mono (s := s) swap j
    by_cases hj : (j:ℝ) ≤ P.x s + 2 * P.et * P.t
    · obtain ⟨c0, c1⟩ := E.share hWs (Nat.cast_nonneg j) (show (j:ℝ) ≤ P.x s + 2 * P.et * P.t + 3 by linarith)
      refine term_num (E.Wlow hWs (Nat.cast_nonneg j) (by linarith)).le p7 p3 p2 p8 p6 p5 p9 c0 (by linarith) (by linarith [hq.1]) (by linarith)
        E.N.et0.le fun h => ?_
      push Not at h
      have := (abs_le.mp N₁.rz).1
      rw [hβ]; exact E.share_var hWs (abs_le.mpr ⟨by linarith, by linarith⟩)
    · push Not at hj
      have e1 := N₁.top j hj; have e2 := N₂.top j hj
      have e3 : prop s (plus s (minus (s + 1) (x.S l))) j = 0 := le_antisymm (p3.trans e1.le) p7
      have e4 : prop s (plus s (plus (s + 1) (x.S l))) j = 0 := le_antisymm (p6.trans e2.le) p8
      have h : ¬ (j:ℝ) < z₁ - P.et * P.t := fun h => by have := mul_pos E.N.et0 P.t0; linarith
      rw [e1, e2, e3, e4, if_neg h]
      simp
  have tot := low.trans (sum_le_sum term)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, I₁, I₂, ← sum_filter] at tot
  have hlow := E.K.low hWs N₁.rz
  have hW1 : P.W s D' z₁ ≤ 2 * W := W₁.trans (mul_le_mul_of_nonneg_right (by linarith) W0.le)
  have hlow2 : P.chi * P.W s D' z₁ ≤ P.chi * (2 * W) := mul_le_mul_of_nonneg_left hW1 E.N.chi0.le
  have he1 : e ≤ 1 / 100 := by rw [hedef]; linarith
  have eta := E.N.et0
  have hX2 : 5 * P.et * X ≤ 5 * P.et * (1.01 * W) := mul_le_mul_of_nonneg_left (Xup.trans (mul_le_mul_of_nonneg_right (by linarith) W0.le)) (by linarith)
  have hY2 : 5 * P.et * Y ≤ 5 * P.et * (1.01 * W) := mul_le_mul_of_nonneg_left (Yup.trans (mul_le_mul_of_nonneg_right (by linarith) W0.le)) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 5 * t + 11 * (C * P.et) + 3 * (C * P.chi) := ⟨_, rfl⟩
  have key : (1 - ρ) * W ≤ (1 - β) * X + β * Y := by
    have g1 := mul_le_mul_of_nonneg_right hcc W0.le
    have g2 := mul_le_mul_of_nonneg_right hee W0.le
    have g3 : 0 ≤ C * P.et * W := mul_nonneg hCe0 W0.le
    rw [hρ]; linarith
  have hs4 : 4 * r * (ρ + e) ≤ 1 / 10 := by
    have g1 : ρ + e ≤ 15 * θ + 40 * (C * δ) := by rw [hρ, hedef, ht]; linarith
    have := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 4 * (r:ℝ) by linarith)
    linarith
  obtain ⟨X9, Y9⟩ := persist_num hr3 W0 β1 β2 Xup Yup key e0 (by rw [hρ]; positivity) hs4
  have fin : ∀ q v : ℝ, P.F s D' q - P.F s D' (q - v) ≤ 1.02 * v * P.W s D' q → 0 ≤ v → P.W s D' q ≤ (1 + C * P.et) * W →
      0.9 * W ≤ P.F s D' q - P.F s D' (q - v) → 3 / 4 ≤ v := fun q v h1 h2 h3 h4 => by
    have h5 : 1.02 * v * P.W s D' q ≤ 1.02 * v * (1.01 * W) :=
      mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (by linarith) W0.le)) (by linarith)
    by_contra hcon; push Not at hcon
    have := mul_lt_mul_of_pos_right hcon W0
    linarith
  by_cases hli : l = i
  · subst hli
    rw [← hc₂, ← hl₂]
    exact fin z₂ l₂ (E.F_diff hWs N₂.rz N₂.rl L₂.1) L₂.1 W₂ (hY ▸ Y9)
  · -- the row `l` is the same at every child that does not use it
    have e1 : P.ll (P.child κ x i) l = P.ll c₁ l := by
      have h1 : (P.child κ x i).S l = c₁.S l := by
        rw [hc₁]
        change (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = if l = i' then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)
        rw [if_neg hli, if_neg hi']
      have h2 : (P.child κ x i).m = c₁.m := by rw [hc₁]; rfl
      have h3 : (P.child κ x i).D = c₁.D := by rw [hc₁]; rfl
      unfold Dat.ll Dat.zz Dat.yy
      rw [h1, h2, h3]
    rw [e1, ← hl₁]
    exact fin z₁ l₁ (E.F_diff hWs N₁.rz N₁.rl L₁.1) L₁.1 W₁ (hX ▸ X9)

end Env
end Corner
