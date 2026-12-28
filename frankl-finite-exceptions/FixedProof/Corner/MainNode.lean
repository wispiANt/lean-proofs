module

public import FixedProof.Corner.MainRad

@[expose] public section

/-! A node of the tree in the window gives rows as in Lemma 11. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C : ℝ} {P : Dat r}

theorem Dat.x_succ (P : Dat r) (s : ℕ) : P.x (s + 1) = P.x s + 1 / r := by unfold Dat.x; push_cast; ring

theorem Dat.r_inv (P : Dat r) : 0 < 1 / (r:ℝ) ∧ 1 / (r:ℝ) ≤ 1 / 3 :=
  ⟨by have := P.r0; positivity, one_div_le_one_div_of_le (by norm_num) P.r3'⟩

namespace Env
variable (E : Env δ C P)
include E

theorem win_ok {x : Nd r} (hx : P.Ok x) {s : ℕ} (hs : x.m = s + 1) : P.Win s x.D ∧ P.Win (s + 1) x.D := by
  have h1 := hx.wm
  rw [hs] at h1
  push_cast at h1
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  have h4 := E.etw
  have h5 : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
  refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, hx.D0, by linarith [hx.D1]⟩,
    ⟨abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩, hx.D0, by linarith [hx.D1]⟩⟩

/-- the share of the label `s` -/
theorem share {s : ℕ} {D : ℝ} (hw : P.Win s D) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ P.x s + 2 * P.et * P.t + 3) :
    0 ≤ (D - z) / (P.n - s) ∧ (D - z) / (P.n - s) ≤ 3 / 4 := by
  obtain ⟨-, a2, a3, a4⟩ := E.room hw
  obtain ⟨b1, -, -⟩ := E.x_le hw
  exact ⟨div_nonneg (by linarith) a3.le, by rw [div_le_iff₀ a3]; linarith⟩

/-- `F` at neighbouring widths -/
theorem F_near {m m' : ℕ} {D z : ℝ} (hw : P.Win m D) (hw' : P.Win m' D) (hm : m' = m ∨ m' = m + 1 ∨ m = m' + 1)
    (hz : P.Rk m z) (hz' : P.Rk m' z) : P.F m' D z ≤ 2 * P.F m D z := by
  have h1 := E.K.near hw hw' hm le_rfl (by linarith [E.N.h0]) hz (show |z - z| ≤ 3 by simp)
  have h2 := E.K.Wpos hw hz
  have h3 := (abs_le.mp (h1.trans E.Ce')).2
  rw [sub_le_iff_le_add, div_le_iff₀ h2] at h3
  have h4 := (E.W_LF hw hz).1
  have h5 := (E.W_LF hw' hz').2
  have h6 := mul_pos E.N.L0 (E.Fpos hw hz)
  have : P.L * P.F m' D z ≤ P.L * (2 * P.F m D z) := by linarith
  exact le_of_mul_le_mul_left this E.N.L0

theorem node {x : Nd r} (hx : P.Ok x) {s : ℕ} (hs : x.m = s + 1) (i : Fin r) :
    P.Row s x.D (prop s (minus s (x.S i))) (prop s (plus s (x.S i))) (P.zz x i) (P.ll x i) ∧
    P.RowX s x.D (prop s (minus s (x.S i))) (prop s (plus s (x.S i))) (P.XX x i) := by
  obtain ⟨hw, hw'⟩ := E.win_ok hx hs
  have N := E.N
  have d1 := N.d1
  obtain ⟨q0, q1⟩ := P.r_inv
  have ett := E.ett
  have hS : Tm P.t (s + 1) x.S := hs ▸ hx.tm
  have hX := hx.rX i
  have hsz := hx.size i
  rw [hs] at hX hsz
  rw [P.x_succ] at hX hsz
  obtain ⟨X1, X2⟩ := abs_le.mp hX
  set D := x.D with hD
  set u := prop s (minus s (x.S i)) with hu
  set v := prop s (plus s (x.S i)) with hv
  set X := P.XX x i with hXd
  have hXe : X = P.rad (s + 1) D (P.mass (s + 1) D (x.S i)) := by rw [hXd, Dat.XX, hs]
  have hXm : |X - P.x (s + 1)| ≤ P.et * P.t := by rw [P.x_succ]; exact hX
  have hFX : P.F (s + 1) D X = P.mass (s + 1) D (x.S i) := by
    have := P.F_rad (m := s + 1) (D := D) (M := P.mass (s + 1) D (x.S i)) (by rw [← hXe]; linarith)
    rwa [← hXe] at this
  have RX' : P.Rk (s + 1) X := by unfold Dat.Rk; linarith
  have RX : P.Rk s X := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsn : s < P.n := by
    have := (E.room hw).1
    have : (s:ℝ) < P.n := by linarith
    exact_mod_cast this
  have hM := mass_succ P hsn D hS i
  rw [← hu, ← hv] at hM
  have hq := row_seq hS i
  rw [← hu, ← hv] at hq
  have htop : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → u j = 0 := fun j hj => by
    rw [hu]
    unfold prop
    rw [div_eq_zero_iff]; left
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro I hI he
    have := hsz I (mem_filter.mp hI).2
    rw [he] at this
    linarith
  have htopv : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → v j = 0 := fun j hj =>
    le_antisymm ((hq j).2.2.2.1.trans (htop j hj).le) (hq j).2.2.1
  have W0 : ∀ j : ℕ, (j:ℝ) ≤ P.x s + 2 * P.et * P.t → 0 < P.W s D j := fun j hj =>
    E.Wlow hw (Nat.cast_nonneg _) (by linarith)
  obtain ⟨M, hMd⟩ : ∃ M, M = P.mass (s + 1) D (x.S i) := ⟨_, rfl⟩
  rw [← hMd] at hM hFX
  have M0 : 0 < M := by rw [← hFX]; exact E.Fpos hw' RX'
  have eU : P.mass s D (minus s (x.S i)) = ∑ j ∈ range (s + 1), P.W s D j * u j := mass_eq P s D (filter_subset _ _)
  have eV : P.mass s D (plus s (x.S i)) = ∑ j ∈ range (s + 1), P.W s D j * v j := mass_eq P s D (filter_subset _ _)
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ j ∈ range (s + 1), P.W s D j * u j := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ range (s + 1), P.W s D j * v j := ⟨_, rfl⟩
  have Wu : ∀ j : ℕ, 0 ≤ P.W s D j * u j := fun j => by
    rcases le_or_gt (j:ℝ) (P.x s + 2 * P.et * P.t) with h | h
    · exact mul_nonneg (W0 j h).le (hq j).1
    · rw [htop j h, mul_zero]
  have Wv : ∀ j : ℕ, 0 ≤ P.W s D j * v j ∧ P.W s D j * v j ≤ P.W s D j * u j := fun j => by
    rcases le_or_gt (j:ℝ) (P.x s + 2 * P.et * P.t) with h | h
    · exact ⟨mul_nonneg (W0 j h).le (hq j).2.2.1, mul_le_mul_of_nonneg_left (hq j).2.2.2.1 (W0 j h).le⟩
    · rw [htop j h, htopv j h, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  have hMU : M ≤ U ∧ U ≤ 4 * M := by
    rw [hM, hU, mul_sum]
    constructor
    · refine sum_le_sum fun j _ => ?_
      rcases le_or_gt (j:ℝ) (P.x s + 2 * P.et * P.t) with h | h
      · obtain ⟨c0, c1⟩ := E.share hw (Nat.cast_nonneg j) (by linarith : (j:ℝ) ≤ _)
        refine mul_le_mul_of_nonneg_left ?_ (W0 j h).le
        have := mul_le_mul_of_nonneg_left (hq j).2.2.2.1 c0
        linarith
      · rw [htop j h, htopv j h]; simp
    · refine sum_le_sum fun j _ => ?_
      rcases le_or_gt (j:ℝ) (P.x s + 2 * P.et * P.t) with h | h
      · obtain ⟨c0, c1⟩ := E.share hw (Nat.cast_nonneg j) (by linarith : (j:ℝ) ≤ _)
        have h2 : u j ≤ 4 * ((1 - (D - j) / (P.n - s)) * u j + (D - j) / (P.n - s) * v j) := by
          have h3 := mul_nonneg c0 (hq j).2.2.1
          have h4 := mul_le_mul_of_nonneg_right c1 (hq j).1
          linarith
        have := mul_le_mul_of_nonneg_left h2 (W0 j h).le
        linarith
      · rw [htop j h, htopv j h]; simp
  have hVU : V ≤ U := by rw [hU, hV]; exact sum_le_sum fun j _ => (Wv j).2
  have FX1 : M ≤ 2 * P.F s D X := by rw [← hFX]; exact E.F_near hw hw' (by simp) RX RX'
  have FX2 : P.F s D X ≤ 2 * M := by rw [← hFX]; exact E.F_near hw' hw (by simp) RX' RX
  have L1 : P.L ≤ 0.01 := by
    have h1 := N.L_le; have h2 := N.hle
    have h3 : r * P.h ≤ r * (C * δ) := by
      have : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 N.d0.le
      have := P.r0
      gcongr; linarith
    linarith [E.rCd]
  have hWX : P.W s D X ≤ 0.03 * M := by
    have h1 := (E.W_LF hw RX).1
    have h2 : P.L * P.F s D X ≤ 0.01 * (2 * M) := mul_le_mul L1 FX2 (E.Fpos hw RX).le (by norm_num)
    linarith
  have hVM : M / 4 ≤ V := by
    have h1 : U = ∑ j ∈ (range (s + 1)).filter (fun j : ℕ => (j : ℝ) < X - P.et * P.t), P.W s D j * u j +
        ∑ j ∈ (range (s + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < X - P.et * P.t), P.W s D j * u j := by
      rw [hU, sum_filter_add_sum_filter_not]
    have h2 : ∑ j ∈ (range (s + 1)).filter (fun j : ℕ => (j : ℝ) < X - P.et * P.t), P.W s D j * u j ≤ 0.03 * M := by
      refine (sum_le_sum fun j hj => ?_).trans ((E.K.low hw RX).trans ?_)
      · have h3 := (mem_filter.mp hj).2
        exact mul_le_of_le_one_right (W0 j (by linarith)).le (hq j).2.1
      · have := mul_le_mul_of_nonneg_right (show P.chi ≤ 1 by linarith [N.chi1]) (E.K.Wpos hw RX).le
        linarith
    have h3 : ∑ j ∈ (range (s + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < X - P.et * P.t), P.W s D j * u j ≤ 2 * V := by
      rw [sum_filter, sum_range_succ', hV, mul_sum, sum_range_succ (fun j => 2 * (P.W s D j * v j))]
      have hx10 := (E.x_le hw).2.1
      have h0 : ¬ ¬ ((0 : ℕ) : ℝ) < X - P.et * P.t := by push_cast; push Not; linarith
      rw [ite_eq_right h0]
      refine add_le_add (sum_le_sum fun j _ => ?_) (by linarith [(Wv s).1])
      split
      · rename_i hj
        push Not at hj
        rcases le_or_gt ((j + 1 : ℕ):ℝ) (P.x s + 2 * P.et * P.t) with h | h
        · have hR : P.Rk s ((j + 1 : ℕ):ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          have h4 := E.K.near hw hw (Or.inl rfl) le_rfl (by linarith [N.h0]) hR (z' := (j:ℝ)) (by push_cast; norm_num)
          have h5 := (abs_le.mp (h4.trans E.Ce')).1
          have h6 := W0 (j + 1) h
          rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h6] at h5
          have h7 := (hq j).2.2.2.2
          have hj1 : (j:ℝ) ≤ P.x s + 2 * P.et * P.t := by push_cast at h; linarith
          have h8 := W0 j hj1
          calc _ ≤ P.W s D ((j + 1 : ℕ):ℝ) * v j := mul_le_mul_of_nonneg_left h7 h6.le
            _ ≤ (2 * P.W s D j) * v j := mul_le_mul_of_nonneg_right (by linarith) (hq j).2.2.1
            _ = _ := by ring
        · rw [htop _ h, mul_zero]; linarith [(Wv j).1]
      · linarith [(Wv j).1]
    linarith [hMU.1]
  -- the ends of the window
  have R1 : P.Rk s (P.x s - 2 * P.et * P.t) := abs_le.mpr ⟨by linarith, by linarith⟩
  have R2 : P.Rk s (P.x s + 2 * P.et * P.t) := abs_le.mpr ⟨by linarith, by linarith⟩
  have het : 100 ≤ P.h * P.et * P.t := by
    have h1 := N.het
    have h2 : 0 < P.h * P.et * P.t := mul_pos (mul_pos N.h0 N.et0) P.t0
    have := mul_le_mul_of_nonneg_right d1 h2.le
    linarith
  have hh1 : P.h ≤ 0.01 := N.hle.trans (by linarith)
  have g1 : P.F s D (P.x s - 2 * P.et * P.t) ≤ M / 4 := by
    have h1 := (E.growth hw R1 RX (by linarith)).1
    have h2 : 100 ≤ P.L / 2 * (X - (P.x s - 2 * P.et * P.t)) := by
      have h3 : P.L / 2 * (P.et * P.t) ≤ P.L / 2 * (X - (P.x s - 2 * P.et * P.t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [N.L0])
      have h4 := mul_le_mul_of_nonneg_right N.L_ge (show 0 ≤ P.et * P.t by linarith)
      linarith
    have h5 := Real.add_one_le_exp (P.L / 2 * (X - (P.x s - 2 * P.et * P.t)))
    have h6 := mul_le_mul_of_nonneg_left (by linarith : (101:ℝ) ≤ Real.exp (P.L / 2 * (X - (P.x s - 2 * P.et * P.t))))
      (E.Fpos hw R1).le
    linarith
  have g2 : 4 * M ≤ P.F s D (P.x s + 2 * P.et * P.t) := by
    have h1 := (E.growth hw RX R2 (by linarith)).1
    have h2 : 100 ≤ P.L / 2 * (P.x s + 2 * P.et * P.t - X) := by
      have h3 : P.L / 2 * (P.et * P.t - 1) ≤ P.L / 2 * (P.x s + 2 * P.et * P.t - X) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [N.L0])
      have h4 := mul_le_mul_of_nonneg_right N.L_ge (show 0 ≤ P.et * P.t by linarith)
      linarith
    have h5 := Real.add_one_le_exp (P.L / 2 * (P.x s + 2 * P.et * P.t - X))
    have h6 := mul_le_mul_of_nonneg_left (by linarith : (101:ℝ) ≤ Real.exp (P.L / 2 * (P.x s + 2 * P.et * P.t - X)))
      (E.Fpos hw RX).le
    linarith
  obtain ⟨z1, z2, z3⟩ := E.rad_between hw R1 R2 (g1.trans (hVM.trans hVU)) (hMU.2.trans g2)
  obtain ⟨y1, y2, y3⟩ := E.rad_between hw R1 R2 (g1.trans hVM) ((hVU.trans hMU.2).trans g2)
  have ez : P.zz x i = P.rad s D U := by unfold Dat.zz; rw [hs, Nat.add_sub_cancel, eU, ← hU]
  have ey : P.zz x i - P.ll x i = P.rad s D V := by
    unfold Dat.ll; rw [sub_sub_cancel]; unfold Dat.yy; rw [hs, Nat.add_sub_cancel, eV, ← hV]
  refine ⟨⟨hw, fun j => (hq j).2.1, fun j => (hq j).2.2.2.1, fun j => (hq j).2.2.2.2, fun j => (hq j).1, htop, ?_, ?_, ?_, ?_⟩,
    RX', ?_⟩
  · rw [ez]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [ey]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [ez, z3, hU]
  · rw [ey, y3, hV]
  · rw [hFX, hM]

end Env

/-- for given `C` and `K` the two records hold with a small `δ` -/
theorem env (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → 1000 * r * C * δ ≤ 1 → Ev r (Env δ C) := by
  obtain ⟨C, hC, h⟩ := cal r
  refine ⟨C, hC, fun δ hδ hd => ((nice r hδ ?_).and h).imp fun P ⟨h1, h2⟩ => ⟨h1, h2, hd⟩⟩
  have h1 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 3 * 1 * δ ≤ r * C * δ := by gcongr
  linarith

theorem node_row (r : ℕ) : Ev r fun P => ∀ x : Nd r, P.Ok x → ∀ (s : ℕ), x.m = s + 1 → ∀ i : Fin r,
    P.Row s x.D (prop s (minus s (x.S i))) (prop s (plus s (x.S i))) (P.zz x i) (P.ll x i) ∧
    P.RowX s x.D (prop s (minus s (x.S i))) (prop s (plus s (x.S i))) (P.XX x i) := by
  by_cases hr : 3 ≤ r
  swap
  · exact Ev.of fun P => absurd P.r3 hr
  obtain ⟨C, hC, h⟩ := env r hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hC0 : 0 < C := by linarith
  exact (h (1 / (1000 * r * C)) (by positivity) (by field_simp; exact le_rfl)).imp fun P E x hx s hs i => E.node hx hs i

end Corner
