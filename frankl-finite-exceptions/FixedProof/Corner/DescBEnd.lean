module

public import FixedProof.Corner.DescBRec
public import FixedProof.Corner.DescBNum
public import FixedProof.Corner.DescBProp
public import FixedProof.Corner.DescBBack
public import FixedProof.Corner.CubeMain

@[expose] public section

/-! **The comparison (6.3)** at the end of the descent: at a node `εw/2` to `2εw` below `w` with no radius far below the ideal one,
`∑ X_i ≤ m - t + 16 r χ`, so `S ≤ 16 r χ`. The cube has the bias `Q` with `rQ - 1 = (t - 3r)/m`, every row is compared by
`Num.row`, and Theorem 8 is applied to the radii `Y_i` of the cube. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

theorem ok_win {x : Nd r} (hx : P.Ok x) : P.Win x.m x.D := by
  have a := mul_nonneg E.N.et0.le E.N.w0.le
  have b := mul_nonneg E.N.et0.le P.t0.le
  exact ⟨hx.wm.trans (by linarith), hx.D0, hx.D1.trans (by linarith)⟩

/-- the scales of the node satisfy `Sc` -/
theorem sc (hr2 : 1000 * (r:ℝ) ^ 2 * δ ≤ 1) (hα : |1 / r - P.a - P.h| ≤ P.ep * P.h / 100) (hβ : |P.b - 1 / r - P.h| ≤ P.ep * P.h / 100)
    {x : Nd r} (hx : P.Ok x) (e1 : P.ep * P.w / 2 ≤ P.w - x.m) (e2 : P.w - x.m ≤ 2 * P.ep * P.w)
    (hD : x.D ≤ P.d + P.ep * P.w * P.h / 4) {k : ℝ} (k0 : P.x x.m - P.ep * P.t / (16 * r) ≤ k) (k1 : k ≤ P.x x.m + P.et * P.t + 1) :
    Sc r P.w P.h P.ep (P.w - x.m) x.m (P.n - x.m) (P.n - P.w) (P.t / r) (1 / r - P.a) (P.b - 1 / r) (P.x x.m) P.d x.D k P.t (P.et * P.t) := by
  have N := E.N
  have R3 := P.r3'; have r0 := P.r0
  have h0 := N.h0; have w0 := N.w0; have d0 := N.d0; have t0 := P.t0; have ep0 := N.ep0; have et0 := N.et0
  have rd : 3000 * ((r:ℝ) * δ) ≤ 1 := by
    have : 3 * ((r:ℝ) * δ) ≤ r * (r * δ) := by gcongr
    linarith
  have d3 : 9000 * δ ≤ 1 := by have : 3 * δ ≤ r * δ := by gcongr
                               linarith
  have wh0 : 0 < P.w * P.h := mul_pos w0 h0
  have t3 : (P.t:ℝ) ≤ 1.01 * (r * (P.w * P.h)) := by
    have a := N.t3
    rw [div_le_iff₀ r0] at a
    have : (1 + δ) * (P.w * P.h * r) ≤ 1.01 * (P.w * P.h * r) := by gcongr; linarith
    linarith
  have epd : P.ep ≤ δ := N.epe.trans ((mul_le_of_le_one_right d0.le (by linarith [N.et1])))
  have wh1 : 1000 ≤ P.w * P.h := by
    have a := N.wh2
    have b : δ * (P.w * P.h ^ 2) ≤ δ * (P.w * P.h * δ) := by
      have := mul_le_mul_of_nonneg_left N.hle wh0.le
      exact mul_le_mul_of_nonneg_left (by linarith) d0.le
    have c : δ * (P.w * P.h * δ) ≤ 1 / 9000 * (P.w * P.h * (1 / 9000)) := by gcongr <;> linarith
    linarith
  have gp : 1600 * (r:ℝ) ≤ P.ep * (P.w * P.h ^ 2) := by
    have a := N.hst
    set Z := P.ep * (P.w * P.h ^ 2) with hZ
    have Z0 : 0 < Z := by positivity
    have b : δ * (P.h * P.sg * P.t) ≤ 1.01 * r * δ ^ 2 * Z := by
      calc δ * (P.h * P.sg * P.t) ≤ δ * (P.h * (δ * P.ep) * (1.01 * (r * (P.w * P.h)))) := by gcongr; exact N.see
        _ = _ := by rw [hZ]; ring
    have c : 1600 * (r:ℝ) * 1 ≤ 1600 * r * (1.01 * r * δ ^ 2 * Z) := mul_le_mul_of_nonneg_left (a.trans b) (by positivity)
    have d : 1600 * (r:ℝ) * (1.01 * r * δ ^ 2 * Z) = 1.616 * (1000 * r ^ 2 * δ) * δ * Z := by ring
    have e : 1.616 * (1000 * (r:ℝ) ^ 2 * δ) * δ * Z ≤ 1.616 * 1 * (1 / 9000) * Z := by gcongr; linarith
    linarith
  obtain ⟨α1, α2⟩ := abs_le.1 hα
  obtain ⟨β1, β2⟩ := abs_le.1 hβ
  have eh : P.ep * P.h ≤ 1 / 9000 * P.h := by gcongr; linarith
  refine ⟨R3, h0, by linarith [N.hle], wh1, by field_simp, ?_, ep0, by linarith, by ring, by ring, ?_, ?_, ?_, e1, e2, P.left_eq.symm, ?_, ?_, ?_, ?_, gp,
    ?_, ?_, k1, hx.D0, hD, ?_, ?_⟩
  · have a : 1.01 * ((r:ℝ) * (P.w * P.h)) * (900 * r) ≤ 1.01 * (r * (P.w * δ)) * (900 * r) := by gcongr; exact N.hle
    have b := mul_le_mul_of_nonneg_right hr2 w0.le
    have c := mul_le_mul_of_nonneg_right t3 (show 0 ≤ 900 * (r:ℝ) by positivity)
    linarith
  · have a := N.nw
    have : (0.99:ℝ) * P.w ≤ (1 - δ) * P.w := by gcongr; linarith
    linarith
  · unfold Dat.x; ring
  · have a := P.wd
    have b := P.left_eq
    unfold Dat.x
    linear_combination -a - b
  · linarith
  · linarith
  · linarith
  · linarith
  · have a : P.et * P.t ≤ δ * (1.01 * (r * (P.w * P.h))) := by gcongr; exact N.et1
    have b := mul_le_mul_of_nonneg_right rd wh0.le
    linarith
  · refine le_trans (le_of_eq ?_) k0; field_simp
  · have a : P.ep * P.w * P.h * P.h ≤ P.ep * P.w * P.h * 1 := mul_le_mul_of_nonneg_left (by linarith [N.hle]) (by positivity)
    linarith
  · exact (E.room (E.ok_win hx)).2.2.2

/-- **one row at the end** -/
theorem end_row (hr2 : 1000 * (r:ℝ) ^ 2 * δ ≤ 1) (hα : |1 / r - P.a - P.h| ≤ P.ep * P.h / 100) (hβ : |P.b - 1 / r - P.h| ≤ P.ep * P.h / 100)
    {x : Nd r} (hx : P.Ok x) (e1 : P.ep * P.w / 2 ≤ P.w - x.m) (e2 : P.w - x.m ≤ 2 * P.ep * P.w)
    (hD : x.D ≤ P.d + P.ep * P.w * P.h / 4) (i : Fin r) (hi : P.x x.m - P.ep * P.t / (16 * r) ≤ P.XX x i) :
    ∃ Y ∈ Set.Ioo (-1:ℝ) x.m, cubeF x.m ((1 + (P.t - 3 * r) / x.m) / r) Y = cubeMu x.m ((1 + (P.t - 3 * r) / x.m) / r) (x.S i) ∧
      P.XX x i ≤ Y + 16 * P.chi := by
  have N := E.N
  have r0 := P.r0; have h0 := N.h0; have w0 := N.w0; have t0 := P.t0
  have ett := E.ett
  have hw := (E.ok_win hx)
  obtain ⟨n1, D0, n2, D34⟩ := E.room hw
  obtain ⟨xl1, xl2, xl3⟩ := E.x_le hw
  obtain ⟨X1, X2⟩ := abs_le.1 (hx.rX i)
  set X := P.XX x i with hXX
  have X0 : 0 < X := by linarith
  set k := ⌈X⌉₊ with hk
  have kX : X ≤ k := Nat.le_ceil X
  have kX' : (k:ℝ) < X + 1 := Nat.ceil_lt_add_one X0.le
  have S := E.sc hr2 hα hβ hx e1 e2 hD (k := k) (by linarith) (by linarith)
  obtain ⟨j1, j2, j3, j4⟩ := S.ints
  obtain ⟨m1, m2⟩ := S.mean
  obtain ⟨Q1, Q2⟩ := S.Q_bd
  set Q := (1 + ((P.t:ℝ) - 3 * r) / x.m) / r with hQ
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) Q1
  have hmn : x.m ≤ P.n := by exact_mod_cast (by linarith : (x.m:ℝ) ≤ P.n)
  have cN : ((P.n - x.m : ℕ):ℝ) = P.n - x.m := Nat.cast_sub hmn
  have jk : k + 2 < x.m := by exact_mod_cast j2
  have T : Num x.m (P.n - x.m) P.t k x.D Q (8 * r / P.w) P.h := by
    refine ⟨h0, by linarith [S.h1], by positivity, S.Ah, by have : P.t + 1 < k := by exact_mod_cast j1
                                                            omega, jk, j3, ?_, S.i1, S.i2, S.i3, ?_, ?_, Q0, by linarith, S.hQ Q1 Q2, ?_⟩
    · rw [cN]; linarith
    · rw [cN]; exact S.i4
    · rw [cN]; exact S.hρ
    · rw [cN]; exact S.gap
  have hk2 : P.Rk x.m k := abs_le.2 ⟨by linarith, by linarith⟩
  have χ0 := N.chi_pos
  have χ1 : 16 * P.chi ≤ 1 := by
    have := N.chi_le 1 (by norm_num); have w100 := N.w100
    have : (P.w ^ 1)⁻¹ ≤ (100:ℝ)⁻¹ := by rw [pow_one]; exact inv_anti₀ (by norm_num) w100
    linarith
  have hT := hx.tm.sub i
  have hF : P.F x.m x.D X = P.mass x.m x.D (x.S i) := Dat.F_rad (by
    refine (hx.rX i).trans ?_; linarith)
  have Fl : ∀ z, ∑ l ∈ range (P.t + 1), gb x.m (z - l) * gb (P.n - x.m) (x.D - (z - l)) = P.F x.m x.D z := fun z => rfl
  have row := T.row (u := prop x.m (x.S i)) (X := X) (χ := P.chi) (prop_le_one hT) (prop_nonneg _ _) (prop_anti (hx.tm.dom i) hT)
    (fun a ha => prop_zero fun I hI e => by
      have := hx.size i I hI
      rw [e] at this; linarith)
    (by linarith) kX χ0.le (by linarith)
    (by rw [Fl, hF, mass_eq P _ _ hT]; rfl)
    (by
      have := (abs_le.1 (E.K.Fstep hw hk2)).1
      rw [Fl, Fl]
      change (1 - P.chi) * P.W x.m x.D k ≤ _
      linarith)
    (by
      have lo := E.K.low hw hk2
      have tk : P.t + 1 ≤ k := by have : P.t + 1 < k := by exact_mod_cast j1
                                  omega
      have sp : ∑ a ∈ range k, P.W x.m x.D a = ∑ a ∈ range (k - (P.t + 1)), P.W x.m x.D a + P.F x.m x.D ((k:ℝ) - 1) := by
        obtain ⟨u, hu⟩ : ∃ u, k = u + (P.t + 1) := ⟨k - (P.t + 1), by omega⟩
        rw [hu, Nat.add_sub_cancel, sum_range_add]
        congr 1
        unfold Dat.F
        rw [← sum_range_reflect]
        refine sum_congr rfl fun l hl => ?_
        have : l ≤ P.t := by have := mem_range.1 hl; omega
        congr 1
        rw [show P.t + 1 - 1 - l = P.t - l by omega, Nat.cast_add, Nat.cast_sub this]; push_cast; ring
      rw [Fl]
      change ∑ a ∈ range k, P.W x.m x.D a - _ ≤ P.chi * P.W x.m x.D k
      rw [sp, add_sub_cancel_right]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ => ?_) lo
      · have h1 := mem_range.1 ha
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        have h2 : (a:ℝ) + (P.t + 1) < k := by exact_mod_cast (by omega : a + (P.t + 1) < k)
        have h3 : P.et * P.t ≤ 1 * P.t := mul_le_mul_of_nonneg_right (by linarith [N.et1, N.d1]) t0.le
        linarith
      · have h1 := (mem_filter.1 ha).2
        exact (E.Wlow hw (Nat.cast_nonneg a) (by linarith)).le)
  have hne : (x.S i).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    have := E.Fpos hw (z := X) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hF, h] at this
    simp [Dat.mass] at this
  obtain ⟨μ0, μ1⟩ := cubeMu_mem Q0 (by linarith : Q < 1) hT hne fun I hI e => by
    have := hx.size i I hI
    rw [e] at this; linarith
  obtain ⟨Y, hY, eY⟩ := cubeF_surj (m := x.m) (by omega) Q0 (by linarith : Q < 1) μ0 μ1
  refine ⟨Y, hY, eY, cube_back jk (by exact_mod_cast j4) Q0 Q2 m1 m2 (by linarith) kX hY χ0 χ1 ?_⟩
  rw [eY, cubeMu_prop hT]
  refine row.trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun a ha => by rw [ca_nat Q (by have := mem_range.1 ha; omega)]

/-- **the end of the descent**, from Theorem 8 -/
theorem leaf (hr2 : 1000 * (r:ℝ) ^ 2 * δ ≤ 1) (hα : |1 / r - P.a - P.h| ≤ P.ep * P.h / 100) (hβ : |P.b - 1 / r - P.h| ≤ P.ep * P.h / 100)
    {x : Nd r} (hx : P.Ok x) (e1 : P.ep * P.w / 2 ≤ P.w - x.m) (e2 : P.w - x.m ≤ 2 * P.ep * P.w)
    (hD : x.D ≤ P.d + P.ep * P.w * P.h / 4) (hl : ¬ P.Lo x) : P.SS x ≤ 16 * r * P.chi := by
  have r0 := P.r0; have N := E.N
  have hl' : ∀ i, P.x x.m - P.ep * P.t / (16 * r) ≤ P.XX x i := fun i => by
    by_contra hc; push Not at hc; exact hl ⟨i, hc⟩
  choose Y hY eY hXY using fun i => E.end_row hr2 hα hβ hx e1 e2 hD i (hl' i)
  have hm1 := hx.m1
  have hm0 : (0:ℝ) < x.m := by exact_mod_cast hm1
  have hx0 := E.x_le (E.ok_win hx)
  have ett := E.ett
  have S := E.sc hr2 hα hβ hx e1 e2 hD (k := P.x x.m) (by
    have := mul_pos N.ep0 P.t0
    have : 0 ≤ P.ep * P.t / (16 * r) := by positivity
    linarith) (by linarith)
  obtain ⟨Q1, Q2⟩ := S.Q_bd
  have xm : P.x x.m * r = x.m - P.t := by unfold Dat.x; field_simp
  have tm : P.t ≤ x.m := by
    have : 0 < P.x x.m * r := mul_pos (by linarith) r0
    exact_mod_cast (by linarith : (P.t:ℝ) ≤ x.m)
  have t3 : 3 * r < P.t := by
    have := S.T1.1; have := S.wh
    have : 3 < (P.t:ℝ) / r := by linarith
    rw [lt_div_iff₀ r0] at this
    exact_mod_cast this
  have th := theorem8 P.r3 t3 tm Q1 Q2 (le_of_eq (by field_simp; ring)) hx.tm Y hY eY
  have s : ∑ i, P.XX x i ≤ ∑ i, (Y i + 16 * P.chi) := sum_le_sum fun i _ => hXY i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have hDe : x.D ≤ P.d + P.ep * P.t := by
    refine hD.trans ?_
    have a := S.T1.1
    rw [le_div_iff₀ r0] at a
    have b : 0 ≤ P.w * P.h := (mul_pos N.w0 N.h0).le
    have c : 0.98 * (P.w * P.h) * 3 ≤ 0.98 * (P.w * P.h) * r := mul_le_mul_of_nonneg_left P.r3' (by positivity)
    have := mul_le_mul_of_nonneg_left (show P.w * P.h / 4 ≤ P.t by linarith) N.ep0.le
    linarith
  have B := mul_le_mul_of_nonneg_left (E.B_ge hx.D0 hDe hm1 (E.win_pred hx)) r0.le
  unfold Dat.SS
  linarith

end Env
end Corner
