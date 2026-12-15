-- `GapProof`.
module

public import Fusible.Integration
public import Fusible.CoarseMate

@[expose] public section

/-! # Open-left gap

`gap_test` is the test: for occupied `x < y < P` with `y - x` on the
grid `H`, an occupied point of `(y-1, y-1+b_H]` gives `h(x) ≤ h(y)`. Put
`z = base y`, `G = g_z`, `D = Sz+1-y ∈ (0, min(G, b_H)]`.
* `D < G`: walk from `Sz` with target `y` (`find_stop`, then MonP). The
  stopped source numerator is `D + N₀` with `N₀ = y-x-(2^j-1)G`, a multiple of
  `min(G, b_H)`. A positive multiple adds a disjoint bit (`stop_gain`); zero
  forces `j ≥ 1` (`stop_zero`).
* `D = G`: `y = z+1` is a translate; walk from `z` with target the
  IH-priced partner `y-G` (`translate_count`).
`Gap_proved` applies it at `x = F`, `y = r`, `λ = u`: `r - F = g - c` is on the
grid `hmax g` because `hmax v + 1 + n ≤ hmax g`, and strict failure
`h(r) < h(F)` empties the interval, including its right endpoint. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.L_gap
open GapA2 Cell EnxLimit Freeze MinimalFailure
open Theorem6 (bit bit_pos bit_le bit_lt)
noncomputable section

/-- `CountRows.coarse_stop_count` for any positive multiple `B₀ = d k` of a
dyadic `d ≥ e` (`d/m` any power of two). -/
theorem stop_gain {m e d B₀ : ℚ} {s : ℤ} {k j : ℕ} (hm : 0 < m) (he : 0 < e)
    (ed : e ≤ d) (dm : d / m = (2:ℚ)^s) (k1 : 1 ≤ k) (hB : B₀ = d * k) (i : ℤ)
    (live : j < cnt (e/m) i) : cnt (e/m) i - j + 1 ≤ cnt ((B₀+e)/(2^j*m)) (i-1) := by
  have big : (2:ℚ)^i < e/m := by
    by_contra h
    have := cnt_small (div_pos he hm) (not_lt.mp h)
    omega
  have iK : i < s := by
    have h1 : e/m ≤ (2:ℚ)^s := by rw [← dm]; exact div_le_div_of_nonneg_right ed hm.le
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp (lt_of_lt_of_le big h1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K:ℤ) = s - i := ⟨(s - i).toNat, by omega⟩
  have pi : (0:ℚ) < 2^i := zpow_pos (by norm_num) i
  have scaleK : d / m / 2^i = (2:ℚ)^K := by
    rw [dm, ← zpow_sub₀ (by norm_num), ← zpow_natCast, hK]
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = e / m / 2^i := ⟨_, rfl⟩
  have x1 : 1 < x := by rw [hx, one_lt_div pi]; exact big
  have xK : x ≤ 2^K := by
    rw [hx, ← scaleK]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ed hm.le) pi.le
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℤ, P0 = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have P0pos : 0 ≤ P0 := by
    have : 1 ≤ ⌈x⌉ := Int.one_le_ceil_iff.mpr (by linarith)
    omega
  have P0lt : P0 < 2^K := by
    have h1 : (⌈x⌉:ℚ) < x + 1 := Int.ceil_lt_add_one x
    have h2 : (P0:ℚ) < 2^K := by rw [hP0]; push_cast; linarith
    exact_mod_cast h2
  have src : (B₀ + e) / m / 2^i = x + (((k:ℤ) * 2^K : ℤ) : ℚ) := by
    have e1 : (B₀ + e) / m / 2^i = e / m / 2^i + k * (d / m / 2^i) := by rw [hB]; ring
    rw [e1, scaleK, hx]; push_cast; ring
  have srcP : ⌈(B₀ + e) / m / 2^i⌉ - 1 = P0 + (k:ℤ) * 2^K := by
    rw [src, Int.ceil_add_intCast, hP0]; ring
  have gain : cnt (e/m) i + 1 ≤ cnt ((B₀+e)/m) i := by
    unfold cnt
    rw [← hx, ← hP0, srcP]
    have hP : (P0.toNat : ℤ) = P0 := Int.toNat_of_nonneg P0pos
    have toN : (P0 + (k:ℤ) * 2^K).toNat = 2^K * k + P0.toNat := by
      have : P0 + (k:ℤ) * 2^K = ((2^K * k + P0.toNat : ℕ) : ℤ) := by
        push_cast; rw [hP]; ring
      rw [this, Int.toNat_natCast]
    have P0n : P0.toNat < 2^K := by
      have : ((P0.toNat : ℕ) : ℤ) < ((2^K : ℕ) : ℤ) := by rw [hP]; push_cast; exact P0lt
      exact_mod_cast this
    rw [toN, pc_split K _ _ P0n]
    have := pc_pos k (by omega)
    omega
  have sc : cnt ((B₀+e)/(2^j*m)) (i-1) = cnt ((B₀+e)/m) (i-1+j) := by
    rw [show (B₀+e)/(2^j*m) = (B₀+e)/m/2^j by rw [div_div, mul_comm], cnt_scale]
  rw [sc]
  rcases Nat.eq_zero_or_pos j with j0 | j0
  · subst j0
    have := CountRows.cnt_finer ((B₀+e)/m) i
    simp only [Nat.cast_zero, add_zero]
    omega
  · have sh := CountRows.cnt_shift ((B₀+e)/m) i (j-1)
    rw [show i + ((j-1 : ℕ) : ℤ) = i - 1 + j by omega] at sh
    omega

/-- A zero source numerator after at least one step: `j` target losses
against at most `j - 1` source losses. -/
theorem stop_zero {E : ℚ} {j : ℕ} (j1 : 1 ≤ j) (i : ℤ) (live : j < cnt E i) :
    cnt E i - j + 1 ≤ cnt (E / 2^j) (i-1) := by
  rw [cnt_scale]
  have sh := CountRows.cnt_shift E i (j-1)
  rw [show i + ((j-1 : ℕ) : ℤ) = i - 1 + j by omega] at sh
  omega

/-- The translate case: initial target deficit 1, source a positive integer
multiple after `j` steps. -/
theorem translate_count {A j : ℕ} (A1 : 1 ≤ A) (i : ℤ) (live : j < cnt 1 i) :
    cnt 1 i - j + 1 ≤ cnt ((A:ℚ) / 2^j) (i-1) := by
  rw [cnt_scale]
  have ineg : i < 0 := by
    by_contra h
    have : cnt 1 i = 0 := cnt_small one_pos (one_le_zpow₀ (by norm_num) (by omega))
    omega
  obtain ⟨L0, rfl⟩ : ∃ L0 : ℕ, i = -(L0:ℤ) := ⟨(-i).toNat, by omega⟩
  have c1 : cnt 1 (-(L0:ℤ)) = L0 := by
    have h1 : 1 ≤ 2^L0 := Nat.one_le_two_pow
    rw [cnt_neg, one_mul, show ((2:ℚ)^L0) = ((2^L0 : ℕ) : ℚ) by norm_cast, Int.ceil_natCast,
      show ((2^L0 : ℕ) : ℤ) - 1 = ((2^L0 - 1 : ℕ) : ℤ) by rw [Nat.cast_sub h1, Nat.cast_one],
      Int.toNat_natCast, pc_pow_sub_one]
  rw [c1] at live ⊢
  obtain ⟨L, hLi, hLv⟩ : ∃ L : ℕ, -(L0:ℤ) - 1 + j = -(L:ℤ) ∧ L = L0 + 1 - j :=
    ⟨L0 + 1 - j, by omega, rfl⟩
  rw [hLi, cnt_neg]
  have h1 : 1 ≤ 2^L := Nat.one_le_two_pow
  have key : ⌈(A:ℚ) * 2^L⌉ - 1 = ((2^L * (A-1) + (2^L - 1) : ℕ) : ℤ) := by
    rw [show (A:ℚ) * 2^L = ((A * 2^L : ℕ) : ℚ) by norm_cast, Int.ceil_natCast]
    have e2 : A * 2^L = 2^L * (A-1) + (2^L - 1) + 1 := by
      obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      zify [h1]
      ring
    rw [e2]
    generalize 2^L * (A-1) + (2^L - 1) = Q
    omega
  rw [key, Int.toNat_natCast, pc_split L _ _ (by omega), pc_pow_sub_one]
  omega

/-- The open-left gap test. -/
theorem gap_test {P x y w : ℚ} {H : ℕ} (ih : IH P) (fx : IsFusible x) (fy : IsFusible y)
    (xy : x < y) (yp : y < P) (y1 : 1 ≤ y) (grid : EnxLimit.Grid (y - x) H)
    (fw : IsFusible w) (lo : y - 1 < w) (hi : w ≤ y - 1 + bit H) : hmax x ≤ hmax y := by
  obtain ⟨z, fz, zy, zmax⟩ := exists_pred (t := y - 1) (by linarith)
  have isb : IsBase y z := ⟨fz, zy, zmax⟩
  have Gpos : 0 < gapOf z := gapOf_pos z
  have Gdef : gapOf z = 1 / 2^(hmax z + 1) := rfl
  have fS : IsFusible (z + gapOf z) := (succ_eq fz).1
  have below : y - 1 < z + gapOf z := base_lt_succ isb
  have Sw : z + gapOf z ≤ w := by
    by_contra h
    push Not at h
    exact (succ_eq fz).2 w fw ⟨by linarith, h⟩
  have DG : z + gapOf z + 1 - y ≤ gapOf z := by linarith
  have Du : z + gapOf z + 1 - y ≤ bit H := by linarith
  have xP : x < P := xy.trans yp
  rcases DG.lt_or_eq with DltG | DeqG
  · -- D < G: the target y lies in the window of Sz.
    have hS : hmax (z + gapOf z) = hmax z + 1 := hmax_succ fz
    have g0 : gapOf (z + gapOf z) = gapOf z / 2 := by
      show 1 / 2^(hmax (z + gapOf z) + 1) = gapOf z / 2
      rw [hS, Gdef]; ring
    have win : InW (z + gapOf z) y := by
      refine ⟨?_, by linarith⟩
      rw [g0]; linarith
    have top : x < z + gapOf z + 1 := by linarith
    obtain ⟨j, Y, ρ, fY, gY, dist, fρ, ρP, wρ, price, shift, belowY, stop⟩ :=
      CoarseMate.find_stop (P := P) (v := z + gapOf z) (F := x) (r := y) ih fS fy yp win top
    obtain ⟨M, hM⟩ : ∃ M, M = max H (hmax z + 1) := ⟨_, rfl⟩
    have HM : H ≤ M := by rw [hM]; exact le_max_left _ _
    have zM : hmax z + 1 ≤ M := by rw [hM]; exact le_max_right _ _
    obtain ⟨U, hU⟩ := gUp grid HM
    obtain ⟨V, hV⟩ : EnxLimit.Grid (gapOf z) M := by rw [Gdef]; exact gPow _ _ zM
    have bitM : z + gapOf z + 1 - y ≤ 1 / 2^M := by
      rcases le_total H (hmax z + 1) with h | h
      · rw [hM, max_eq_right h, ← Gdef]; exact DG
      · rw [hM, max_eq_left h]; exact Du
    obtain ⟨A, hA⟩ : ∃ A : ℤ, A = U - (2^j - 1) * V := ⟨_, rfl⟩
    have hN0 : y - x - (2^j - 1) * gapOf z = (A:ℚ) / 2^M := by
      rw [hU, hV, hA]; push_cast; ring
    have hY1 : Y + 1 - x = (A:ℚ) / 2^M + (z + gapOf z + 1 - y) := by
      rw [← hN0]
      rw [g0] at dist
      linear_combination (-1:ℚ) * dist
    have Apos : 0 ≤ A := by
      have h2 : (0:ℚ) < 2^M := by positivity
      have hpos : 0 < Y + 1 - x := by linarith
      have h3 : (0:ℚ) < ((A:ℚ) + 1) / 2^M := by rw [add_div]; linarith
      have h4 : (0:ℚ) < (A:ℚ) + 1 := (div_pos_iff_of_pos_right h2).mp h3
      have : (-1:ℤ) < A := by exact_mod_cast (by linarith : (-1:ℚ) < A)
      omega
    have m0 : 0 < gapOf (z + gapOf z) := gapOf_pos _
    have EY : Edef Y x = (Y + 1 - x) / (2^j * gapOf (z + gapOf z)) := by
      unfold Edef; rw [gY]
    have word : Pw (Edef Y x) (Edef Y ρ) := by
      intro i live
      rw [shift i] at live ⊢
      have live' : j < cnt ((z + gapOf z + 1 - y) / gapOf (z + gapOf z)) i := by
        unfold Edef at live; omega
      rcases Apos.lt_or_eq with Apos' | A0
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k:ℤ) = A := ⟨A.toNat, Int.toNat_of_nonneg Apos⟩
        have hkq : (k:ℚ) = (A:ℚ) := by rw [← hk, Int.cast_natCast]
        have dm : (1 / 2^M : ℚ) / gapOf (z + gapOf z) = (2:ℚ)^(((hmax z + 2 : ℕ) : ℤ) - M) := by
          rw [g0, Gdef, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
          field_simp
          ring
        rw [EY, hY1]
        exact stop_gain (k := k) m0 (by linarith) bitM dm (by omega)
          (by rw [hkq]; ring) i live'
      · have j1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · exfalso
            subst h0
            rw [← A0] at hN0
            simp at hN0
            linarith
          · exact h0
        have EYz : Edef Y x = Edef (z + gapOf z) y / 2^j := by
          rw [EY, hY1, ← A0]
          unfold Edef
          simp only [Int.cast_zero, zero_div, zero_add]
          ring
        rw [EYz]
        exact stop_zero j1 i (by omega)
    have hρ := MonP.main ih Y fY x ρ fx fρ wρ belowY stop xP ρP word
    omega
  · -- D = G: y = z + 1 is a translate; start at z with the IH-priced partner y - G.
    have yz : y = z + 1 := by linarith
    obtain ⟨p, iv⟩ := cell_iv isb
    obtain ⟨fρ0, price0⟩ := cell_exact ih fy yp iv
    obtain ⟨-, hB, hE, wρ0, ltρ0⟩ := descent_value iv
    have cr : cellRest z y = 1 := by
      unfold cellRest
      rw [show z + gapOf z + 1 - y = gapOf z by linarith]
      exact div_self Gpos.ne'
    have p0 : p = 0 := by
      rw [cr] at hB
      by_contra h
      have h2 : (2:ℚ) ≤ 2^p := by
        calc (2:ℚ) = 2^1 := by norm_num
          _ ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [le_div_iff₀ (by positivity), one_mul] at hB
      linarith
    subst p0
    have E1 : Edef z (partner z (z + gapOf z) y 0) = 1 := by rw [hE, cr]; norm_num
    have top : x < z + 1 := by linarith
    obtain ⟨j, Y, ρ, fY, gY, dist, fρ, ρP, wρ, price, shift, belowY, stop⟩ :=
      CoarseMate.find_stop (P := P) (v := z) (F := x) (r := partner z (z + gapOf z) y 0)
        ih fz fρ0 (ltρ0.trans yp) wρ0 top
    have Hz : H ≤ hmax z + 1 := by
      by_contra h
      push Not at h
      have h1 := bit_lt h
      have hb : bit (hmax z + 1) = gapOf z := rfl
      linarith
    obtain ⟨U, hU⟩ := gUp grid Hz
    have hUG : y - x = (U:ℚ) * gapOf z := by rw [hU, Gdef]; ring
    have hY1 : Y + 1 - x = ((U - (2^(j+1) - 2) : ℤ) : ℚ) * gapOf z := by
      push_cast
      linear_combination hUG - dist - yz
    have Apos : 0 < U - (2^(j+1) - 2) := by
      by_contra h
      push Not at h
      have h' : ((U - (2^(j+1) - 2) : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
      have h'' := mul_le_mul_of_nonneg_right h' Gpos.le
      rw [zero_mul, ← hY1] at h''
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k:ℤ) = U - (2^(j+1) - 2) := ⟨_, Int.toNat_of_nonneg Apos.le⟩
    have hkq : ((U - (2^(j+1) - 2) : ℤ) : ℚ) = (k:ℚ) := by rw [← hk, Int.cast_natCast]
    have EYk : Edef Y x = (k:ℚ) / 2^j := by
      unfold Edef
      rw [gY, hY1, hkq, mul_div_mul_right _ _ Gpos.ne']
    have word : Pw (Edef Y x) (Edef Y ρ) := by
      intro i live
      rw [shift i, E1] at live ⊢
      rw [EYk]
      exact translate_count (by omega) i (by omega)
    have hρ := MonP.main ih Y fY x ρ fx fρ wρ belowY stop xP ρP word
    omega

/-- Integration slot `Gap`: the test at
`x = F`, `y = r`, `λ = u`. -/
theorem Gap_proved : Integration.Gap := by
  unfold Integration.Gap
  intro C n P v F g f hH x lo hi fx
  have row := f.row
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv f.ih
  have rp : ref P v n < P := (descent_value row.iv).2.2.2.2
  obtain ⟨wlo, -⟩ := (PredecessorRollback.window_iff row.iv.1 P n).mp row.iv
  have dpos : 0 < gapOf v / 2^n := by have := gapOf_pos v; positivity
  have hZ : Z v = v + 2 * gapOf v := rfl
  have sum : F + g = Z v - gapOf v / 2^n + ref P v n := by
    rw [PredecessorRollback.ref_value]; linarith [row.split.value]
  have Fr : F < ref P v n := by linarith [row.high.2]
  have r1 : 1 ≤ ref P v n := by
    have h1 : gapOf v / 2^n ≤ gapOf v :=
      div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
    have h2 : gapOf v ≤ 1 := by
      unfold gapOf
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    linarith [row.band]
  have hv : hmax v ≤ hmax g := by omega
  have gg : EnxLimit.Grid g (hmax g) := Splits.gridF row.split.right le_rfl
  have gv : EnxLimit.Grid v (hmax g) := Splits.gridF row.iv.1 hv
  have g2 : EnxLimit.Grid (2 * gapOf v) (hmax g) := by
    rw [Splits.two_gap]; exact gPow _ _ hv
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g) := by
    have e : gapOf v / 2^n = 1 / 2^(hmax v + 1 + n) := by unfold gapOf; ring
    rw [e]; exact gPow _ _ hH
  have grid : EnxLimit.Grid (ref P v n - F) (hmax g) := by
    have e : ref P v n - F = g - (v + 2 * gapOf v - gapOf v / 2^n) := by linarith
    rw [e]; exact gSub gg (gSub (gAdd gv g2) gd)
  have hle := gap_test f.ih row.split.left fr Fr rp r1 grid fx lo hi
  exact absurd f.loss (Nat.not_lt.mpr hle)

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_gap.stop_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_gap.stop_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_gap.translate_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_gap.gap_test
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_gap.Gap_proved

end FusibleNumber.TheoremC.HeightBridge.EB.L_gap
