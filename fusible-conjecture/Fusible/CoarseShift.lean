module

public import Fusible.LowRows
public import Fusible.MonP

@[expose] public section

/-!
# Coarse-shift obstruction

The shared terminal step of the core: at a first successor `u = S P` of a paired HIGH row over a
**non-successor** base `v`, no fusible limit `w < v + 1` has the form `w = u - k·H` with `k ≥ 1`,
`H = m(v)·2^-n`. Proof: ENX limit lowering puts `w₀ = w - m(P) = P - k·H` in `F` with
`h(w₀) > h(P)` (its gap is below `m(P)` since `w` is a limit). The reference `r = T P` is fusible by
smaller Good and `h(r) < h(P)` by the canonical split. At a non-successor base the stopping frame of
 is `v` itself, and the prefix test (`prefix_pw`) gives MON*'s word
test, so `h(w₀) ≤ h(r) < h(P)`. Good is used only strictly below `P`.
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace CS

/-- **Prefix test**: an odd-or-any positive multiple `j·2^-(m+1)`
followed by half of a deficit `R ∈ (0, 2^-m]` passes the word test against `R`: the bits of the
multiple come strictly before the whole nonterminating word of `R/2`. -/
theorem prefix_pw {m j : ℕ} (hj : 1 ≤ j) {R : ℚ} (hR0 : 0 < R) (hR1 : R ≤ 1 / 2 ^ m) :
    Pw ((j : ℚ) / 2 ^ (m + 1) + R / 2) R := by
  intro i hi
  have hRi : (2 : ℚ) ^ i < R := by
    by_contra h; push_neg at h
    have := cnt_small hR0 h; omega
  have him : i < -(m : ℤ) := by
    by_contra h; push_neg at h
    have h1 : (2 : ℚ) ^ (-(m : ℤ)) ≤ 2 ^ i := zpow_le_zpow_right₀ (by norm_num) h
    have h2 : (2 : ℚ) ^ (-(m : ℤ)) = 1 / 2 ^ m := by rw [zpow_neg, zpow_natCast, one_div]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i = -((m + 1 + t : ℕ) : ℤ) := ⟨(-i - m - 1).toNat, by omega⟩
  subst ht
  have hi1 : -((m + 1 + t : ℕ) : ℤ) - 1 = -((m + 2 + t : ℕ) : ℤ) := by push_cast; ring
  rw [hi1, cnt_neg]
  rw [cnt_neg] at hi ⊢
  -- the ceiling of the deficit part
  have hpos : (0 : ℚ) < R * 2 ^ (m + 1 + t) := by positivity
  have c1 : (1 : ℤ) ≤ ⌈R * 2 ^ (m + 1 + t)⌉ := by
    have h0 := Int.le_ceil (R * 2 ^ (m + 1 + t))
    have : (0 : ℤ) < ⌈R * 2 ^ (m + 1 + t)⌉ := by exact_mod_cast lt_of_lt_of_le hpos h0
    omega
  have cle : ⌈R * 2 ^ (m + 1 + t)⌉ ≤ 2 ^ (t + 1) := by
    rw [Int.ceil_le]
    have h1 : R * 2 ^ (m + 1 + t) ≤ 1 / 2 ^ m * 2 ^ (m + 1 + t) :=
      mul_le_mul_of_nonneg_right hR1 (by positivity)
    have e : (1 : ℚ) / 2 ^ m * 2 ^ (m + 1 + t) = 2 ^ (t + 1) := by
      rw [show m + 1 + t = m + (t + 1) by ring, pow_add]; field_simp
    push_cast; linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, (c' : ℤ) = ⌈R * 2 ^ (m + 1 + t)⌉ - 1 :=
    ⟨(⌈R * 2 ^ (m + 1 + t)⌉ - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hX : ((j : ℚ) / 2 ^ (m + 1) + R / 2) * 2 ^ (m + 2 + t)
      = ((j * 2 ^ (t + 1) : ℕ) : ℚ) + R * 2 ^ (m + 1 + t) := by
    push_cast; field_simp; ring
  rw [hX, Int.ceil_natCast_add]
  have e1 : ((j * 2 ^ (t + 1) : ℕ) : ℤ) + ⌈R * 2 ^ (m + 1 + t)⌉ - 1
      = ((2 ^ (t + 1) * j + c' : ℕ) : ℤ) := by
    push_cast; rw [hc']; ring
  have e2 : (⌈R * 2 ^ (m + 1 + t)⌉ - 1).toNat = c' := by omega
  rw [e1, Int.toNat_natCast, e2]
  have hlt : c' < 2 ^ (t + 1) := by
    have : (c' : ℤ) < 2 ^ (t + 1) := by rw [hc']; linarith
    exact_mod_cast this
  rw [pc_split (t + 1) j c' hlt]
  have := FusibleNumber.pc_pos j (by omega)
  omega

theorem inv_pow_grid {j m : ℕ} (h : j ≤ m) (k : ℕ) : EnxLimit.Grid ((k : ℚ) * (1 / 2 ^ j)) m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(k * 2 ^ d : ℕ), by push_cast; rw [pow_add]; field_simp⟩

/-- **Coarse-shift obstruction** at a non-successor base. -/
theorem coarse_shift {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (v0 : 0 < v) (ns : ¬ IsSucc v)
    (ih : HeightIHFromOne P) {w : ℚ} (hw : IsFusible w) (hwl : ¬ IsSucc w) (hw0 : 0 < w) {k : ℕ}
    (hwd : w = S P - k * (gapOf v / 2 ^ n)) (hwv : w < v + 1) : False := by
  have hP : IsFusible P := row.pred.1
  have iv := row.window
  have hv : IsFusible v := iv.1
  have g0 : 0 < gapOf v := gapOf_pos v
  have g1 : gapOf v ≤ 1 / 2 := by
    calc gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
      _ ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = 1 / 2 := by norm_num
  have H0 : 0 < gapOf v / 2 ^ n := by positivity
  have Hg : gapOf v / 2 ^ n ≤ gapOf v := div_le_self g0.le (one_le_pow₀ (by norm_num))
  have hH : (1 : ℚ) / 2 ^ (hmax v + (n + 1)) = gapOf v / 2 ^ n := by
    unfold gapOf
    rw [show hmax v + (n + 1) = (hmax v + 1) + n by ring, pow_add]; field_simp
  have gP : gapOf P = 1 / 2 ^ (hmax P + 1) := rfl
  have gPpos : 0 < gapOf P := gapOf_pos P
  -- `P` lies in the window of `S P`
  have lim : Limit (edge v (S v) n) := by
    simpa only [edges, FusibleNumber.Theorem6.edge] using FusibleNumber.Theorem6.edge_limit hv v0 n
  have le0 : edge v (S v) n ≤ S P := iv.2.2.2.2.1
  have lo : edge v (S v) n ≤ P := by
    by_contra hlt; push_neg at hlt
    rcases lt_or_eq_of_le le0 with h | h
    · exact (succ_eq hP).2 _ lim.1 ⟨hlt, h⟩
    · exact lim.2.2 ⟨P, hP, h⟩
  have e0 : edge v (S v) n = v + gapOf v + 1 - gapOf v / 2 ^ n := by unfold edge; simp only [S]; ring
  have e1 : S v + 1 - (S v - v) / 2 ^ (n + 1) = v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := by
    simp only [S]; rw [pow_succ]; ring
  have hiS : S P < S v + 1 - (S v - v) / 2 ^ (n + 1) := iv.2.2.2.2.2
  rw [e1] at hiS
  have hiS' : P + gapOf P < v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := hiS
  have lo' : v + gapOf v + 1 - gapOf v / 2 ^ n ≤ P := e0 ▸ lo
  have hi' : P < v + gapOf v + 1 - gapOf v / 2 ^ n / 2 := by linarith
  have ivP : InIv v (S v) P n := ⟨iv.1, iv.2.1, iv.2.2.1, iv.2.2.2.1, lo, by rw [e1]; exact hi'⟩
  -- the reference `r = T P` and the fixed child `c`
  have ihP : IH P := fun t ht hlt => (ih t ht hlt).1
  have hr : IsFusible (partner v (S v) P n) := membership hP ivP ihP
  have req : partner v (S v) P n = 2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n := by
    simp only [partner, S]; ring
  rw [req] at hr
  obtain ⟨hcF, hcH⟩ := Splits.sj_fus hv (n + 1)
  have ceq : Splits.sj v (n + 1) = v + 2 * gapOf v - gapOf v / 2 ^ n := by rw [Splits.sj_c, hH]
  have cr : |Splits.sj v (n + 1) - (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n)| < 1 := by
    rw [ceq, abs_lt]; constructor <;> linarith
  obtain ⟨-, hcK, hrK⟩ := Splits.fuse_lb (v := P) hcF hr cr (by rw [ceq]; ring)
  rw [hcH] at hcK
  -- lower the limit `w` by one grid unit
  have gw : EnxLimit.Grid w (hmax P + 1) := by
    rw [hwd]
    have g1 : EnxLimit.Grid P (hmax P + 1) := Splits.gridF hP (by omega)
    have g2 : EnxLimit.Grid (gapOf P) (hmax P + 1) := by
      rw [gP]; simpa using inv_pow_grid (le_refl (hmax P + 1)) 1
    have g3 : EnxLimit.Grid ((k : ℚ) * (gapOf v / 2 ^ n)) (hmax P + 1) := by
      rw [← hH]; exact inv_pow_grid (by omega) k
    exact gSub (gAdd g1 g2) g3
  have hw0F : IsFusible (w - 1 / 2 ^ (hmax P + 1)) := limit_sub_grid hw hw0 hwl gw
  have w₀eq : w - 1 / 2 ^ (hmax P + 1) = P - k * (gapOf v / 2 ^ n) := by
    rw [hwd, ← gP]; simp only [S]; ring
  rw [w₀eq] at hw0F
  -- `h(w₀) > h(P)`: the next fusible after `w₀` is strictly below the limit `w`
  have tall : hmax P + 1 < hmax (P - k * (gapOf v / 2 ^ n)) + 1 := by
    obtain ⟨-, gap⟩ := succ_eq hw0F
    have nb := gap w hw
    have wv : w = (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax P + 1) := by rw [← w₀eq]; ring
    have le : (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) ≤ w := by
      by_contra h; push_neg at h
      exact nb ⟨by rw [wv]; linarith [gP ▸ gPpos], h⟩
    have ne : (P - k * (gapOf v / 2 ^ n)) + 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) ≠ w :=
      fun e => hwl ⟨_, hw0F, e.symm⟩
    have lt : (1 : ℚ) / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) < 1 / 2 ^ (hmax P + 1) := by
      have := lt_of_le_of_ne le ne; rw [wv] at this; linarith
    by_contra h; push_neg at h
    have : (1 : ℚ) / 2 ^ (hmax P + 1) ≤ 1 / 2 ^ (hmax (P - k * (gapOf v / 2 ^ n)) + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
    linarith
  -- the deficit at `v` forces `k ≥ 2^n`
  have kpos : (0 : ℚ) < k * (gapOf v / 2 ^ n) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      have : w = S P := by rw [hwd, h]; simp
      exact hwl ⟨P, hP, this⟩
    · have : (0 : ℚ) < k := by exact_mod_cast h
      positivity
  have w₀v : P - k * (gapOf v / 2 ^ n) < v + 1 := by
    rw [← w₀eq]; have : (0 : ℚ) < 1 / 2 ^ (hmax P + 1) := by positivity
    linarith
  have k2 : 2 ^ n ≤ k := by
    by_contra h; push_neg at h
    have h' : ((k : ℚ) + 1) ≤ 2 ^ n := by exact_mod_cast h
    have : ((k : ℚ) + 1) * (gapOf v / 2 ^ n) ≤ gapOf v := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le k2
  -- the word test at `v`
  have R0 : 0 < Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) := by
    unfold Edef; apply div_pos _ g0; linarith
  have R1 : Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) ≤ 1 / 2 ^ n := by
    unfold Edef; rw [div_le_iff₀ g0]
    have : 1 / 2 ^ n * gapOf v = gapOf v / 2 ^ n := by ring
    linarith
  have hE : Edef v (P - k * (gapOf v / 2 ^ n)) = ((2 * x + 1 : ℕ) : ℚ) / 2 ^ (n + 1)
      + Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) / 2 := by
    unfold Edef; rw [hx]; push_cast
    rw [pow_succ]; field_simp; ring
  have pw : Pw (Edef v (P - k * (gapOf v / 2 ^ n)))
      (Edef v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n)) := by
    rw [hE]; exact prefix_pw (by omega) R0 R1
  have inW : InW v (2 * P - 1 - v - 2 * gapOf v + gapOf v / 2 ^ n) := by
    unfold InW; constructor <;> linarith
  have mon := MonP.monStar P ihP v _ _ hv ns hr inW hw0F w₀v (by linarith) (by linarith) pw
  omega

end CS
end
end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.CS.prefix_pw
#print axioms FusibleNumber.TheoremC.HeightBridge.CS.coarse_shift
