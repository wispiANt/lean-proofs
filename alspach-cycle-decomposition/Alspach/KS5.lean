module

public import Alspach.KS5Lang
public import Alspach.KS5Data27
public import Alspach.KS5Data28a
public import Alspach.KS5Data28b
public import Alspach.KS5Data29a
public import Alspach.KS5Data29b
public import Alspach.KS5Data30
public import Alspach.KS5Data31

@[expose] public section

/-!
# KS5: V Lemma 12 (`5sandHamsKn-S`, §7.3)

**V Lemma 12.** If `S ∈ {{1,2,3,4}, {1,2,3,4,6}, {1,...,5,7}, {1,...,7}, {1,...,8}}` and
`n ≥ 2 max(S) + 1`, `r ≥ 0`, `h ≥ 2` satisfy `5r + h = ⌊(n-1)/2⌋ - |S|`, then `K_n - ⟨S⟩_n` has a
`(5^{rn}, n^h)`-decomposition.

`K_n - ⟨S⟩_n` is `⟨{1, ..., ⌊n/2⌋} \ S⟩_n` (`completeEdges_eq_circulant`); the statements below are
`Mixed5 n (Icc 1 (n / 2) \ S) r h` (`Mixed5`: a perfect matching is removed when `n` is even, V §2).
`n ≥ 2 max(S) + 1` is implied by `h ≥ 2` and the sum condition, so it is not a hypothesis.

Proof as in V. Each case removes V's set `S_r` (`SA`, ..., `SE`), partitioned into difference
quintuples (`quintsA`, ..., `quintsE`: the appendix Tables 27–31 for small `r`, kernel-checked in
`KS5Data*`; Langford and hooked Langford sequences through `quints_perfect`,
`quints_hooked` for large `r`), and decomposes the rest, `{top+1, ..., ⌊n/2⌋}` or
`{top} ∪ {top+2, ..., ⌊n/2⌋}`, into Hamilton cycles by V Lemma 10 (`H4.hamPM_bm`) or V Lemmas 90/91
(`H4.hamPM_gap`). `r = 0` uses the same two lemmas. The small special cases (Case C and D with
`r = 1`, Case E with `r ∈ {1, 2}`) use V Theorem 87 (`Alspach.bfm`) for the pairs V names; in Case E
with `r = 1`, `n ∈ {31, ..., 34}` they are V's modulo `n` quintuples and `⟨{13}⟩_n` (`DeanV.ham_unit`).
V writes `⟨14, ..., ⌊n/2⌋⟩` (Case D, `r = 1`) and `⟨18, ...⟩` (Case E, `r = 2`) for the tails;
the sets left are `{15, ...}` and `{21, ...}`, which is what is used here.
-/

namespace Alspach
namespace KS5

open Finset

variable {n : ℕ} [NeZero n]

/-! ## Membership in V's sets -/

theorem hk_iff (r a b : ℕ) : (r % 4 == a || r % 4 == b) = true ↔ r % 4 = a ∨ r % 4 = b := by
  simp

theorem mem_blk' {lo top x r a b : ℕ} :
    x ∈ blk lo top (r % 4 == a || r % 4 == b) ↔
      ((r % 4 = a ∨ r % 4 = b) ∧ (x = top + 1 ∨ lo ≤ x ∧ x ≤ top - 1)) ∨
      (¬ (r % 4 = a ∨ r % 4 = b) ∧ lo ≤ x ∧ x ≤ top) := by
  rw [mem_blk, hk_iff, ← Bool.not_eq_true, hk_iff]

theorem mem_SA {r x : ℕ} : x ∈ SA r ↔ ((r % 4 = 1 ∨ r % 4 = 2) ∧
    (x = 5 * r + 5 ∨ 5 ≤ x ∧ x ≤ 5 * r + 3)) ∨ (¬ (r % 4 = 1 ∨ r % 4 = 2) ∧ 5 ≤ x ∧ x ≤ 5 * r + 4) := by
  rw [SA, mem_blk']
  constructor <;> intro h <;> omega

theorem mem_SB {r x : ℕ} : x ∈ SB r ↔ x = 5 ∨ ((r % 4 = 0 ∨ r % 4 = 1) ∧
    (x = 5 * r + 6 ∨ 7 ≤ x ∧ x ≤ 5 * r + 4)) ∨ (¬ (r % 4 = 0 ∨ r % 4 = 1) ∧ 7 ≤ x ∧ x ≤ 5 * r + 5) := by
  rw [SB, mem_insert, mem_blk']
  constructor <;> intro h <;> omega

theorem mem_SC {r x : ℕ} : x ∈ SC r ↔ x = 6 ∨ ((r % 4 = 0 ∨ r % 4 = 3) ∧
    (x = 5 * r + 7 ∨ 8 ≤ x ∧ x ≤ 5 * r + 5)) ∨ (¬ (r % 4 = 0 ∨ r % 4 = 3) ∧ 8 ≤ x ∧ x ≤ 5 * r + 6) := by
  rw [SC, mem_insert, mem_blk']
  constructor <;> intro h <;> omega

theorem mem_SD {r x : ℕ} : x ∈ SD r ↔ ((r % 4 = 2 ∨ r % 4 = 3) ∧
    (x = 5 * r + 8 ∨ 8 ≤ x ∧ x ≤ 5 * r + 6)) ∨ (¬ (r % 4 = 2 ∨ r % 4 = 3) ∧ 8 ≤ x ∧ x ≤ 5 * r + 7) := by
  rw [SD, mem_blk']
  constructor <;> intro h <;> omega

theorem mem_SE {r x : ℕ} : x ∈ SE r ↔ ((r % 4 = 1 ∨ r % 4 = 2) ∧
    (x = 5 * r + 9 ∨ 9 ≤ x ∧ x ≤ 5 * r + 7)) ∨ (¬ (r % 4 = 1 ∨ r % 4 = 2) ∧ 9 ≤ x ∧ x ≤ 5 * r + 8) := by
  rw [SE, mem_blk']
  constructor <;> intro h <;> omega

/-! ## Difference quintuples partitioning `S_r`, every `r` -/

/-- Case A: `S_r` for `r ≥ 1` (Table 27 for `r ≤ 6`, Langford/hooked Langford of defect 4). -/
theorem quintsA {r : ℕ} (hr : 1 ≤ r) (hn : 2 * (5 * r + 5) < n) : Quints n (SA r) r := by
  by_cases hs : r ≤ 6
  · interval_cases r
    · exact t27_1_quints (by omega)
    · exact t27_2_quints (by omega)
    · exact t27_3_quints (by omega)
    · exact t27_4_quints (by omega)
    · exact t27_5_quints (by omega)
    · exact t27_6_quints (by omega)
  by_cases hp : r % 4 = 0 ∨ r % 4 = 3
  · have T := Langford.V_KS5_A_a r (by omega) hp
    rw [show 3 * r + 3 = 4 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_perfect (n := n) (d := 4) (m := r) (by omega) T (by omega))
      (fun x => ?_)
    rw [mem_Icc, mem_SA]
    constructor <;> intro h <;> omega
  · have T := Langford.V_KS5_A_b r (by omega) (by omega)
    rw [show 3 * r + 4 = 4 + 3 * r by omega, show 3 * r + 3 = 4 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_hooked (n := n) (d := 4) (m := r) (by omega) (by omega) T
      (by omega)) (fun x => ?_)
    rw [mem_insert, mem_Icc, mem_SA]
    constructor <;> intro h <;> omega

/-- Case B: `S_r` for `r ≥ 1` (Table 28 for `r ≤ 30`; then `S_2` and Langford/hooked Langford
of order `r - 2` and defect 15). -/
theorem quintsB {r : ℕ} (hr : 1 ≤ r) (hn : 2 * (5 * r + 6) < n) : Quints n (SB r) r := by
  by_cases hs : r ≤ 30
  · interval_cases r
    · exact t28_1_quints (by omega)
    · exact t28_2_quints (by omega)
    · exact t28_3_quints (by omega)
    · exact t28_4_quints (by omega)
    · exact t28_5_quints (by omega)
    · exact t28_6_quints (by omega)
    · exact t28_7_quints (by omega)
    · exact t28_8_quints (by omega)
    · exact t28_9_quints (by omega)
    · exact t28_10_quints (by omega)
    · exact t28_11_quints (by omega)
    · exact t28_12_quints (by omega)
    · exact t28_13_quints (by omega)
    · exact t28_14_quints (by omega)
    · exact t28_15_quints (by omega)
    · exact t28_16_quints (by omega)
    · exact t28_17_quints (by omega)
    · exact t28_18_quints (by omega)
    · exact t28_19_quints (by omega)
    · exact t28_20_quints (by omega)
    · exact t28_21_quints (by omega)
    · exact t28_22_quints (by omega)
    · exact t28_23_quints (by omega)
    · exact t28_24_quints (by omega)
    · exact t28_25_quints (by omega)
    · exact t28_26_quints (by omega)
    · exact t28_27_quints (by omega)
    · exact t28_28_quints (by omega)
    · exact t28_29_quints (by omega)
    · exact t28_30_quints (by omega)
  have h2 : Quints n (SB 2) 2 := t28_2_quints (by omega)
  have b2 : ∀ x ∈ SB 2, 1 ≤ x ∧ x ≤ 15 := by
    intro x hx; rw [mem_SB] at hx; omega
  by_cases hp : r % 4 = 2 ∨ r % 4 = 3
  · have T := Langford.V_KS5_B_a r (by omega) hp
    rw [show 3 * r + 8 = 15 + 3 * (r - 2) - 1 by omega] at T
    have hL := quints_perfect (n := n) (d := 15) (m := r - 2) (by omega) T (by omega)
    refine quints_union' h2 hL (fun x => ?_) (fun x h1 h2 => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by omega)
    · rw [mem_Icc, mem_SB, mem_SB]
      constructor <;> intro h <;> omega
    · have := b2 x h1; rw [mem_Icc] at h2; omega
    · have := b2 x hx; omega
    · rw [mem_Icc] at hx; omega
  · have T := Langford.V_KS5_B_b r (by omega) (by omega)
    rw [show 3 * r + 9 = 15 + 3 * (r - 2) by omega,
      show 3 * r + 8 = 15 + 3 * (r - 2) - 1 by omega] at T
    have hL := quints_hooked (n := n) (d := 15) (m := r - 2) (by omega) (by omega) T (by omega)
    refine quints_union' h2 hL (fun x => ?_) (fun x h1 h2 => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by omega)
    · rw [mem_insert, mem_Icc, mem_SB, mem_SB]
      constructor <;> intro h <;> omega
    · have := b2 x h1; rw [mem_insert, mem_Icc] at h2; omega
    · have := b2 x hx; omega
    · rw [mem_insert, mem_Icc] at hx; omega

/-- Case C: `S_r` for `r ≥ 2` (Table 29 for `r ≤ 32`; then `S_2` and Langford/hooked Langford
of order `r - 2` and defect 16). -/
theorem quintsC {r : ℕ} (hr : 2 ≤ r) (hn : 2 * (5 * r + 7) < n) : Quints n (SC r) r := by
  by_cases hs : r ≤ 32
  · interval_cases r
    · exact t29_2_quints (by omega)
    · exact t29_3_quints (by omega)
    · exact t29_4_quints (by omega)
    · exact t29_5_quints (by omega)
    · exact t29_6_quints (by omega)
    · exact t29_7_quints (by omega)
    · exact t29_8_quints (by omega)
    · exact t29_9_quints (by omega)
    · exact t29_10_quints (by omega)
    · exact t29_11_quints (by omega)
    · exact t29_12_quints (by omega)
    · exact t29_13_quints (by omega)
    · exact t29_14_quints (by omega)
    · exact t29_15_quints (by omega)
    · exact t29_16_quints (by omega)
    · exact t29_17_quints (by omega)
    · exact t29_18_quints (by omega)
    · exact t29_19_quints (by omega)
    · exact t29_20_quints (by omega)
    · exact t29_21_quints (by omega)
    · exact t29_22_quints (by omega)
    · exact t29_23_quints (by omega)
    · exact t29_24_quints (by omega)
    · exact t29_25_quints (by omega)
    · exact t29_26_quints (by omega)
    · exact t29_27_quints (by omega)
    · exact t29_28_quints (by omega)
    · exact t29_29_quints (by omega)
    · exact t29_30_quints (by omega)
    · exact t29_31_quints (by omega)
    · exact t29_32_quints (by omega)
  have h2 : Quints n (SC 2) 2 := t29_2_quints (by omega)
  have b2 : ∀ x ∈ SC 2, 1 ≤ x ∧ x ≤ 16 := by
    intro x hx; rw [mem_SC] at hx; omega
  by_cases hp : r % 4 = 1 ∨ r % 4 = 2
  · have T := Langford.V_KS5_C_a r (by omega) hp
    rw [show 3 * r + 9 = 16 + 3 * (r - 2) - 1 by omega] at T
    have hL := quints_perfect (n := n) (d := 16) (m := r - 2) (by omega) T (by omega)
    refine quints_union' h2 hL (fun x => ?_) (fun x h1 h2 => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by omega)
    · rw [mem_Icc, mem_SC, mem_SC]
      constructor <;> intro h <;> omega
    · have := b2 x h1; rw [mem_Icc] at h2; omega
    · have := b2 x hx; omega
    · rw [mem_Icc] at hx; omega
  · have T := Langford.V_KS5_C_b r (by omega) (by omega)
    rw [show 3 * r + 10 = 16 + 3 * (r - 2) by omega,
      show 3 * r + 9 = 16 + 3 * (r - 2) - 1 by omega] at T
    have hL := quints_hooked (n := n) (d := 16) (m := r - 2) (by omega) (by omega) T (by omega)
    refine quints_union' h2 hL (fun x => ?_) (fun x h1 h2 => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by omega)
    · rw [mem_insert, mem_Icc, mem_SC, mem_SC]
      constructor <;> intro h <;> omega
    · have := b2 x h1; rw [mem_insert, mem_Icc] at h2; omega
    · have := b2 x hx; omega
    · rw [mem_insert, mem_Icc] at hx; omega

/-- Case D: `S_r` for `r ≥ 2` (Table 30 for `r ≤ 12`, Langford/hooked Langford of defect 7). -/
theorem quintsD {r : ℕ} (hr : 2 ≤ r) (hn : 2 * (5 * r + 8) < n) : Quints n (SD r) r := by
  by_cases hs : r ≤ 12
  · interval_cases r
    · exact t30_2_quints (by omega)
    · exact t30_3_quints (by omega)
    · exact t30_4_quints (by omega)
    · exact t30_5_quints (by omega)
    · exact t30_6_quints (by omega)
    · exact t30_7_quints (by omega)
    · exact t30_8_quints (by omega)
    · exact t30_9_quints (by omega)
    · exact t30_10_quints (by omega)
    · exact t30_11_quints (by omega)
    · exact t30_12_quints (by omega)
  by_cases hp : r % 4 = 0 ∨ r % 4 = 1
  · have T := Langford.V_KS5_D_a r (by omega) hp
    rw [show 3 * r + 6 = 7 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_perfect (n := n) (d := 7) (m := r) (by omega) T (by omega))
      (fun x => ?_)
    rw [mem_Icc, mem_SD]
    constructor <;> intro h <;> omega
  · have T := Langford.V_KS5_D_b r (by omega) (by omega)
    rw [show 3 * r + 7 = 7 + 3 * r by omega, show 3 * r + 6 = 7 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_hooked (n := n) (d := 7) (m := r) (by omega) (by omega) T
      (by omega)) (fun x => ?_)
    rw [mem_insert, mem_Icc, mem_SD]
    constructor <;> intro h <;> omega

/-- Case E: `S_r` for `r ≥ 3` (Table 31 for `r ≤ 14`, Langford/hooked Langford of defect 8). -/
theorem quintsE {r : ℕ} (hr : 3 ≤ r) (hn : 2 * (5 * r + 9) < n) : Quints n (SE r) r := by
  by_cases hs : r ≤ 14
  · interval_cases r
    · exact t31_3_quints (by omega)
    · exact t31_4_quints (by omega)
    · exact t31_5_quints (by omega)
    · exact t31_6_quints (by omega)
    · exact t31_7_quints (by omega)
    · exact t31_8_quints (by omega)
    · exact t31_9_quints (by omega)
    · exact t31_10_quints (by omega)
    · exact t31_11_quints (by omega)
    · exact t31_12_quints (by omega)
    · exact t31_13_quints (by omega)
    · exact t31_14_quints (by omega)
  by_cases hp : r % 4 = 0 ∨ r % 4 = 3
  · have T := Langford.V_KS5_E_a r (by omega) hp
    rw [show 3 * r + 7 = 8 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_perfect (n := n) (d := 8) (m := r) (by omega) T (by omega))
      (fun x => ?_)
    rw [mem_Icc, mem_SE]
    constructor <;> intro h <;> omega
  · have T := Langford.V_KS5_E_b r (by omega) (by omega)
    rw [show 3 * r + 8 = 8 + 3 * r by omega, show 3 * r + 7 = 8 + 3 * r - 1 by omega] at T
    refine quints_congr (quints_hooked (n := n) (d := 8) (m := r) (by omega) (by omega) T
      (by omega)) (fun x => ?_)
    rw [mem_insert, mem_Icc, mem_SE]
    constructor <;> intro h <;> omega

/-! ## The Hamilton parts -/

/-- `k` Hamilton cycles on `⟨{(n-1)/2 + 1 - k, ..., ⌊n/2⌋}⟩_n` (V Lemma 10; `k = 0`: the matching). -/
theorem hamPM_tail {k : ℕ} (hk : k ≤ (n - 1) / 2) :
    H4.HamPM n (Icc ((n - 1) / 2 + 1 - k) (n / 2)) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.sub_zero]; exact H4.hamPM_zero
  · exact H4.hamPM_bm hk0 hk

/-- Finish with V Lemma 10: the rest is `{top+1, ..., ⌊n/2⌋}`. -/
theorem finish_perf {S0 A : Finset ℕ} {r h top : ℕ} (hq : Quints n A r)
    (hU : ∀ x, x ∈ Icc 1 (n / 2) \ S0 ↔ x ∈ A ∨ (top + 1 ≤ x ∧ x ≤ n / 2))
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ top) (htop : top + h = (n - 1) / 2) :
    Mixed5 n (Icc 1 (n / 2) \ S0) r h := by
  have hH := hamPM_tail (n := n) (k := h) (by omega)
  rw [show (n - 1) / 2 + 1 - h = top + 1 by omega] at hH
  refine mixed5_union' hq hH (fun x => by rw [hU, mem_Icc]) (fun x hx hx' => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_Icc] at hx'; have := hA x hx; omega
  · have := hA x hx; omega
  · rw [mem_Icc] at hx; omega

/-- Finish with V Lemmas 90/91: the rest is `{top} ∪ {top+2, ..., ⌊n/2⌋}`. -/
theorem finish_hook {S0 A : Finset ℕ} {r h top : ℕ} (hq : Quints n A r)
    (hU : ∀ x, x ∈ Icc 1 (n / 2) \ S0 ↔ x ∈ A ∨ (x = top ∨ top + 2 ≤ x ∧ x ≤ n / 2))
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ top + 1 ∧ x ≠ top) (hh : 2 ≤ h) (htop : top + h = (n - 1) / 2)
    (htop1 : 1 ≤ top) : Mixed5 n (Icc 1 (n / 2) \ S0) r h := by
  have hH := H4.hamPM_gap (n := n) (h := h) (by omega) (by omega) (fun h1 => by omega)
  rw [show (n - 1) / 2 - h = top by omega] at hH
  refine mixed5_union' hq hH (fun x => by rw [hU, mem_insert, mem_Icc]) (fun x hx hx' => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_insert, mem_Icc] at hx'; have := hA x hx; omega
  · have := hA x hx; omega
  · rw [mem_insert, mem_Icc] at hx; omega

/-- Finish for the special cases: `k` Hamilton cycles on `⟨B⟩_n`, then V Lemma 10 on
`{top+1, ..., ⌊n/2⌋}`. -/
theorem finish_special {S0 A B : Finset ℕ} {r h k top : ℕ} (hq : Quints n A r)
    (hb : ∃ cs : List (List (ZMod n)), IsDecomp (circulant n B) cs ∧
      cs.map List.length = List.replicate k n)
    (hU : ∀ x, x ∈ Icc 1 (n / 2) \ S0 ↔ x ∈ A ∨ x ∈ B ∨ (top + 1 ≤ x ∧ x ≤ n / 2))
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ top) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ top) (hAB : ∀ x ∈ A, x ∉ B)
    (hk : k ≤ h) (htop : top + (h - k) = (n - 1) / 2) :
    Mixed5 n (Icc 1 (n / 2) \ S0) r h := by
  have hT := hamPM_tail (n := n) (k := h - k) (by omega)
  rw [show (n - 1) / 2 + 1 - (h - k) = top + 1 by omega] at hT
  have hH := hamPM_union (U := B ∪ Icc (top + 1) (n / 2)) hb hT (fun x => mem_union)
    (fun x hx hx' => by rw [mem_Icc] at hx'; have := hB x hx; omega)
    (fun x hx => by have := hB x hx; omega) (fun x hx => by rw [mem_Icc] at hx; omega)
  rw [show k + (h - k) = h by omega] at hH
  refine mixed5_union' hq hH (fun x => by rw [hU, mem_union, mem_Icc]) (fun x hx hx' => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_union, mem_Icc] at hx'
    have := hA x hx
    rcases hx' with h' | h'
    · exact hAB x hx h'
    · omega
  · have := hA x hx; omega
  · rw [mem_union, mem_Icc] at hx
    rcases hx with h' | h'
    · have := hB x h'; omega
    · omega

/-- Hamilton cycles on two disjoint sets of differences. -/
theorem hams_union {B C : Finset ℕ} {k l : ℕ}
    (hb : ∃ cs : List (List (ZMod n)), IsDecomp (circulant n B) cs ∧
      cs.map List.length = List.replicate k n)
    (hc : ∃ cs : List (List (ZMod n)), IsDecomp (circulant n C) cs ∧
      cs.map List.length = List.replicate l n) (hBC : Disjoint B C)
    (hB : ∀ s ∈ B, 1 ≤ s ∧ 2 * s ≤ n) (hC : ∀ s ∈ C, 1 ≤ s ∧ 2 * s ≤ n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n (B ∪ C)) cs ∧
      cs.map List.length = List.replicate (k + l) n := by
  obtain ⟨cs, h1, l1⟩ := hb
  obtain ⟨ds, h2, l2⟩ := hc
  exact ⟨cs ++ ds, Gap.glue h1 h2 hBC hB hC, by rw [List.map_append, l1, l2, List.replicate_add]⟩

theorem gcd_eq_one_of {a b : ℕ} (h : Nat.gcd a b = 1) (N : ℕ) : Nat.gcd (Nat.gcd a b) N = 1 := by
  rw [h, Nat.gcd_one_left]

/-! ## V Lemma 12, case by case -/

/-- **V Lemma 12, Case A** (`S = {1,2,3,4}`). -/
theorem lemma12_A {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - 4) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4}) r h := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine finish_perf (top := 4) quints_empty (fun x => ?_) (fun x hx => by simp at hx) (by omega)
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, notMem_empty, false_or]
    constructor <;> intro h <;> omega
  have hq := quintsA (n := n) hr (by omega)
  by_cases hp : r % 4 = 1 ∨ r % 4 = 2
  · refine finish_hook (top := 5 * r + 4) hq (fun x => ?_) (fun x hx => ?_) hh (by omega)
      (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SA]
      constructor <;> intro h <;> omega
    · rw [mem_SA] at hx; omega
  · refine finish_perf (top := 5 * r + 4) hq (fun x => ?_) (fun x hx => ?_) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SA]
      constructor <;> intro h <;> omega
    · rw [mem_SA] at hx; omega

/-- **V Lemma 12, Case B** (`S = {1,2,3,4,6}`). -/
theorem lemma12_B {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - 5) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4, 6}) r h := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine finish_hook (top := 5) quints_empty (fun x => ?_) (fun x hx => by simp at hx) hh
      (by omega) (by omega)
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, notMem_empty, false_or]
    constructor <;> intro h <;> omega
  have hq := quintsB (n := n) hr (by omega)
  by_cases hp : r % 4 = 0 ∨ r % 4 = 1
  · refine finish_hook (top := 5 * r + 5) hq (fun x => ?_) (fun x hx => ?_) hh (by omega)
      (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SB]
      constructor <;> intro h <;> omega
    · rw [mem_SB] at hx; omega
  · refine finish_perf (top := 5 * r + 5) hq (fun x => ?_) (fun x hx => ?_) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SB]
      constructor <;> intro h <;> omega
    · rw [mem_SB] at hx; omega

/-- The base cycle `(0, 6, 14, 23, 13)` of the difference quintuple `{6, 8, 9, 10, 13}`. -/
def qC1 : List Q5 := [(6, 14, 23, 13)]

/-- **V Lemma 12, Case C** (`S = {1,2,3,4,5,7}`). -/
theorem lemma12_C {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - 6) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4, 5, 7}) r h := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · refine finish_hook (top := 6) quints_empty (fun x => ?_) (fun x hx => by simp at hx) hh
        (by omega) (by omega)
      simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, notMem_empty, false_or]
      constructor <;> intro h <;> omega
    · -- `{6, 8, 9, 10, 13}`, `⟨{11, 12}⟩_n` by Theorem 87, then `{14, ..., ⌊n/2⌋}`
      have hq : Quints n {6, 8, 9, 10, 13} 1 :=
        quints_row (M := 13) (L := qC1) (by omega) (by decide +kernel) (by decide +kernel)
      refine finish_special (top := 13) (k := 2) hq
        (ham2 (a := 11) (b := 12) (by omega) (by omega) (by omega) (Gap.gcd_succ 11 n))
        (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) hh (by omega)
      · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
        constructor <;> intro h <;> omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx hx'; omega
  have hq := quintsC (n := n) hr (by omega)
  by_cases hp : r % 4 = 0 ∨ r % 4 = 3
  · refine finish_hook (top := 5 * r + 6) hq (fun x => ?_) (fun x hx => ?_) hh (by omega)
      (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SC]
      constructor <;> intro h <;> omega
    · rw [mem_SC] at hx; omega
  · refine finish_perf (top := 5 * r + 6) hq (fun x => ?_) (fun x hx => ?_) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SC]
      constructor <;> intro h <;> omega
    · rw [mem_SC] at hx; omega

/-- The base cycle `(0, 8, 17, 27, 14)` of the difference quintuple `{8, 9, 10, 13, 14}`. -/
def qD1 : List Q5 := [(8, 17, 27, 14)]

/-- **V Lemma 12, Case D** (`S = {1,...,7}`). -/
theorem lemma12_D {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - 7) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4, 5, 6, 7}) r h := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · refine finish_perf (top := 7) quints_empty (fun x => ?_) (fun x hx => by simp at hx)
        (by omega)
      simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, notMem_empty, false_or]
      constructor <;> intro h <;> omega
    · -- `{8, 9, 10, 13, 14}`, `⟨{11, 12}⟩_n` by Theorem 87, then `{15, ..., ⌊n/2⌋}`
      have hq : Quints n {8, 9, 10, 13, 14} 1 :=
        quints_row (M := 14) (L := qD1) (by omega) (by decide +kernel) (by decide +kernel)
      refine finish_special (top := 14) (k := 2) hq
        (ham2 (a := 11) (b := 12) (by omega) (by omega) (by omega) (Gap.gcd_succ 11 n))
        (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) hh (by omega)
      · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
        constructor <;> intro h <;> omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx hx'; omega
  have hq := quintsD (n := n) hr (by omega)
  by_cases hp : r % 4 = 2 ∨ r % 4 = 3
  · refine finish_hook (top := 5 * r + 7) hq (fun x => ?_) (fun x hx => ?_) hh (by omega)
      (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SD]
      constructor <;> intro h <;> omega
    · rw [mem_SD] at hx; omega
  · refine finish_perf (top := 5 * r + 7) hq (fun x => ?_) (fun x hx => ?_) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SD]
      constructor <;> intro h <;> omega
    · rw [mem_SD] at hx; omega

/-- `{9, 10, 11, 14, 16}`: base cycle `(0, 9, 19, 30, 16)`. -/
def qE1 : List Q5 := [(9, 19, 30, 16)]
/-- `{9, 11, 14, 16, 18}` and `{10, 12, 13, 15, 20}`. -/
def qE2 : List Q5 := [(9, 20, 34, 18), (10, 22, 35, 20)]
/-- `{9, 10, 12, 15, 16}`: base cycle `(0, 9, 19, 31, 16)`. -/
def qE33 : List Q5 := [(9, 19, 31, 16)]

/-- Case E, `r = 1`, `n ∈ {31, 32, 33, 34}`: V's four small decompositions. -/
theorem lemma12_E_small {h : ℕ} (hn : 31 ≤ n) (hn' : n ≤ 34) (hsum : 5 + h = (n - 1) / 2 - 8) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4, 5, 6, 7, 8}) 1 h := by
  rcases (show n = 31 ∨ n = 32 ∨ 33 ≤ n by omega) with rfl | rfl | h33
  · -- `{9, 11, 13, 14, 15}` modulo 31: base cycle `(0, 9, 20, 2, 16)`; `⟨{10, 12}⟩_31`
    have hq : Quints 31 [9, 11, 13, 14, 15].toFinset 1 :=
      quint_nat (v0 := 0) (v1 := 9) (v2 := 20) (v3 := 2) (v4 := 16) (by decide) (by decide)
        (by decide) (by decide) (by unfold Adj; omega) (by unfold Adj; omega)
        (by unfold Adj; omega) (by unfold Adj; omega) (by unfold Adj; omega)
    refine finish_special (top := 15) (k := 2) hq
      (ham2 (a := 10) (b := 12) (by omega) (by omega) (by omega) (by decide))
      (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) (by omega) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor <;> intro h <;> omega
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [mem_insert, mem_singleton] at hx; omega
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [mem_insert, mem_singleton] at hx'; omega
  · -- `{10, 12, 13, 14, 15}` modulo 32: base cycle `(0, 10, 22, 3, 17)`; `⟨{9, 11}⟩_32`; `{16}`
    have hq : Quints 32 [10, 12, 13, 14, 15].toFinset 1 :=
      quint_nat (v0 := 0) (v1 := 10) (v2 := 22) (v3 := 3) (v4 := 17) (by decide) (by decide)
        (by decide) (by decide) (by unfold Adj; omega) (by unfold Adj; omega)
        (by unfold Adj; omega) (by unfold Adj; omega) (by unfold Adj; omega)
    refine finish_special (top := 15) (k := 2) hq
      (ham2 (a := 9) (b := 11) (by omega) (by omega) (by omega) (by decide))
      (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) (by omega) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor <;> intro h <;> omega
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [mem_insert, mem_singleton] at hx; omega
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [mem_insert, mem_singleton] at hx'; omega
  · -- `n ∈ {33, 34}`: `{9, 10, 12, 15, 16}`, `⟨{11, 14}⟩_n` (Theorem 87), `⟨{13}⟩_n` a Hamilton cycle
    have hq : Quints n {9, 10, 12, 15, 16} 1 :=
      quints_row (M := 16) (L := qE33) (by omega) (by decide +kernel) (by decide +kernel)
    obtain ⟨l, hl, hll⟩ := DeanV.ham_unit (n := n) (a := 13) (by omega) (by omega)
      (by rcases (show n = 33 ∨ n = 34 by omega) with rfl | rfl <;> decide)
    have hb := hams_union (B := {11, 14}) (C := {13}) (k := 2) (l := 1)
      (ham2 (a := 11) (b := 14) (by omega) (by omega) (by omega) (gcd_eq_one_of (by norm_num) n))
      ⟨[l], hl, by simp [hll]⟩ (by decide)
      (fun s hs => by simp only [mem_insert, mem_singleton] at hs; omega)
      (fun s hs => by simp only [mem_singleton] at hs; omega)
    refine finish_special (top := 16) (k := 3) hq hb
      (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) (by omega) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_union]
      constructor <;> intro h <;> omega
    · simp only [mem_insert, mem_singleton] at hx; omega
    · simp only [mem_union, mem_insert, mem_singleton] at hx; omega
    · simp only [mem_insert, mem_singleton] at hx
      simp only [mem_union, mem_insert, mem_singleton] at hx'; omega

/-- **V Lemma 12, Case E** (`S = {1,...,8}`). -/
theorem lemma12_E {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - 8) :
    Mixed5 n (Icc 1 (n / 2) \ {1, 2, 3, 4, 5, 6, 7, 8}) r h := by
  rcases Nat.lt_or_ge r 3 with hr | hr
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · refine finish_perf (top := 8) quints_empty (fun x => ?_) (fun x hx => by simp at hx)
        (by omega)
      simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, notMem_empty, false_or]
      constructor <;> intro h <;> omega
    · by_cases hsm : n ≤ 34
      · exact lemma12_E_small (by omega) hsm hsum
      -- `n ≥ 35`: `{9, 10, 11, 14, 16}`, `⟨{12, 13}⟩_n`, `⟨{15, 17}⟩_n`, then `{18, ..., ⌊n/2⌋}`
      have hq : Quints n {9, 10, 11, 14, 16} 1 :=
        quints_row (M := 16) (L := qE1) (by omega) (by decide +kernel) (by decide +kernel)
      have hb := hams_union
        (ham2 (a := 12) (b := 13) (by omega) (by omega) (by omega) (Gap.gcd_succ 12 n))
        (ham2 (a := 15) (b := 17) (by omega) (by omega) (by omega) (gcd_eq_one_of (by norm_num) n))
        (by decide)
        (fun s hs => by simp only [mem_insert, mem_singleton] at hs; omega)
        (fun s hs => by simp only [mem_insert, mem_singleton] at hs; omega)
      refine finish_special (top := 17) (k := 4) hq hb
        (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) (by omega) (by omega)
      · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_union]
        constructor <;> intro h <;> omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_union, mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx
        simp only [mem_union, mem_insert, mem_singleton] at hx'; omega
    · -- `{9, 11, 14, 16, 18}`, `{10, 12, 13, 15, 20}`, `⟨{17, 19}⟩_n`, then `{21, ..., ⌊n/2⌋}`
      have hq : Quints n {9, 10, 11, 12, 13, 14, 15, 16, 18, 20} 2 :=
        quints_row (M := 20) (L := qE2) (by omega) (by decide +kernel) (by decide +kernel)
      refine finish_special (top := 20) (k := 2) hq
        (ham2 (a := 17) (b := 19) (by omega) (by omega) (by omega) (gcd_eq_one_of (by norm_num) n))
        (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hx' => ?_) hh (by omega)
      · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
        constructor <;> intro h <;> omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx; omega
      · simp only [mem_insert, mem_singleton] at hx hx'; omega
  have hq := quintsE (n := n) hr (by omega)
  by_cases hp : r % 4 = 1 ∨ r % 4 = 2
  · refine finish_hook (top := 5 * r + 8) hq (fun x => ?_) (fun x hx => ?_) hh (by omega)
      (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SE]
      constructor <;> intro h <;> omega
    · rw [mem_SE] at hx; omega
  · refine finish_perf (top := 5 * r + 8) hq (fun x => ?_) (fun x hx => ?_) (by omega)
    · simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_SE]
      constructor <;> intro h <;> omega
    · rw [mem_SE] at hx; omega

/-- **V Lemma 12** (`5sandHamsKn-S`). For `S` one of V's five sets, `h ≥ 2` and
`5r + h = ⌊(n-1)/2⌋ - |S|`, `K_n - ⟨S⟩_n = ⟨{1, ..., ⌊n/2⌋} \ S⟩_n` has a
`(5^{rn}, n^h)`-decomposition (with a perfect matching removed when `n` is even). -/
theorem lemma12 {S : Finset ℕ}
    (hS : S = {1, 2, 3, 4} ∨ S = {1, 2, 3, 4, 6} ∨ S = {1, 2, 3, 4, 5, 7} ∨
      S = {1, 2, 3, 4, 5, 6, 7} ∨ S = {1, 2, 3, 4, 5, 6, 7, 8})
    {r h : ℕ} (hh : 2 ≤ h) (hsum : 5 * r + h = (n - 1) / 2 - S.card) :
    Mixed5 n (Icc 1 (n / 2) \ S) r h := by
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · have hc : ({1, 2, 3, 4} : Finset ℕ).card = 4 := by decide
    exact lemma12_A hh (by omega)
  · have hc : ({1, 2, 3, 4, 6} : Finset ℕ).card = 5 := by decide
    exact lemma12_B hh (by omega)
  · have hc : ({1, 2, 3, 4, 5, 7} : Finset ℕ).card = 6 := by decide
    exact lemma12_C hh (by omega)
  · have hc : ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ).card = 7 := by decide
    exact lemma12_D hh (by omega)
  · have hc : ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ).card = 8 := by decide
    exact lemma12_E hh (by omega)

end KS5
end Alspach
