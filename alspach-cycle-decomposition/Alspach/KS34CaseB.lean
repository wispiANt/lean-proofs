module

public import Alspach.KS34CaseBPi
public import Alspach.KS34CaseBT25
public import Alspach.KS34RowsB

@[expose] public section

/-!
# KS34: V Lemma 11, Case B (`S = {1, 2, 3, 4, 6}`, arXiv:1204.3709 §7.2)

`caseB`: for `n ≥ 13`, `h ≥ 2` and `3t + 4q + h = ⌊(n-1)/2⌋ - 5`, `K_n - ⟨{1,2,3,4,6}⟩_n`
(`comp n {1,2,3,4,6}`) has a `(3^{tn}, 4^{qn}, n^h)`-decomposition (even `n`: after removing a
perfect matching). Case B has no exceptions. `caseB_L11` is the same in the hypothesis form of
`Lemma11` (for KS34Main's dispatch on `S ∈ sets11`).

* `t = 0`: `case0_B`.
* B1 (`1 ≤ t ≤ 6`): base rows `n ≤ 6t + 18` and `(38,3) (39,3) (40,3) (44,4) (45,4)`, plus the
  mod-`n` instances `(37,3)`, `(43,4)`: `rowsB_dec`; otherwise `π_t` (`KS34CaseBPi`) with
  `Q` a quadruple (`q ≥ 1`) or four Hamilton cycles (`q = 0`), tail H4 Lemma 93 / 94.
* B2 (`7 ≤ t ≤ 10`): `t` triples + coprime pair `R`, tail Lemma 93.
* B3 (`t ≥ 11`): Table 25 (`t ≤ 52`, `KS34CaseBT25`) or extended Langford (`t ≥ 53`, `lang_B3`),
  tail Lemma 93 (`t ≡ 1, 2 (mod 4)`) or Lemma 94 (`t ≡ 0, 3`).
-/

namespace Alspach
namespace KS34

/-- Case B3, `t ≥ 11`. -/
theorem B3f {n t q h : ℕ} [NeZero n] (ht : 11 ≤ t) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5) : Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  have hn : 2 * (3 * t + 6) < n := by omega
  have P : PB3 n t := if h52 : t ≤ 52 then tab25 ht h52 hn else lang_B3 (by omega) hn
  rcases (show t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 0 ∨ t % 4 = 3 by omega) with hr | hr | hr | hr
  · exact glue1 (M := 3 * t + 5) (q2 := q) (h2 := h) (by omega) (by omega) (P.1 (Or.inl hr))
      (by omega) rfl (by omega) (by omega)
  · exact glue1 (M := 3 * t + 5) (q2 := q) (h2 := h) (by omega) (by omega) (P.1 (Or.inr hr))
      (by omega) rfl (by omega) (by omega)
  · exact glue2 (M := 3 * t + 4) (q2 := q) (h2 := h) (by omega) (by omega) (P.2 (Or.inl hr))
      (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) rfl (by omega) (by omega)
  · exact glue2 (M := 3 * t + 4) (q2 := q) (h2 := h) (by omega) (by omega) (P.2 (Or.inr hr))
      (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) rfl (by omega) (by omega)

/-- **V Lemma 11, Case B** (`S = {1, 2, 3, 4, 6}`): every `(n, t, q, h)` with `n ≥ 13`, `h ≥ 2`,
`3t + 4q + h = ⌊(n-1)/2⌋ - 5`. -/
theorem caseB {n : ℕ} [NeZero n] {t q h : ℕ} (hn : 13 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5) : Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  rcases Nat.lt_or_ge t 11 with ht | ht
  · interval_cases t
    · exact case0_B hn h2 (by omega)
    · -- B1, t = 1: base rows n ≤ 24
      by_cases hb : n ≤ 24
      · have hl : 21 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f1 (M := 12) (by norm_num) (by norm_num) piB1_1q piB1_1h (by omega) h2 hs
    · -- B1, t = 2: base rows n ≤ 30
      by_cases hb : n ≤ 30
      · have hl : 27 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f1 (M := 15) (by norm_num) (by norm_num) piB1_2q piB1_2h (by omega) h2 hs
    · -- B1, t = 3: base rows n ≤ 40
      by_cases hb : n ≤ 40
      · have hl : 33 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f2 (M := 17) (by norm_num) (by norm_num) piB1_3q piB1_3h (by omega) h2 hs
          (fun _ => by omega)
    · -- B1, t = 4: base rows n ≤ 45
      by_cases hb : n ≤ 45
      · have hl : 39 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f2 (M := 20) (by norm_num) (by norm_num) piB1_4q piB1_4h (by omega) h2 hs
          (fun _ => by omega)
    · -- B1, t = 5: base rows n ≤ 48
      by_cases hb : n ≤ 48
      · have hl : 45 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f1 (M := 24) (by norm_num) (by norm_num) piB1_5q piB1_5h (by omega) h2 hs
    · -- B1, t = 6: base rows n ≤ 54
      by_cases hb : n ≤ 54
      · have hl : 51 ≤ n := by omega
        obtain rfl : q = 0 := by omega
        interval_cases n <;> exact rowsB_dec (by simp [rowsB] <;> omega)
      · exact B1f1 (M := 27) (by norm_num) (by norm_num) piB1_6q piB1_6h (by omega) h2 hs
    · exact B2f (M := 28) (by norm_num) (by norm_num) trB2_7 h2 hs
    · exact B2f (M := 31) (by norm_num) (by norm_num) trB2_8 h2 hs
    · exact B2f (M := 34) (by norm_num) (by norm_num) trB2_9 h2 hs
    · exact B2f (M := 37) (by norm_num) (by norm_num) trB2_10 h2 hs
  · exact B3f ht h2 hs

/-- `caseB` in the hypothesis form of `Lemma11` (`S = {1, 2, 3, 4, 6}`). -/
theorem caseB_L11 (n : ℕ) [NeZero n] (t q h : ℕ)
    (hS : ∀ s ∈ ({1, 2, 3, 4, 6} : Finset ℕ), 2 * s + 1 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - ({1, 2, 3, 4, 6} : Finset ℕ).card) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  have h6 := hS 6 (by simp)
  have hc : ({1, 2, 3, 4, 6} : Finset ℕ).card = 5 := by decide
  rw [hc] at hs
  exact caseB (by omega) h2 hs

end KS34
end Alspach
