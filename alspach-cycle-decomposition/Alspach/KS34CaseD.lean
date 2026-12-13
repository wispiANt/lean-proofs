module

public import Alspach.KS34CaseDPi
public import Alspach.KS34CaseDCover

@[expose] public section

/-! # KS34: V §7.2 Case D (`S = {1, …, 7}`) of Lemma 11

`caseD`: for `S = {1, …, 7}`, every `(n, t, q, h)` allowed by `Lemma11` (`2s + 1 ≤ n` on `S`, `h ≥ 2`,
`3t + 4q + h = ⌊(n-1)/2⌋ - |S|`, not one of V's three exceptions) has
`Dec n (comp n {1, …, 7}) (shape n t q h)`. Hypotheses are exactly those of `Lemma11` at this `S`.

* `t = 0`: `case0_D`.
* Base and mod-`n` instances: `rowsD1_dec` in `KS34RowsD1` (`t ≤ 2`) and `rowsD2_dec` in `KS34RowsD2`
  (`t ≥ 3`). The latter includes the computer-found D3 replacement row at `n = 81`, `t = 10`.
* General branch: `S_t ∪ tail`, `S_t` by `π_t` (`KS34CaseDPi`: D1 with `Q, Q'` read as two quads,
  quad + 4 Hamilton cycles or 8 Hamilton cycles; D2 `Q` and `R`; D3 `Q`; D4 one coprime pair `R`,
  a misprint in V corrected) or by Langford (D5, `Langford.V_KS34_D5_a/b`); tail `{K+1, …, ⌊n/2⌋}` by `H4.lemma93`
  (or empty / `{n/2}` when the tail has no cycles) or `{K} ∪ {K+2, …, ⌊n/2⌋}` by `H4.lemma94`.
* Which instances are rows for `n < 96`: `cover_small` (`KS34CaseDCover`).
-/

namespace Alspach
namespace KS34

open Finset

variable {n : ℕ} [NeZero n]

theorem comp7 (hn : 15 ≤ n) : comp n {1, 2, 3, 4, 5, 6, 7} = Icc 8 (n / 2) := by
  ext x
  simp only [comp, mem_sdiff, mem_Icc, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

/-! ## Tails -/

/-- No cycles left: the tail is empty (`n` odd) or `{n/2}` (`n` even, the matching). -/
theorem tail0D : Dec n (Icc ((n - 1) / 2 + 1) (n / 2)) (shape n 0 0 0) := by
  rw [shape_ham, List.replicate_zero]
  by_cases ho : n % 2 = 1
  · refine (Dec.of_plain_odd ho plain_empty).congr ?_
    ext x
    simp only [mem_Icc, Finset.notMem_empty, false_iff]
    omega
  · refine (dec_half (n := n) (by omega)).congr ?_
    have e : (n - 1) / 2 + 1 = n / 2 := by have := NeZero.ne n; omega
    rw [e, Finset.Icc_self]

theorem tail93D {q h : ℕ} (h1 : 1 ≤ 4 * q + h) (hle : 4 * q + h ≤ (n - 1) / 2) :
    Dec n (Icc ((n - 1) / 2 - h - 4 * q + 1) (n / 2)) (shape n 0 q h) :=
  (Dec.of_mixed (H4.lemma93 (n := n) (h := h) (q := q) h1 hle)).perm
    (perm_of_eq (shape_zero n q h).symm)

theorem tail94D {q h : ℕ} (h1 : 1 ≤ 4 * q + h) (hle : 4 * q + h ≤ (n - 3) / 2)
    (h0 : h = 0 → n % 2 = 1) (hone : h = 1 → L12 n) :
    Dec n (insert ((n - 1) / 2 - h - 4 * q) (Icc ((n - 1) / 2 - h - 4 * q + 2) (n / 2)))
      (shape n 0 q h) :=
  (Dec.of_mixed (H4.lemma94 (n := n) (h := h) (q := q) h1 hle h0 hone)).perm
    (perm_of_eq (shape_zero n q h).symm)

/-! ## `S_t ∪ tail = {8, …, ⌊n/2⌋}` -/

/-- `S_t = {8, …, K}`, tail `{K+1, …, ⌊n/2⌋}` (Lemma 93, or no cycles). -/
theorem finishA {t a b q' h' q h K : ℕ} (hn : 15 ≤ n) (hP : Plain n (setA K) (shape n t a b))
    (hK8 : 7 ≤ K) (hK2 : 2 * K < n) (hK : K + 4 * q' + h' = (n - 1) / 2) (hq : a + q' = q)
    (hh : b + h' = h) : Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  have hT : Dec n (Icc (K + 1) (n / 2)) (shape n 0 q' h') := by
    rcases Nat.eq_zero_or_pos (4 * q' + h') with h0 | h0
    · obtain ⟨rfl, rfl⟩ : q' = 0 ∧ h' = 0 := ⟨by omega, by omega⟩
      have e : K = (n - 1) / 2 := by omega
      rw [e]
      exact tail0D
    · have := tail93D (n := n) (q := q') (h := h') h0 (by omega)
      rwa [show (n - 1) / 2 - h' - 4 * q' + 1 = K + 1 by omega] at this
  have hu := Dec.union_plain hP hT
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [setA, mem_Icc] at hx hx'
      omega)
    (fun s hs => by simp only [setA, mem_Icc] at hs; omega)
    (fun s hs => by simp only [mem_Icc] at hs; omega)
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq ?_))
  · rw [comp7 hn]
    ext x
    simp only [setA, mem_union, mem_Icc]
    constructor <;> intro hx <;> omega
  · rw [Nat.add_zero, hq, hh]

/-- `S_t = {8, …, K+1} \ {K}`, tail `{K} ∪ {K+2, …, ⌊n/2⌋}` (Lemma 94). -/
theorem finishB {t a b q' h' q h K : ℕ} (hn : 15 ≤ n) (hP : Plain n (setB K) (shape n t a b))
    (hK8 : 8 ≤ K) (hK2 : 2 * (K + 1) < n) (hK : K + 4 * q' + h' = (n - 1) / 2)
    (h1 : 1 ≤ 4 * q' + h') (h0 : h' = 0 → n % 2 = 1) (hone : h' = 1 → L12 n) (hq : a + q' = q)
    (hh : b + h' = h) : Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  have hT : Dec n (insert K (Icc (K + 2) (n / 2))) (shape n 0 q' h') := by
    have := tail94D (n := n) (q := q') (h := h') h1 (by omega) h0 hone
    rwa [show (n - 1) / 2 - h' - 4 * q' = K by omega] at this
  have hu := Dec.union_plain hP hT
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [setB, mem_erase, mem_Icc, mem_insert] at hx hx'
      omega)
    (fun s hs => by simp only [setB, mem_erase, mem_Icc] at hs; omega)
    (fun s hs => by simp only [mem_insert, mem_Icc] at hs; omega)
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq ?_))
  · rw [comp7 hn]
    ext x
    simp only [setB, mem_union, mem_erase, mem_insert, mem_Icc, ne_eq]
    constructor <;> intro hx <;> omega
  · rw [Nat.add_zero, hq, hh]

/-! ## The general branch of each sub-case -/

/-- D1 (`t ∈ {1, 2}`): `S_t = setB (3t+15)`; `Q, Q'` as two quads (`q ≥ 2`), quad + 4 Hamilton
cycles (`q = 1`) or 8 Hamilton cycles (`q = 0`). -/
theorem useD1 {t q h K : ℕ} (hn : 15 ≤ n) (hK : K = 3 * t + 15) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (hg1 : 2 * (3 * t + 16) < n)
    (hg2 : 1 < q ∨ (n ≠ 6 * t + 33 ∧ n ≠ 6 * t + 34) ∨ L12 n)
    (P20 : Plain n (setB K) (shape n t 2 0)) (P14 : Plain n (setB K) (shape n t 1 4))
    (P08 : Plain n (setB K) (shape n t 0 8)) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact finishB (q' := 0) (h' := h - 8) hn P08 (by omega) (by omega) (by omega) (by omega)
        (fun e => absurd e (by omega)) (fun e => by rcases hg2 with g | g | g <;> first | exact g | (exfalso; omega)) (by omega) (by omega)
    · exact finishB (q' := 0) (h' := h - 4) hn P14 (by omega) (by omega) (by omega) (by omega)
        (fun e => absurd e (by omega)) (fun e => by rcases hg2 with g | g | g <;> first | exact g | (exfalso; omega)) (by omega) (by omega)
  · exact finishB (q' := q - 2) (h' := h) hn P20 (by omega) (by omega) (by omega) (by omega)
      (fun e => absurd e (by omega)) (fun e => absurd e (by omega)) (by omega) (by omega)

/-- D2 (`3 ≤ t ≤ 6`): `S_t = setA (3t+13)`; `Q` as a quad (`q ≥ 1`) or 4 Hamilton cycles, `R` two. -/
theorem useD2 {t q h K : ℕ} (hn : 15 ≤ n) (hK : K = 3 * t + 13) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (hg : 2 * (3 * t + 13) < n)
    (P12 : Plain n (setA K) (shape n t 1 2)) (P06 : Plain n (setA K) (shape n t 0 6)) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact finishA (q' := 0) (h' := h - 6) hn P06 (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact finishA (q' := q - 1) (h' := h - 2) hn P12 (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-- D3 (`t ∈ {7, 8}`): `S_t = setA (3t+11)`; `Q` as a quad (`q ≥ 1`) or 4 Hamilton cycles. -/
theorem useD3A {t q h K : ℕ} (hn : 15 ≤ n) (hK : K = 3 * t + 11) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (hg : 2 * (3 * t + 11) < n)
    (P10 : Plain n (setA K) (shape n t 1 0)) (P04 : Plain n (setA K) (shape n t 0 4)) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact finishA (q' := 0) (h' := h - 4) hn P04 (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact finishA (q' := q - 1) (h' := h) hn P10 (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-- D3 (`t ∈ {9, 10}`): `S_t = setB (3t+11)`; `Q` as a quad (`q ≥ 1`) or 4 Hamilton cycles. -/
theorem useD3B {t q h K : ℕ} (hn : 15 ≤ n) (hK : K = 3 * t + 11) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (hg1 : 2 * (3 * t + 12) < n)
    (hg2 : 0 < q ∨ (n ≠ 6 * t + 25 ∧ n ≠ 6 * t + 26) ∨ L12 n)
    (P10 : Plain n (setB K) (shape n t 1 0)) (P04 : Plain n (setB K) (shape n t 0 4)) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact finishB (q' := 0) (h' := h - 4) hn P04 (by omega) (by omega) (by omega) (by omega)
      (fun e => absurd e (by omega)) (fun e => by rcases hg2 with g | g | g <;> first | exact g | (exfalso; omega)) (by omega) (by omega)
  · exact finishB (q' := q - 1) (h' := h) hn P10 (by omega) (by omega) (by omega) (by omega)
      (fun e => absurd e (by omega)) (fun e => absurd e (by omega)) (by omega) (by omega)

/-- D4 (`11 ≤ t ≤ 14`): `S_t = setA (3t+9)`, `t` triples and one coprime pair `R`. -/
theorem useD4 {t q h K : ℕ} (hn : 15 ≤ n) (hK : K = 3 * t + 9) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (P02 : Plain n (setA K) (shape n t 0 2)) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) :=
  finishA (q' := q) (h' := h - 2) hn P02 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- D5 (`t ≥ 15`): Langford (`V_KS34_D5_a/b`), tail by Lemma 93 or 94. -/
theorem useD5 {t q h : ℕ} (hn : 15 ≤ n) (ht : 15 ≤ t) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  have e3 : List.replicate (t * n) 3 = shape n t 0 0 := by simp [shape]
  rcases (by omega : (t % 4 = 0 ∨ t % 4 = 3) ∨ (t % 4 = 1 ∨ t % 4 = 2)) with hr | hr
  · have hT := Langford.V_KS34_D5_a t ht hr
    have hP : Plain n (setA (3 * t + 7)) (shape n t 0 0) :=
      (plain_of_triples hT (by norm_num)
        (fun s hs' => by simp only [mem_Icc] at hs'; omega)).perm (perm_of_eq e3)
    exact finishA (q' := q) (h' := h) hn hP (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hT := Langford.V_KS34_D5_b t ht hr
    have hP : Plain n (setB (3 * t + 7)) (shape n t 0 0) :=
      ((plain_of_triples hT (by norm_num)
        (fun s hs' => by simp only [mem_erase, mem_Icc] at hs'; omega)).perm (perm_of_eq e3)).congr
        (by ext x; simp only [setB, mem_erase, mem_Icc])
    exact finishB (q' := q) (h' := h) hn hP (by omega) (by omega) (by omega) (by omega)
      (fun e => absurd e (by omega)) (fun e => absurd e (by omega)) (by omega) (by omega)

/-! ## Case D of Lemma 11 -/

/-- **V §7.2 Case D of Lemma 11** (`S = {1, …, 7}`), with the hypotheses of `Lemma11` at this `S`:
`KS34Main` calls it as `caseD n t q h hS h2 hs hx` after `S = {1, …, 7}`. -/
theorem caseD (n : ℕ) [NeZero n] (t q h : ℕ)
    (hS : ∀ s ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), 2 * s + 1 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ).card)
    (hx : ¬ Exception11 {1, 2, 3, 4, 5, 6, 7} n t h) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  have hn : 15 ≤ n := by have := hS 7 (by simp); omega
  have hc : ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ).card = 7 := by decide
  rw [hc] at hs
  have hx' : ¬ excD n t h := fun ⟨a, b⟩ => hx ⟨a, rfl, b⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact case0_D hn h2 (by omega)
  rcases Nat.lt_or_ge t 11 with ht | ht
  · by_cases r1 : (n, t, q, h) ∈ rowsD1
    · exact rowsD1_dec r1
    by_cases r2 : (n, t, q, h) ∈ rowsD2
    · exact rowsD2_dec r2
    have hg : genOK n t q := by
      rcases Nat.lt_or_ge n 96 with hn96 | hn96
      · rcases cover_small hn96 hn ht1 (by omega) h2 hs hx' with g | g | g
        · exact g
        · exact absurd g r1
        · exact absurd g r2
      · refine ⟨?_, by omega, by omega, ?_⟩
        · rcases Nat.lt_or_ge 2 t with h | h
          · exact Or.inl h
          · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · rcases Nat.lt_or_ge t 9 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
    obtain ⟨g1, g2, g3, g4⟩ := hg
    interval_cases t
    · obtain ⟨ga, gb⟩ := g1.resolve_left (by norm_num)
      exact useD1 hn (by norm_num) h2 hs ga gb (piD_1_20 (by omega)) (piD_1_14 (by omega))
        (piD_1_08 (by omega))
    · obtain ⟨ga, gb⟩ := g1.resolve_left (by norm_num)
      exact useD1 hn (by norm_num) h2 hs ga gb (piD_2_20 (by omega)) (piD_2_14 (by omega))
        (piD_2_08 (by omega))
    · have g := (g2.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD2 hn (by norm_num) h2 hs g (piD_3_12 (by omega)) (piD_3_06 (by omega))
    · have g := (g2.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD2 hn (by norm_num) h2 hs g (piD_4_12 (by omega)) (piD_4_06 (by omega))
    · have g := (g2.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD2 hn (by norm_num) h2 hs g (piD_5_12 (by omega)) (piD_5_06 (by omega))
    · have g := (g2.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD2 hn (by norm_num) h2 hs g (piD_6_12 (by omega)) (piD_6_06 (by omega))
    · have g := (g3.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD3A hn (by norm_num) h2 hs g (piD_7_10 (by omega)) (piD_7_04 (by omega))
    · have g := (g3.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD3A hn (by norm_num) h2 hs g (piD_8_10 (by omega)) (piD_8_04 (by omega))
    · obtain ⟨ga, gb⟩ := (g4.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD3B hn (by norm_num) h2 hs ga gb (piD_9_10 (by omega)) (piD_9_04 (by omega))
    · obtain ⟨ga, gb⟩ := (g4.resolve_left (by norm_num)).resolve_left (by norm_num)
      exact useD3B hn (by norm_num) h2 hs ga gb (piD_10_10 (by omega)) (piD_10_04 (by omega))
  rcases Nat.lt_or_ge t 15 with ht' | ht'
  · interval_cases t
    · exact useD4 hn (by norm_num) h2 hs (piD_11_02 (by omega))
    · exact useD4 hn (by norm_num) h2 hs (piD_12_02 (by omega))
    · exact useD4 hn (by norm_num) h2 hs (piD_13_02 (by omega))
    · exact useD4 hn (by norm_num) h2 hs (piD_14_02 (by omega))
  · exact useD5 hn ht' h2 hs

end KS34
end Alspach
