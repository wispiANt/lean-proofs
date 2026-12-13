module

public import Alspach.KS34RowsA

@[expose] public section

/-!
# KS34: V Lemma 11, Case A (`S = {1, 2, 3, 4}`), arXiv:1204.3709 §7.2

`comp n {1,2,3,4} = {5, …, ⌊n/2⌋}`, `m = ⌊(n-1)/2⌋`, `3t + 4q + h = m - 4`, `h ≥ 2`.

* `t = 0`: `case0_A`.
* Base rows (`(n, t, q, h) ∈ rowsA`, includes the mod-`n` instances `(29,2)` and `(35,3)`).
* **A1** (`1 ≤ t ≤ 4`): `S_t = {5, …, 3t+8}` (`t = 1, 4`) or `{5, …, 3t+7} ∪ {3t+9}` (`t = 2, 3`),
  split by `π_t` into `t` difference triples and one difference quadruple `Q`; `Q` is read as `n`
  4-cycles when `q ≥ 1` and as two coprime pairs (four Hamilton cycles) when `q = 0`. Tail by
  Lemma 93 (`t = 1, 4`) or Lemma 94 (`t = 2, 3`).
* **A2** (`5 ≤ t ≤ 8`): `S_t = {5, …, 3t+6}`, `t` triples and one coprime pair `R`; tail Lemma 93.
* **A3** (`t ≥ 9`): Langford partitions `Langford.V_KS34_A3_a/b`; tail Lemma 93 / 94.

Main results: `caseA` and `lemma11_A` (the `S = {1,2,3,4}` instance of `Lemma11`).
-/

namespace Alspach
namespace KS34

open Finset

/-! ## Tails (H4 Lemmas 93 and 94, plus the empty tail) -/

theorem shape_nil (n : ℕ) : shape n 0 0 0 = [] := by simp [shape]

/-- Lemma 93 tail, including `4q + h = 0` (the tail is `∅` or `{n/2}`). -/
theorem tail93A {n : ℕ} [NeZero n] {q h : ℕ} (hle : 4 * q + h ≤ (n - 1) / 2) :
    Dec n (Icc ((n - 1) / 2 - h - 4 * q + 1) (n / 2)) (shape n 0 q h) := by
  rcases Nat.eq_zero_or_pos (4 * q + h) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ h = 0 := by omega
    rw [shape_nil]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hn0 : n ≠ 0 := NeZero.ne n
      have e : (n - 1) / 2 - 0 - 4 * 0 + 1 = n / 2 := by omega
      rw [e, Finset.Icc_self]
      exact dec_half (n := n) he
    · exact (Dec.of_plain_odd ho (plain_empty (n := n))).congr (Finset.Icc_eq_empty (by omega)).symm
  · rw [shape_zero]
    exact Dec.of_mixed (H4.lemma93 (n := n) h0 hle)

/-- Lemma 94 tail. -/
theorem tail94A {n : ℕ} [NeZero n] {q h : ℕ} (h1 : 1 ≤ 4 * q + h) (hle : 4 * q + h ≤ (n - 3) / 2)
    (h0 : h = 0 → n % 2 = 1)
    (hone : h = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11) :
    Dec n (insert ((n - 1) / 2 - h - 4 * q) (Icc ((n - 1) / 2 - h - 4 * q + 2) (n / 2)))
      (shape n 0 q h) := by
  rw [shape_zero]
  exact Dec.of_mixed (H4.lemma94 (n := n) h1 hle h0 hone)

/-! ## Glue: `S_t` part and tail -/

theorem glueA {n : ℕ} [NeZero n] {S T R : Finset ℕ} {t q h q1 h1 q2 h2 : ℕ}
    (hP : Plain n T (shape n t q1 h1)) (hD : Dec n R (shape n 0 q2 h2)) (hdis : Disjoint T R)
    (hU : T ∪ R = comp n S) (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n S) (shape n t q h) := by
  have hT : Good n T := fun s hs => good_comp (n := n) S s (by rw [← hU]; exact mem_union_left R hs)
  have hR : Good n R := fun s hs => good_comp (n := n) S s (by rw [← hU]; exact mem_union_right T hs)
  refine ((Dec.union_plain hP hD hdis hT hR).congr hU).perm
    ((shape_add_perm ..).trans (perm_of_eq ?_))
  rw [Nat.add_zero, hq, hh]

/-- The `n % 12` condition of Lemma 94 with `h = 1`. -/
def Mod12 (n : ℕ) : Prop :=
  n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11

/-! ## Generic branches -/

/-- A1 with `S_t = {5, …, b}`, `b = 3t + 8` (`t = 1, 4`): tail Lemma 93. -/
theorem a1_full {n t q h b : ℕ} [NeZero n] (hb : b = 3 * t + 8)
    (PQ : 2 * b < n → Plain n (Icc 5 b) (shape n t 1 0))
    (PH : 2 * b < n → Plain n (Icc 5 b) (shape n t 0 4))
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) (h2 : 2 ≤ h) (hq0 : q = 0 → 4 ≤ h) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h4 := hq0 rfl
    exact glueA (PH (by omega)) (tail93A (n := n) (q := 0) (h := h - 4) (by omega))
      (disjoint_left.2 fun s a c => by simp only [mem_Icc] at a c; omega)
      (by ext s; simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]; constructor <;> intro hx <;> omega)
      (by omega) (by omega)
  · exact glueA (PQ (by omega)) (tail93A (n := n) (q := q - 1) (h := h) (by omega))
      (disjoint_left.2 fun s a c => by simp only [mem_Icc] at a c; omega)
      (by ext s; simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]; constructor <;> intro hx <;> omega)
      (by omega) (by omega)

/-- A1 with `S_t = {5, …, a} ∪ {b}`, `a = 3t + 7`, `b = 3t + 9` (`t = 2, 3`): tail Lemma 94. -/
theorem a1_gap {n t q h a b : ℕ} [NeZero n] (ha : a = 3 * t + 7) (hb : b = 3 * t + 9)
    (PQ : 2 * b < n → Plain n (insert b (Icc 5 a)) (shape n t 1 0))
    (PH : 2 * b < n → Plain n (insert b (Icc 5 a)) (shape n t 0 4))
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) (h2 : 2 ≤ h)
    (hq0 : q = 0 → 6 ≤ h ∨ (h = 5 ∧ Mod12 n)) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h5 := hq0 rfl
    have h5' : 5 ≤ h := by rcases h5 with h5 | h5 <;> omega
    exact glueA (PH (by omega))
      (tail94A (n := n) (q := 0) (h := h - 4) (by omega) (by omega) (fun e => absurd e (by omega))
        (fun e => h5.elim (fun h6 => absurd e (by omega)) (fun hh => hh.2)))
      (disjoint_left.2 fun s c d => by simp only [mem_Icc, mem_insert] at c d; omega)
      (by ext s; simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]; constructor <;> intro hx <;> omega)
      (by omega) (by omega)
  · exact glueA (PQ (by omega))
      (tail94A (n := n) (q := q - 1) (h := h) (by omega) (by omega) (fun e => absurd e (by omega))
        (fun e => absurd e (by omega)))
      (disjoint_left.2 fun s c d => by simp only [mem_Icc, mem_insert] at c d; omega)
      (by ext s; simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]; constructor <;> intro hx <;> omega)
      (by omega) (by omega)

/-- A2 with `S_t = {5, …, b}`, `b = 3t + 6`: `t` triples and a coprime pair, tail Lemma 93. -/
theorem a2_gen {n t q h b : ℕ} [NeZero n] (hb : b = 3 * t + 6)
    (P : 2 * b < n → Plain n (Icc 5 b) (shape n t 0 2))
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) (h2 : 2 ≤ h) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) :=
  glueA (P (by omega)) (tail93A (n := n) (q := q) (h := h - 2) (by omega))
    (disjoint_left.2 fun s a c => by simp only [mem_Icc] at a c; omega)
    (by ext s; simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]; constructor <;> intro hx <;> omega)
    (by omega) (by omega)

/-! ## π_t (A1) and the A2 rows, `n`-free certificates (data: V's tables) -/

theorem pA1_1Q {n : ℕ} [NeZero n] (hn : 2 * 11 < n) : Plain n (Icc 5 11) (shape n 1 1 0) :=
  plain_of_free (B := 11) (ps := [.tri 5 6 11, .quad 7 8 9 10])
    (fun x => mem_Icc_range' 5 11 x) (by decide +kernel) hn

theorem pA1_1H {n : ℕ} [NeZero n] (hn : 2 * 11 < n) : Plain n (Icc 5 11) (shape n 1 0 4) :=
  plain_of_free (B := 11) (ps := [.tri 5 6 11, .quadH 7 8 9 10])
    (fun x => mem_Icc_range' 5 11 x) (by decide +kernel) hn

theorem memGap (b a x : ℕ) : x ∈ insert b (Icc 5 a) ↔ x ∈ b :: List.range' 5 (a + 1 - 5) := by
  rw [Finset.mem_insert, List.mem_cons, mem_Icc_range']

theorem pA1_2Q {n : ℕ} [NeZero n] (hn : 2 * 15 < n) :
    Plain n (insert 15 (Icc 5 13)) (shape n 2 1 0) :=
  plain_of_free (B := 15) (ps := [.tri 5 6 11, .tri 7 8 15, .quad 9 10 12 13])
    (memGap 15 13) (by decide +kernel) hn

theorem pA1_2H {n : ℕ} [NeZero n] (hn : 2 * 15 < n) :
    Plain n (insert 15 (Icc 5 13)) (shape n 2 0 4) :=
  plain_of_free (B := 15) (ps := [.tri 5 6 11, .tri 7 8 15, .quadH 9 10 12 13])
    (memGap 15 13) (by decide +kernel) hn

theorem pA1_3Q {n : ℕ} [NeZero n] (hn : 2 * 18 < n) :
    Plain n (insert 18 (Icc 5 16)) (shape n 3 1 0) :=
  plain_of_free (B := 18) (ps := [.tri 5 6 11, .tri 7 9 16, .tri 8 10 18, .quad 12 13 14 15])
    (memGap 18 16) (by decide +kernel) hn

theorem pA1_3H {n : ℕ} [NeZero n] (hn : 2 * 18 < n) :
    Plain n (insert 18 (Icc 5 16)) (shape n 3 0 4) :=
  plain_of_free (B := 18) (ps := [.tri 5 6 11, .tri 7 9 16, .tri 8 10 18, .quadH 12 13 14 15])
    (memGap 18 16) (by decide +kernel) hn

theorem pA1_4Q {n : ℕ} [NeZero n] (hn : 2 * 20 < n) : Plain n (Icc 5 20) (shape n 4 1 0) :=
  plain_of_free (B := 20)
    (ps := [.tri 5 10 15, .tri 6 11 17, .tri 7 9 16, .tri 8 12 20, .quad 13 14 18 19])
    (fun x => mem_Icc_range' 5 20 x) (by decide +kernel) hn

theorem pA1_4H {n : ℕ} [NeZero n] (hn : 2 * 20 < n) : Plain n (Icc 5 20) (shape n 4 0 4) :=
  plain_of_free (B := 20)
    (ps := [.tri 5 10 15, .tri 6 11 17, .tri 7 9 16, .tri 8 12 20, .quadH 13 14 18 19])
    (fun x => mem_Icc_range' 5 20 x) (by decide +kernel) hn

theorem pA2_5 {n : ℕ} [NeZero n] (hn : 2 * 21 < n) : Plain n (Icc 5 21) (shape n 5 0 2) :=
  plain_of_free (B := 21)
    (ps := [.tri 5 12 17, .tri 6 13 19, .tri 7 14 21, .tri 8 10 18, .tri 9 11 20, .pair 15 16])
    (fun x => mem_Icc_range' 5 21 x) (by decide +kernel) hn

theorem pA2_6 {n : ℕ} [NeZero n] (hn : 2 * 24 < n) : Plain n (Icc 5 24) (shape n 6 0 2) :=
  plain_of_free (B := 24)
    (ps := [.tri 5 13 18, .tri 6 14 20, .tri 7 15 22, .tri 8 16 24, .tri 9 10 19, .tri 11 12 23,
      .pair 17 21])
    (fun x => mem_Icc_range' 5 24 x) (by decide +kernel) hn

theorem pA2_7 {n : ℕ} [NeZero n] (hn : 2 * 27 < n) : Plain n (Icc 5 27) (shape n 7 0 2) :=
  plain_of_free (B := 27)
    (ps := [.tri 5 15 20, .tri 6 16 22, .tri 7 17 24, .tri 8 18 26, .tri 9 12 21, .tri 10 13 23,
      .tri 11 14 25, .pair 19 27])
    (fun x => mem_Icc_range' 5 27 x) (by decide +kernel) hn

theorem pA2_8 {n : ℕ} [NeZero n] (hn : 2 * 30 < n) : Plain n (Icc 5 30) (shape n 8 0 2) :=
  plain_of_free (B := 30)
    (ps := [.tri 5 17 22, .tri 6 18 24, .tri 7 19 26, .tri 8 13 21, .tri 9 16 25, .tri 10 20 30,
      .tri 11 12 23, .tri 14 15 29, .pair 27 28])
    (fun x => mem_Icc_range' 5 30 x) (by decide +kernel) hn

/-! ## The A1 instances that are base rows -/

/-- Every A1 instance with `q = 0` that the general branch cannot take is a base row (or one of the
mod-`n` instances `(29, 2)`, `(35, 3)`), all in `rowsA`. -/
theorem notRow {n t h : ℕ} (hr : (n, t, 0, h) ∉ rowsA) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (h2 : 2 ≤ h)
    (hs : 3 * t + h = (n - 1) / 2 - 4)
    (hb : ((t = 1 ∨ t = 4) ∧ h ≤ 3) ∨ ((t = 2 ∨ t = 3) ∧ h ≤ 4) ∨ (t = 2 ∧ h = 5 ∧ n = 32)) :
    False := by
  have h6 : h ≤ 5 := by omega
  have hlo : 2 * (3 * t + h + 4) + 1 ≤ n := by omega
  have hhi : n ≤ 2 * (3 * t + h + 4) + 2 := by omega
  interval_cases t <;> interval_cases h <;> (try omega) <;> interval_cases n <;>
    first | omega | exact hr (by simp [rowsA])

/-! ## The three subcases -/

theorem caseA1 {n t q h : ℕ} [NeZero n] (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) (hr : (n, t, q, h) ∉ rowsA) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  obtain rfl | rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · refine a1_full (b := 11) rfl pA1_1Q pA1_1H hs h2 fun hq => ?_
    subst hq
    by_contra hc
    exact notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)
  · refine a1_gap (a := 13) (b := 15) rfl rfl pA1_2Q pA1_2H hs h2 fun hq => ?_
    subst hq
    by_cases h6 : 6 ≤ h
    · exact Or.inl h6
    · right
      have h5 : h = 5 := by
        by_contra h5
        exact notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)
      have h32 : n ≠ 32 := fun e => notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)
      refine ⟨h5, ?_⟩
      unfold Mod12
      omega
  · refine a1_gap (a := 16) (b := 18) rfl rfl pA1_3Q pA1_3H hs h2 fun hq => ?_
    subst hq
    by_cases h6 : 6 ≤ h
    · exact Or.inl h6
    · right
      have h5 : h = 5 := by
        by_contra h5
        exact notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)
      have h32 : n ≠ 32 := fun e => notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)
      refine ⟨h5, ?_⟩
      unfold Mod12
      omega
  · refine a1_full (b := 20) rfl pA1_4Q pA1_4H hs h2 fun hq => ?_
    subst hq
    by_contra hc
    exact notRow hr (by norm_num) (by norm_num) h2 (by omega) (by omega)

theorem caseA2 {n t q h : ℕ} [NeZero n] (ht5 : 5 ≤ t) (ht8 : t ≤ 8) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  obtain rfl | rfl | rfl | rfl : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  · exact a2_gen (b := 21) rfl pA2_5 hs h2
  · exact a2_gen (b := 24) rfl pA2_6 hs h2
  · exact a2_gen (b := 27) rfl pA2_7 hs h2
  · exact a2_gen (b := 30) rfl pA2_8 hs h2

theorem shape_tri_only (n t : ℕ) : (List.replicate (t * n) 3).Perm (shape n t 0 0) :=
  perm_of_eq (by simp [shape])

theorem caseA3 {n t q h : ℕ} [NeZero n] (ht : 9 ≤ t) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  rcases (show (t % 4 = 0 ∨ t % 4 = 1) ∨ (t % 4 = 2 ∨ t % 4 = 3) by omega) with hr | hr
  · have P := (plain_of_triples (n := n) (Langford.V_KS34_A3_a t ht hr) (by norm_num)
      (fun s hs' => by simp only [mem_Icc] at hs'; omega)).perm (shape_tri_only n t)
    refine glueA P (tail93A (n := n) (q := q) (h := h) (by omega))
      (disjoint_left.2 fun s a c => by simp only [mem_Icc] at a c; omega) ?_ (by omega) (by omega)
    ext s
    simp only [comp, mem_union, mem_Icc, mem_sdiff, mem_insert, mem_singleton]
    constructor <;> intro hx <;> omega
  · have P := (plain_of_triples (n := n) (Langford.V_KS34_A3_b t ht hr) (by norm_num)
      (fun s hs' => by simp only [mem_erase, mem_Icc] at hs'; omega)).perm (shape_tri_only n t)
    refine glueA P (tail94A (n := n) (q := q) (h := h) (by omega) (by omega)
        (fun e => absurd e (by omega)) (fun e => absurd e (by omega)))
      (disjoint_left.2 fun s a c => by simp only [mem_erase, mem_Icc, mem_insert] at a c; omega)
      ?_ (by omega) (by omega)
    ext s
    simp only [comp, mem_union, mem_Icc, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    constructor <;> intro hx <;> omega

/-! ## Case A of Lemma 11 -/

/-- **V Lemma 11, Case A** (`S = {1, 2, 3, 4}`): for `n ≥ 9`, `h ≥ 2` and
`3t + 4q + h = ⌊(n-1)/2⌋ - 4`, `K_n - ⟨{1,2,3,4}⟩_n` (minus a perfect matching for even `n`) has a
`(3^{tn}, 4^{qn}, n^h)`-decomposition. No exceptions. -/
theorem caseA (n : ℕ) [NeZero n] (t q h : ℕ) (hn : 9 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 4) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact case0_A hn h2 (by omega)
  by_cases hr : (n, t, q, h) ∈ rowsA
  · exact rowsA_dec hr
  rcases (show t ≤ 4 ∨ (5 ≤ t ∧ t ≤ 8) ∨ 9 ≤ t by omega) with h4 | ⟨h5, h8⟩ | h9
  · exact caseA1 ht h4 h2 hs hr
  · exact caseA2 h5 h8 h2 hs
  · exact caseA3 h9 h2 hs

/-- `caseA` in the hypothesis form of `Lemma11` for `S = {1, 2, 3, 4}` (KS34Main's dispatch). -/
theorem lemma11_A (n : ℕ) [NeZero n] (t q h : ℕ)
    (hS : ∀ s ∈ ({1, 2, 3, 4} : Finset ℕ), 2 * s + 1 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - ({1, 2, 3, 4} : Finset ℕ).card) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  have hn := hS 4 (by simp)
  have hc : ({1, 2, 3, 4} : Finset ℕ).card = 4 := by decide
  exact caseA n t q h (by omega) h2 (by rw [hc] at hs; exact hs)

end KS34
end Alspach
