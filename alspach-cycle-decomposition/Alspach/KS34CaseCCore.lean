module

public import Alspach.KS34RowsC

@[expose] public section

/-!
# KS34: glue for V Lemma 11, Case C (`S = {1, 2, 3, 4, 5, 7}`, V §7.2)

For `t ≥ 1` every branch of Case C partitions `comp n S = {6} ∪ {8, …, ⌊n/2⌋}` into a head `S_t` and a tail.
Two head shapes occur (V's `St`, with a misprint in V corrected):

* form I: `S_t = {6} ∪ {8, …, b}`, tail `{b + 1, …, ⌊n/2⌋}` (H4 Lemma 93, or empty / `{n/2}`);
* form J: `S_t = {6} ∪ {8, …, b} ∪ {b + 2}`, tail `{b + 1} ∪ {b + 3, …, ⌊n/2⌋}` (H4 Lemma 94).

`glueI` / `glueJ` take a decomposition of the head and give `Dec n (comp n SC) (shape n t q h)`;
`glueI_free` / `glueJ_free` take an `n`-free certificate (`FreeOK`, KS34Cert) of the head instead.
`caseC_lang`: Case C4 for `t ≥ 61` (Linek–Mor extended Langford, `Langford.V_KS34_C4_a/b`, plus the
triple `{6, 3t, 3t + 6}` or `{6, 3t + 1, 3t + 7}`).
-/

namespace Alspach
namespace KS34

open Finset

variable {n : ℕ} [NeZero n]

/-- Case C's connection set `{1, 2, 3, 4, 5, 7}`. -/
abbrev SC : Finset ℕ := {1, 2, 3, 4, 5, 7}

/-! ## Tails -/

/-- Tail of form I: `{a, …, ⌊n/2⌋}` with `a + h + 4q = ⌊(n-1)/2⌋ + 1` (Lemma 93; empty or `{n/2}` when
`4q + h = 0`). -/
theorem tailI {a q h : ℕ} (ha1 : 1 ≤ a) (ha : a + h + 4 * q = (n - 1) / 2 + 1) :
    Dec n (Icc a (n / 2)) (shape n 0 q h) := by
  have hn0 := NeZero.ne n
  rcases Nat.eq_zero_or_pos (4 * q + h) with h0 | h0
  · obtain rfl : q = 0 := by omega
    obtain rfl : h = 0 := by omega
    rw [shape_ham, List.replicate_zero]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · exact (dec_half (n := n) hn).congr (by ext x; simp only [mem_singleton, mem_Icc]; constructor <;> intro hx <;> omega)
    · exact (Dec.of_plain_odd hn plain_empty).congr
        (by ext x; simp only [notMem_empty, mem_Icc, false_iff]; omega)
  · have hm := H4.lemma93 (n := n) (h := h) (q := q) (by omega) (by omega)
    rw [shape_zero]
    exact (Dec.of_mixed hm).congr (by ext x; simp only [mem_Icc]; constructor <;> intro hx <;> omega)

/-- Tail of form J: `{a} ∪ {a + 2, …, ⌊n/2⌋}` with `a + h + 4q = ⌊(n-1)/2⌋` (Lemma 94). -/
theorem tailJ {a q h : ℕ} (ha1 : 1 ≤ a) (ha : a + h + 4 * q = (n - 1) / 2) (h1 : 1 ≤ 4 * q + h)
    (h0 : h = 0 → n % 2 = 1)
    (hone : h = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11) :
    Dec n (insert a (Icc (a + 2) (n / 2))) (shape n 0 q h) := by
  have hm := H4.lemma94 (n := n) (h := h) (q := q) h1 (by omega) h0 hone
  rw [shape_zero]
  exact (Dec.of_mixed hm).congr
    (by ext x; simp only [mem_insert, mem_Icc]; constructor <;> intro hx <;> omega)

/-! ## Glue -/

theorem glue {T R : Finset ℕ} {t q1 h1 q2 h2 q h : ℕ} (hP : Plain n T (shape n t q1 h1))
    (hD : Dec n R (shape n 0 q2 h2)) (hT : ∀ x ∈ T, 1 ≤ x ∧ 2 * x < n)
    (hR : ∀ x ∈ R, 1 ≤ x ∧ 2 * x ≤ n) (hd : Disjoint T R)
    (hU : ∀ x, x ∈ comp n SC ↔ x ∈ T ∨ x ∈ R) (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n SC) (shape n t q h) := by
  have hu := Dec.union_plain hP hD hd (fun s hs => by have := hT s hs; omega) hR
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq ?_))
  · ext x; rw [mem_union, hU]
  · rw [hq, hh, Nat.add_zero]

/-- Form I glue: head `{6} ∪ {8, …, b}`. -/
theorem glueI {T : Finset ℕ} {b t q1 h1 q2 h2 q h : ℕ} (hP : Plain n T (shape n t q1 h1))
    (hT : ∀ x, x ∈ T ↔ x = 6 ∨ (8 ≤ x ∧ x ≤ b)) (hb : 8 ≤ b) (hbn : 2 * b < n)
    (ht : (b + 1) + h2 + 4 * q2 = (n - 1) / 2 + 1) (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n SC) (shape n t q h) := by
  refine glue hP (tailI (a := b + 1) (by omega) ht) (fun x hx => by rw [hT] at hx; omega)
    (fun x hx => by rw [mem_Icc] at hx; omega) ?_ ?_ hq hh
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hT] at hx
    rw [mem_Icc] at hx'
    omega
  · intro x
    simp only [comp, mem_sdiff, mem_Icc, hT, SC, mem_insert, mem_singleton]
    constructor <;> intro hx <;> omega

/-- Form J glue: head `{6} ∪ {8, …, b} ∪ {b + 2}`. -/
theorem glueJ {T : Finset ℕ} {b t q1 h1 q2 h2 q h : ℕ} (hP : Plain n T (shape n t q1 h1))
    (hT : ∀ x, x ∈ T ↔ x = 6 ∨ (8 ≤ x ∧ x ≤ b) ∨ x = b + 2) (hb : 8 ≤ b) (hbn : 2 * (b + 2) < n)
    (ht : (b + 1) + h2 + 4 * q2 = (n - 1) / 2) (h1' : 1 ≤ 4 * q2 + h2)
    (h0 : h2 = 0 → n % 2 = 1)
    (hone : h2 = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11)
    (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n SC) (shape n t q h) := by
  have hD := tailJ (n := n) (a := b + 1) (q := q2) (h := h2) (by omega) ht h1' h0 hone
  refine glue hP hD (fun x hx => by rw [hT] at hx; omega)
    (fun x hx => by rw [mem_insert, mem_Icc] at hx; omega) ?_ ?_ hq hh
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hT] at hx
    rw [mem_insert, mem_Icc] at hx'
    omega
  · intro x
    simp only [comp, mem_sdiff, mem_Icc, hT, SC, mem_insert, mem_singleton]
    constructor <;> intro hx <;> omega

/-! ## `n`-free heads (KS34Cert's `FreeOK`) -/

theorem memI (b x : ℕ) : x ∈ (6 :: List.range' 8 (b - 7)).toFinset ↔ x = 6 ∨ (8 ≤ x ∧ x ≤ b) := by
  simp only [List.mem_toFinset, List.mem_cons, List.mem_range'_1]
  constructor <;> intro hx <;> omega

theorem memJ (b x : ℕ) :
    x ∈ (6 :: List.range' 8 (b - 7) ++ [b + 2]).toFinset ↔ x = 6 ∨ (8 ≤ x ∧ x ≤ b) ∨ x = b + 2 := by
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_range'_1,
    List.not_mem_nil, or_false]
  constructor <;> intro hx <;> omega

/-- Form I with an `n`-free certificate of the head. -/
theorem glueI_free {b t q1 h1 q2 h2 q h : ℕ} {ps : List Piece}
    (hF : FreeOK b (6 :: List.range' 8 (b - 7)) t q1 h1 ps) (hb : 8 ≤ b) (hbn : 2 * b < n)
    (ht : (b + 1) + h2 + 4 * q2 = (n - 1) / 2 + 1) (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n SC) (shape n t q h) :=
  glueI (plain_of_free (T := (6 :: List.range' 8 (b - 7)).toFinset) (fun x => List.mem_toFinset) hF hbn) (memI b) hb hbn ht hq hh

/-- Form J with an `n`-free certificate of the head. -/
theorem glueJ_free {b t q1 h1 q2 h2 q h : ℕ} {ps : List Piece}
    (hF : FreeOK (b + 2) (6 :: List.range' 8 (b - 7) ++ [b + 2]) t q1 h1 ps) (hb : 8 ≤ b)
    (hbn : 2 * (b + 2) < n) (ht : (b + 1) + h2 + 4 * q2 = (n - 1) / 2) (h1' : 1 ≤ 4 * q2 + h2)
    (h0 : h2 = 0 → n % 2 = 1)
    (hone : h2 = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11)
    (hq : q1 + q2 = q) (hh : h1 + h2 = h) :
    Dec n (comp n SC) (shape n t q h) :=
  glueJ (plain_of_free (T := (6 :: List.range' 8 (b - 7) ++ [b + 2]).toFinset)
    (fun x => List.mem_toFinset) hF hbn) (memJ b) hb hbn ht h1' h0 hone hq hh

/-! ## Case C4 heads by triples only (Table 26, `13 ≤ t ≤ 60`)

Form I when `t ≡ 2, 3 (mod 4)` (`b = 3t + 6`), form J when `t ≡ 0, 1 (mod 4)` (`b = 3t + 5`). -/

theorem c4I {t q h : ℕ} {ps : List Piece}
    (hF : FreeOK (3 * t + 6) (6 :: List.range' 8 (3 * t + 6 - 7)) t 0 0 ps) (ht : 1 ≤ t)
    (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) :
    Dec n (comp n SC) (shape n t q h) :=
  glueI_free (q1 := 0) (h1 := 0) (q2 := q) (h2 := h) hF (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem c4J {t q h : ℕ} {ps : List Piece}
    (hF : FreeOK (3 * t + 5 + 2) (6 :: List.range' 8 (3 * t + 5 - 7) ++ [3 * t + 5 + 2]) t 0 0 ps)
    (ht : 1 ≤ t) (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) :
    Dec n (comp n SC) (shape n t q h) :=
  glueJ_free (q1 := 0) (h1 := 0) (q2 := q) (h2 := h) hF (by omega) (by omega) (by omega)
    (by omega) (fun h0 => by omega) (fun h1 => by omega) (by omega) (by omega)

/-! ## Case C4, `t ≥ 61`: extended Langford sequences (Linek–Mor) plus one triple -/

theorem shape_tri_succ (n t : ℕ) (ht : 1 ≤ t) :
    (List.replicate ((t - 1) * n) 3 ++ List.replicate n 3).Perm (shape n t 0 0) := by
  refine perm_of_eq ?_
  rw [← List.replicate_add]
  simp only [shape, Nat.zero_mul, List.replicate_zero, List.append_nil]
  congr 1
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]

/-- `t ≥ 61`, `t ≡ 2, 3 (mod 4)`: `{8, …, 3t + 5} \ {3t}` (Langford) and `{6, 3t, 3t + 6}`. -/
theorem caseC_lang_a {t q h : ℕ} (ht : 61 ≤ t) (hr : t % 4 = 2 ∨ t % 4 = 3) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n t q h) := by
  have hL := plain_of_triples (n := n) (Langford.V_KS34_C4_a t ht hr) (by omega)
    (fun s hs' => by rw [mem_erase, mem_Icc] at hs'; omega)
  have hX := tri_sum (n := n) (a := 6) (b := 3 * t) (c := 3 * t + 6) (by omega) (by omega) (by omega)
    (by omega)
  have hU := hL.union hX
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_erase, mem_Icc] at hx
      simp only [mem_insert, mem_singleton] at hx'
      omega)
    (fun s hs' => by rw [mem_erase, mem_Icc] at hs'; omega)
    (fun s hs' => by simp only [mem_insert, mem_singleton] at hs'; omega)
  refine glueI (b := 3 * t + 6) (q1 := 0) (h1 := 0) (q2 := q) (h2 := h) (hU.perm (shape_tri_succ n t
    (by omega))) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  intro x
  simp only [mem_union, mem_erase, mem_Icc, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

/-- `t ≥ 61`, `t ≡ 0, 1 (mod 4)`: `{8, …, 3t + 5} \ {3t + 1}` (Langford) and `{6, 3t + 1, 3t + 7}`. -/
theorem caseC_lang_b {t q h : ℕ} (ht : 61 ≤ t) (hr : t % 4 = 0 ∨ t % 4 = 1) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n t q h) := by
  have hL := plain_of_triples (n := n) (Langford.V_KS34_C4_b t ht hr) (by omega)
    (fun s hs' => by rw [mem_erase, mem_Icc] at hs'; omega)
  have hX := tri_sum (n := n) (a := 6) (b := 3 * t + 1) (c := 3 * t + 7) (by omega) (by omega)
    (by omega) (by omega)
  have hU := hL.union hX
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_erase, mem_Icc] at hx
      simp only [mem_insert, mem_singleton] at hx'
      omega)
    (fun s hs' => by rw [mem_erase, mem_Icc] at hs'; omega)
    (fun s hs' => by simp only [mem_insert, mem_singleton] at hs'; omega)
  refine glueJ (b := 3 * t + 5) (q1 := 0) (h1 := 0) (q2 := q) (h2 := h) (hU.perm (shape_tri_succ n t
    (by omega))) ?_ (by omega) (by omega) (by omega) (by omega) (fun h0 => by omega)
    (fun h1 => by omega) (by omega) (by omega)
  intro x
  simp only [mem_union, mem_erase, mem_Icc, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

theorem caseC_lang {t q h : ℕ} (ht : 61 ≤ t) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n t q h) := by
  rcases (show (t % 4 = 2 ∨ t % 4 = 3) ∨ (t % 4 = 0 ∨ t % 4 = 1) by omega) with hr | hr
  · exact caseC_lang_a ht hr h2 hs
  · exact caseC_lang_b ht hr h2 hs

end KS34
end Alspach
