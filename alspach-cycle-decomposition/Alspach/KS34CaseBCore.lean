module

public import Alspach.KS34Cert

@[expose] public section

/-!
# KS34: shared glue for V §7.2 Case B (`S = {1, 2, 3, 4, 6}`)

`comp n {1,2,3,4,6} = {5} ∪ {7, …, ⌊n/2⌋}`. Every branch of Case B splits it as `S_t ∪ R`:

* form 1: `S_t = {5} ∪ {7, …, M}`, `R = {M+1, …, ⌊n/2⌋}` (H4 Lemma 93, or `R` empty / `{n/2}`):
  `glue1`;
* form 2: `S_t = {5} ∪ {7, …, M} ∪ {M+2}`, `R = {M+1} ∪ {M+3, …, ⌊n/2⌋}` (H4 Lemma 94): `glue2`.

`B1f1`, `B1f2` (Case B1, `Q` read as a quadruple when `q ≥ 1` and as four Hamilton cycles when
`q = 0`), `B2f` (Case B2, the pair `R` as two Hamilton cycles) and `PB3`/`lang_B3` (Case B3,
`t ≥ 53`: Linek–Mor extended Langford, `Langford.V_KS34_B3_a/b`, plus `{5, 3t, 3t+5}` or
`{5, 3t+1, 3t+6}`).
-/

namespace Alspach
namespace KS34

open Finset

theorem memF1 (M x : ℕ) : x ∈ (insert 5 (Finset.Icc 7 M) : Finset ℕ) ↔
    x ∈ 5 :: List.range' 7 (M + 1 - 7) := by
  rw [Finset.mem_insert, mem_Icc_range', List.mem_cons]

theorem memF2 (M x : ℕ) : x ∈ (insert (M + 2) (insert 5 (Finset.Icc 7 M)) : Finset ℕ) ↔
    x ∈ (M + 2) :: 5 :: List.range' 7 (M + 1 - 7) := by
  rw [Finset.mem_insert, Finset.mem_insert, mem_Icc_range', List.mem_cons, List.mem_cons]

theorem rep_eq_shape (n q h : ℕ) :
    List.replicate (q * n) 4 ++ List.replicate h n = shape n 0 q h := by
  simp [shape]

/-- The empty tail: `R = ∅` for odd `n`, `R = {n/2}` (the perfect matching) for even `n`. -/
theorem tail0 {n : ℕ} [NeZero n] : Dec n (Icc ((n - 1) / 2 + 1) (n / 2)) [] := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have e : (n - 1) / 2 + 1 = n / 2 := by omega
    rw [e, Finset.Icc_self]
    exact dec_half he
  · have e : ¬ ((n - 1) / 2 + 1 ≤ n / 2) := by omega
    rw [Finset.Icc_eq_empty e]
    exact Dec.of_plain_odd ho plain_empty

/-- H4 Lemma 93, including the empty tail (`tail0`). -/
theorem tail93 {n : ℕ} [NeZero n] {q h : ℕ} (hle : 4 * q + h ≤ (n - 1) / 2) :
    Dec n (Icc ((n - 1) / 2 - h - 4 * q + 1) (n / 2))
      (List.replicate (q * n) 4 ++ List.replicate h n) := by
  rcases Nat.eq_zero_or_pos (4 * q + h) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ h = 0 := by omega
    rw [show (n - 1) / 2 - 0 - 4 * 0 + 1 = (n - 1) / 2 + 1 by simp,
      show List.replicate (0 * n) 4 ++ List.replicate 0 n = ([] : List ℕ) by simp]
    exact tail0
  · exact Dec.of_mixed (H4.lemma93 (n := n) (by omega) hle)

/-- Form 1: `S_t = {5} ∪ {7, …, M}`, tail by Lemma 93. -/
theorem glue1 {n : ℕ} [NeZero n] {M t q h t1 q1 h1 q2 h2 : ℕ} (hM : 7 ≤ M) (hn : 2 * M < n)
    (hP : Plain n (insert 5 (Icc 7 M)) (shape n t1 q1 h1)) (hs : 4 * q2 + h2 + M = (n - 1) / 2)
    (et : t = t1) (eq' : q = q1 + q2) (eh : h = h1 + h2) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  subst et eq' eh
  have hD := tail93 (n := n) (q := q2) (h := h2) (by omega)
  have hd : Disjoint (insert 5 (Icc 7 M)) (Icc ((n - 1) / 2 - h2 - 4 * q2 + 1) (n / 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_Icc] at hx hx'
    omega
  have g1 : Good n (insert 5 (Icc 7 M)) := by
    intro s hs'
    simp only [Finset.mem_insert, Finset.mem_Icc] at hs'
    omega
  have g2 : Good n (Icc ((n - 1) / 2 - h2 - 4 * q2 + 1) (n / 2)) := by
    intro s hs'
    simp only [Finset.mem_Icc] at hs'
    omega
  have hu := Dec.union_plain hP hD hd g1 g2
  rw [rep_eq_shape] at hu
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq (by rw [Nat.add_zero])))
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc, comp, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor <;> intro hx <;> omega

/-- Form 2: `S_t = {5} ∪ {7, …, M} ∪ {M+2}`, tail by Lemma 94. -/
theorem glue2 {n : ℕ} [NeZero n] {M t q h t1 q1 h1 q2 h2 : ℕ} (hM : 7 ≤ M) (hn : 2 * (M + 2) < n)
    (hP : Plain n (insert (M + 2) (insert 5 (Icc 7 M))) (shape n t1 q1 h1))
    (hs : 4 * q2 + h2 + M + 1 = (n - 1) / 2) (hpos : 1 ≤ 4 * q2 + h2)
    (h0 : h2 = 0 → n % 2 = 1)
    (hone : h2 = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11)
    (et : t = t1) (eq' : q = q1 + q2) (eh : h = h1 + h2) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  subst et eq' eh
  have hD := Dec.of_mixed (H4.lemma94 (n := n) (h := h2) (q := q2) hpos (by omega) h0 hone)
  have hd : Disjoint (insert (M + 2) (insert 5 (Icc 7 M)))
      (insert ((n - 1) / 2 - h2 - 4 * q2) (Icc ((n - 1) / 2 - h2 - 4 * q2 + 2) (n / 2))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_Icc] at hx hx'
    omega
  have g1 : Good n (insert (M + 2) (insert 5 (Icc 7 M))) := by
    intro s hs'
    simp only [Finset.mem_insert, Finset.mem_Icc] at hs'
    omega
  have g2 : Good n
      (insert ((n - 1) / 2 - h2 - 4 * q2) (Icc ((n - 1) / 2 - h2 - 4 * q2 + 2) (n / 2))) := by
    intro s hs'
    simp only [Finset.mem_insert, Finset.mem_Icc] at hs'
    omega
  have hu := Dec.union_plain hP hD hd g1 g2
  rw [rep_eq_shape] at hu
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq (by rw [Nat.add_zero])))
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc, comp, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor <;> intro hx <;> omega

/-! ## Case B1 (`1 ≤ t ≤ 6`): `π_t` = `t` triples and one quadruple `Q` -/

/-- B1, `t ∈ {1, 2, 5, 6}`: `S_t = {5} ∪ {7, …, 3t+9}`. -/
theorem B1f1 {n : ℕ} [NeZero n] {t q h M : ℕ} (hM : M = 3 * t + 9) (h7 : 7 ≤ M)
    (P1 : 2 * M < n → Plain n (insert 5 (Icc 7 M)) (shape n t 1 0))
    (P0 : 2 * M < n → Plain n (insert 5 (Icc 7 M)) (shape n t 0 4))
    (hn : 2 * M < n) (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact glue1 (q2 := 0) (h2 := h - 4) h7 hn (P0 hn) (by omega) rfl (by omega) (by omega)
  · exact glue1 (q2 := q - 1) (h2 := h) h7 hn (P1 hn) (by omega) rfl (by omega) (by omega)

/-- B1, `t ∈ {3, 4}`: `S_t = {5} ∪ {7, …, 3t+8} ∪ {3t+10}`. -/
theorem B1f2 {n : ℕ} [NeZero n] {t q h M : ℕ} (hM : M = 3 * t + 8) (h7 : 7 ≤ M)
    (P1 : 2 * (M + 2) < n → Plain n (insert (M + 2) (insert 5 (Icc 7 M))) (shape n t 1 0))
    (P0 : 2 * (M + 2) < n → Plain n (insert (M + 2) (insert 5 (Icc 7 M))) (shape n t 0 4))
    (hn : 2 * (M + 2) < n) (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5)
    (hq0 : q = 0 → 6 ≤ h ∨ (h = 5 ∧ (n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨
      n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11))) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hh := hq0 rfl
    exact glue2 (q2 := 0) (h2 := h - 4) h7 hn (P0 hn) (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega) rfl (by omega) (by omega)
  · exact glue2 (q2 := q - 1) (h2 := h) h7 hn (P1 hn) (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega) rfl (by omega) (by omega)

/-! ## Case B2 (`7 ≤ t ≤ 10`): `t` triples and one coprime pair `R` -/

theorem B2f {n : ℕ} [NeZero n] {t q h M : ℕ} (hM : M = 3 * t + 7) (h7 : 7 ≤ M)
    (P : 2 * M < n → Plain n (insert 5 (Icc 7 M)) (shape n t 0 2))
    (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  have hn : 2 * M < n := by omega
  exact glue1 (q2 := q) (h2 := h - 2) h7 hn (P hn) (by omega) rfl (by omega) (by omega)

/-! ## Case B3 (`t ≥ 11`) -/

/-- The `(3^{tn})`-decomposition of `⟨S_t⟩_n` in both B3 forms (`t ≡ 1, 2` and `t ≡ 0, 3 (mod 4)`). -/
abbrev PB3 (n : ℕ) [NeZero n] (t : ℕ) : Prop :=
  (t % 4 = 1 ∨ t % 4 = 2 → Plain n (insert 5 (Icc 7 (3 * t + 5))) (shape n t 0 0)) ∧
  (t % 4 = 0 ∨ t % 4 = 3 →
    Plain n (insert (3 * t + 4 + 2) (insert 5 (Icc 7 (3 * t + 4)))) (shape n t 0 0))

/-- B3, `t ≥ 53`: extended Langford (`V_KS34_B3_a/b`) plus `{5, 3t, 3t+5}` or `{5, 3t+1, 3t+6}`. -/
theorem lang_B3 {n t : ℕ} [NeZero n] (ht : 53 ≤ t) (hn : 2 * (3 * t + 6) < n) : PB3 n t := by
  have e : (t - 1) * n + n = t * n := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp [Nat.add_mul]
  have hp : (List.replicate ((t - 1) * n) 3 ++ List.replicate n 3).Perm (shape n t 0 0) :=
    perm_of_eq (by rw [← List.replicate_add, e]; simp [shape])
  constructor
  · intro hr
    have P1 := plain_of_triples (n := n) (Langford.V_KS34_B3_a t ht hr) (by norm_num)
      (fun s hs => by simp only [Finset.mem_erase, Finset.mem_Icc] at hs; omega)
    have P2 := tri_sum (n := n) (a := 5) (b := 3 * t) (c := 3 * t + 5) (by norm_num) (by omega)
      (by omega) (by omega)
    have hd : Disjoint ((Finset.Icc 7 (3 * t + 4)).erase (3 * t)) ({5, 3 * t, 3 * t + 5} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      omega
    have hu := P1.union P2 hd
      (fun s hs => by simp only [Finset.mem_erase, Finset.mem_Icc] at hs; omega)
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    refine (hu.congr ?_).perm hp
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> intro hx <;> omega
  · intro hr
    have P1 := plain_of_triples (n := n) (Langford.V_KS34_B3_b t ht hr) (by norm_num)
      (fun s hs => by simp only [Finset.mem_erase, Finset.mem_Icc] at hs; omega)
    have P2 := tri_sum (n := n) (a := 5) (b := 3 * t + 1) (c := 3 * t + 6) (by norm_num)
      (by omega) (by omega) (by omega)
    have hd : Disjoint ((Finset.Icc 7 (3 * t + 4)).erase (3 * t + 1))
        ({5, 3 * t + 1, 3 * t + 6} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      omega
    have hu := P1.union P2 hd
      (fun s hs => by simp only [Finset.mem_erase, Finset.mem_Icc] at hs; omega)
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    refine (hu.congr ?_).perm hp
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> intro hx <;> omega

end KS34
end Alspach
