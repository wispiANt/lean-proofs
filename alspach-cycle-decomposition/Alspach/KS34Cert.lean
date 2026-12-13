module

public import Alspach.KS34Core

@[expose] public section

/-!
# KS34: row and partition certificates for V Lemma 11

* `Piece`: one block of a partition of a difference set, with its decomposition tool:
  `tri a b c` (difference triple `a + b = c` or `a + b + c = n`: `n` triangles), `unit a` (one Hamilton
  cycle), `pair a b` (Theorem 87, two Hamilton cycles), `dean a b c` (Theorem 89 with
  `gcd(b, c, n) ≤ 2`, `a` a unit: three Hamilton cycles), `quad a b c d` (difference quadruple
  `a + d = b + c` or `a + n = b + c + d`: `n` 4-cycles) and `quadH a b c d` (the 4-set read as the two
  pairs `{a, b}`, `{c, d}`: four Hamilton cycles).
* `PM`: the block carrying the perfect matching for even `n`: `none` (odd `n`), `half` (`{n/2}`),
  `c5r a b` (`{a, b, n/2}`, Theorem 88), `prism c` (`{c, c + 1}`, `n = 2c + 2`).
* `plain_of_list`: checked pieces with disjoint supports give `Plain n (⋃) (shape n #tri #quad #ham)`.
* **(b) `dec_of_row`**: a concrete-`n` row certificate `RowOK` (decided by `decide +kernel`) gives
  `Dec n (comp n S) (shape n t q h)`. The rows themselves are in the generated `KS34Rows*.lean`.
* **(a) `plain_of_free`**: an `n`-free certificate `FreeOK B Tl t q h ps` (plain triples `a + b = c`,
  plain quadruples `a + d = b + c`, coprime pairs, quadruples as two coprime pairs) gives
  `Plain n T (shape n t q h)` for every `n > 2B` (`B` bounds the entries), `T` the set listed by `Tl`.
  Use `.quad` for the "Q as quads" reading and `.quadH` for the "Q as Hamilton pairs" reading.
-/

namespace Alspach
namespace KS34

open Finset

/-! ## Shapes -/

theorem perm_of_eq {l l' : List ℕ} (h : l = l') : l.Perm l' := h ▸ List.Perm.refl _

theorem shape_tri (n : ℕ) : shape n 1 0 0 = List.replicate n 3 := by simp [shape]

theorem shape_quad (n : ℕ) : shape n 0 1 0 = List.replicate n 4 := by simp [shape]

theorem shape_ham (n k : ℕ) : shape n 0 0 k = List.replicate k n := by simp [shape]

theorem shape_add_perm (n a b c a' b' c' : ℕ) :
    (shape n a b c ++ shape n a' b' c').Perm (shape n (a + a') (b + b') (c + c')) := by
  rw [List.perm_iff_count]
  intro x
  simp only [shape, List.count_append, List.count_replicate]
  split_ifs <;> ring

/-! ## Pieces -/

/-- A block of a partition with its decomposition tool. -/
inductive Piece where
  | tri (a b c : ℕ)
  | unit (a : ℕ)
  | pair (a b : ℕ)
  | dean (a b c : ℕ)
  | quad (a b c d : ℕ)
  | quadH (a b c d : ℕ)

namespace Piece

/-- The differences of the block. -/
def elems : Piece → List ℕ
  | tri a b c => [a, b, c]
  | unit a => [a]
  | pair a b => [a, b]
  | dean a b c => [a, b, c]
  | quad a b c d => [a, b, c, d]
  | quadH a b c d => [a, b, c, d]

/-- Number of `n`-fold triangle families. -/
def n3 : Piece → ℕ
  | tri .. => 1
  | _ => 0

/-- Number of `n`-fold 4-cycle families. -/
def n4 : Piece → ℕ
  | quad .. => 1
  | _ => 0

/-- Number of Hamilton cycles. -/
def nH : Piece → ℕ
  | tri .. => 0
  | unit _ => 1
  | pair .. => 2
  | dean .. => 3
  | quad .. => 0
  | quadH .. => 4

/-- The check of a block for a concrete `n`. -/
def ok (n : ℕ) : Piece → Bool
  | tri a b c => decide (1 ≤ a ∧ a < b ∧ b < c ∧ 2 * c < n ∧ (a + b = c ∨ a + b + c = n))
  | unit a => decide (3 ≤ n ∧ 1 ≤ a ∧ 2 * a < n ∧ Nat.gcd a n = 1)
  | pair a b => decide (1 ≤ a ∧ a < b ∧ 2 * b < n ∧ Nat.gcd (Nat.gcd a b) n = 1)
  | dean a b c => decide (1 ≤ a ∧ 1 ≤ b ∧ b < c ∧ a ≠ b ∧ a ≠ c ∧ 2 * a < n ∧ 2 * c < n ∧
      Nat.gcd a n = 1 ∧ Nat.gcd (Nat.gcd b c) n ≤ 2)
  | quad a b c d => decide (1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ 2 * d < n ∧
      (a + d = b + c ∨ a + n = b + c + d))
  | quadH a b c d => decide (1 ≤ a ∧ a < b ∧ 2 * b < n ∧ Nat.gcd (Nat.gcd a b) n = 1 ∧
      1 ≤ c ∧ c < d ∧ 2 * d < n ∧ Nat.gcd (Nat.gcd c d) n = 1 ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)

/-- The `n`-free check (plain triples and quadruples, coprime pairs); units and Dean triples are
never `n`-free. -/
def okFree : Piece → Bool
  | tri a b c => decide (1 ≤ a ∧ a < b ∧ b < c ∧ a + b = c)
  | pair a b => decide (1 ≤ a ∧ a < b ∧ Nat.gcd a b = 1)
  | quad a b c d => decide (1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ a + d = b + c)
  | quadH a b c d => decide (1 ≤ a ∧ a < b ∧ Nat.gcd a b = 1 ∧ 1 ≤ c ∧ c < d ∧ Nat.gcd c d = 1 ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
  | _ => false

theorem gcd_one {a b n : ℕ} (h : Nat.gcd a b = 1) : Nat.gcd (Nat.gcd a b) n = 1 := by
  rw [h, Nat.gcd_one_left]

theorem ok_of_free {n : ℕ} (p : Piece) (h : p.okFree = true) (hn : ∀ x ∈ p.elems, 2 * x < n) :
    p.ok n = true := by
  cases p with
  | tri a b c =>
    simp only [okFree, ok, decide_eq_true_eq, elems, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h hn ⊢
    omega
  | pair a b =>
    simp only [okFree, ok, decide_eq_true_eq, elems, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h hn ⊢
    exact ⟨h.1, h.2.1, hn.2, gcd_one h.2.2⟩
  | quad a b c d =>
    simp only [okFree, ok, decide_eq_true_eq, elems, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h hn ⊢
    omega
  | quadH a b c d =>
    simp only [okFree, ok, decide_eq_true_eq, elems, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h hn ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, hn.2.1, gcd_one h3, h4, h5, hn.2.2.2, gcd_one h6, h7⟩
  | unit a => simp [okFree] at h
  | dean a b c => simp [okFree] at h

theorem good_of_ok {n : ℕ} (p : Piece) (h : p.ok n = true) : ∀ x ∈ p.elems, 1 ≤ x ∧ 2 * x < n := by
  intro x hx
  cases p with
  | tri a b c =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | unit a =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | pair a b =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | dean a b c =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | quad a b c d =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | quadH a b c d =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

theorem good_pair {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha2 : 2 * a < n) (hb2 : 2 * b < n) :
    Good n {a, b} := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  omega

/-- Soundness of one block. -/
theorem plain_of_ok {n : ℕ} [NeZero n] (p : Piece) (h : p.ok n = true) :
    Plain n p.elems.toFinset (shape n p.n3 p.n4 p.nH) := by
  cases p with
  | tri a b c =>
    show Plain n _ (shape n 1 0 0)
    rw [shape_tri]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5 | h5⟩ := h
    · exact (tri_sum (n := n) h1 h2 h5 h4).congr (by ext x; simp [elems])
    · exact (tri_wrap (n := n) h1 h2 h3 h5 h4).congr (by ext x; simp [elems])
  | unit a =>
    show Plain n _ (shape n 0 0 1)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact (plain_unit (n := n) h1 (by omega) h4).congr (by ext x; simp [elems])
  | pair a b =>
    show Plain n _ (shape n 0 0 2)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact (plain_pair (n := n) h1 (by omega) (by omega) (by omega) h3 h4).congr
      (by ext x; simp [elems])
  | dean a b c =>
    show Plain n _ (shape n 0 0 3)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact (plain_dean (n := n) h1 h2 (by omega) h4 h5 (by omega) h6 (by omega) h7 h8 h9).congr
      (by ext x; simp [elems])
  | quad a b c d =>
    show Plain n _ (shape n 0 1 0)
    rw [shape_quad]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6 | h6⟩ := h
    · exact (plain_quad (n := n) h1 h2 h3 h4 h5 h6).congr (by ext x; simp [elems])
    · exact ((Plain.of_quads (H4.quad_wrap (n := n) h1 h2 h3 h4 h5 h6)).congr
        (by ext x; simp [elems])).perm (perm_of_eq (by rw [Nat.one_mul]))
  | quadH a b c d =>
    show Plain n _ (shape n 0 0 4)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    have p1 := plain_pair (n := n) h1 (by omega) (by omega) (by omega) h3 h4
    have p2 := plain_pair (n := n) h5 (by omega) (by omega) (by omega) h7 h8
    have hd : Disjoint ({a, b} : Finset ℕ) {c, d} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
    exact (p1.union p2 hd (good_pair h1 (by omega) (by omega) h3)
      (good_pair h5 (by omega) (by omega) h7)).congr (by ext x; simp only [elems, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto)

end Piece

/-! ## Lists of pieces -/

/-- All differences of a list of blocks. -/
def flat (ps : List Piece) : List ℕ := ps.flatMap Piece.elems

def c3 (ps : List Piece) : ℕ := (ps.map Piece.n3).sum
def c4 (ps : List Piece) : ℕ := (ps.map Piece.n4).sum
def cH (ps : List Piece) : ℕ := (ps.map Piece.nH).sum

theorem mem_flat {ps : List Piece} {x : ℕ} : x ∈ flat ps ↔ ∃ p ∈ ps, x ∈ p.elems := by
  simp [flat, List.mem_flatMap]

theorem good_flat {n : ℕ} {ps : List Piece} (hok : ∀ p ∈ ps, p.ok n = true) :
    ∀ x ∈ flat ps, 1 ≤ x ∧ 2 * x < n := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_flat.1 hx
  exact p.good_of_ok (hok p hp) x hx

/-- Checked blocks with pairwise disjoint supports decompose their union. -/
theorem plain_of_list {n : ℕ} [NeZero n] :
    ∀ (ps : List Piece), (∀ p ∈ ps, p.ok n = true) → (flat ps).Nodup →
      Plain n (flat ps).toFinset (shape n (c3 ps) (c4 ps) (cH ps))
  | [], _, _ => by
    show Plain n _ (shape n 0 0 0)
    rw [shape_ham]
    exact (plain_empty (n := n)).congr (by simp [flat])
  | p :: ps, hok, hnd => by
    have hnd' : (p.elems ++ flat ps).Nodup := by
      rw [flat, List.flatMap_cons] at hnd
      exact hnd
    have hdis := List.disjoint_of_nodup_append hnd'
    have ih := plain_of_list ps (fun r hr => hok r (List.mem_cons_of_mem _ hr))
      (List.Nodup.of_append_right hnd')
    have hp := p.plain_of_ok (hok p (List.mem_cons_self ..))
    have hg := good_flat (n := n) (fun r hr => hok r (List.mem_cons_of_mem _ hr))
    have hgp := p.good_of_ok (hok p (List.mem_cons_self ..))
    have hu := hp.union ih
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [List.mem_toFinset] at hx hx'
        exact hdis hx hx')
      (fun s hs => by have := hgp s (List.mem_toFinset.1 hs); omega)
      (fun s hs => by have := hg s (List.mem_toFinset.1 hs); omega)
    refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq ?_))
    · simp only [flat, List.flatMap_cons, List.toFinset_append]
    · simp [c3, c4, cH]

/-! ## (b) Concrete-`n` rows -/

/-- The block carrying the perfect matching (`none` for odd `n`). -/
inductive PM where
  | none
  | half
  | c5r (a b : ℕ)
  | prism (c : ℕ)

namespace PM

def elems (n : ℕ) : PM → List ℕ
  | none => []
  | half => [n / 2]
  | c5r a b => [a, b, n / 2]
  | prism c => [c, c + 1]

def nH : PM → ℕ
  | none => 0
  | half => 0
  | c5r .. => 2
  | prism _ => 1

def ok (n : ℕ) : PM → Bool
  | none => decide (n % 2 = 1)
  | half => decide (n % 2 = 0 ∧ 2 ≤ n)
  | c5r a b => decide (n % 2 = 0 ∧ 1 ≤ a ∧ a < b ∧ 2 * b < n ∧ Nat.gcd (Nat.gcd a b) (n / 2) = 1)
  | prism c => decide (1 ≤ c ∧ n = 2 * c + 2)

theorem good_of_ok {n : ℕ} (m : PM) (h : m.ok n = true) : ∀ x ∈ m.elems n, 1 ≤ x ∧ 2 * x ≤ n := by
  intro x hx
  cases m with
  | none => simp [elems] at hx
  | half =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | c5r a b =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | prism c =>
    simp only [ok, decide_eq_true_eq] at h
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

theorem dec_of_ok {n : ℕ} [NeZero n] (m : PM) (h : m.ok n = true) :
    Dec n (m.elems n).toFinset (shape n 0 0 m.nH) := by
  cases m with
  | none =>
    show Dec n _ (shape n 0 0 0)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    exact (Dec.of_plain_odd h plain_empty).congr (by simp [elems])
  | half =>
    show Dec n _ (shape n 0 0 0)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    exact (dec_half (n := n) h.1).congr (by ext x; simp [elems])
  | c5r a b =>
    show Dec n _ (shape n 0 0 2)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact (dec_c5r (n := n) h1 h2 (by omega) (by omega) (by omega) h4 h5).congr
      (by ext x; simp [elems])
  | prism c =>
    show Dec n _ (shape n 0 0 1)
    rw [shape_ham]
    simp only [ok, decide_eq_true_eq] at h
    exact (dec_prism (n := n) h.1 h.2).congr (by ext x; simp [elems])

end PM

/-- A row certificate: checked blocks and matching block, pairwise disjoint, with counts
`(t, q, h)`, partitioning `{1, …, ⌊n/2⌋} \ Sl`. Decidable; rows are proved by `decide +kernel`. -/
abbrev RowOK (n : ℕ) (Sl : List ℕ) (t q h : ℕ) (ps : List Piece) (pm : PM) : Prop :=
  (∀ p ∈ ps, p.ok n = true) ∧ pm.ok n = true ∧ (flat ps ++ pm.elems n).Nodup ∧
    c3 ps = t ∧ c4 ps = q ∧ cH ps + pm.nH = h ∧
    (∀ x ∈ flat ps ++ pm.elems n, x ≤ n / 2 ∧ x ∉ Sl) ∧
    (∀ x ∈ List.range (n / 2 + 1), x = 0 ∨ x ∈ Sl ∨ x ∈ flat ps ++ pm.elems n)

/-- **(b) Row soundness.** A row certificate gives `Dec n (comp n S) (shape n t q h)`. -/
theorem dec_of_row {n : ℕ} [NeZero n] {S : Finset ℕ} {Sl : List ℕ} {t q h : ℕ} {ps : List Piece}
    {pm : PM} (hS : ∀ x, x ∈ S ↔ x ∈ Sl) (hr : RowOK n Sl t q h ps pm) :
    Dec n (comp n S) (shape n t q h) := by
  obtain ⟨hok, hpm, hnd, e3, e4, eH, hin, hcov⟩ := hr
  have hdis := List.disjoint_of_nodup_append hnd
  have hP := plain_of_list ps hok (List.Nodup.of_append_left hnd)
  have hD := pm.dec_of_ok hpm
  have hg := good_flat hok
  have hgm := pm.good_of_ok hpm
  have hu := Dec.union_plain hP hD
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [List.mem_toFinset] at hx hx'
      exact hdis hx hx')
    (fun s hs => by have := hg s (List.mem_toFinset.1 hs); omega)
    (fun s hs => hgm s (List.mem_toFinset.1 hs))
  refine (hu.congr ?_).perm ((shape_add_perm ..).trans (perm_of_eq ?_))
  · ext x
    simp only [Finset.mem_union, List.mem_toFinset, comp, Finset.mem_sdiff, Finset.mem_Icc, hS]
    constructor
    · intro hx
      have h1 := hin x (List.mem_append.2 hx)
      have h0 : 1 ≤ x := by
        rcases hx with hx | hx
        exacts [(hg x hx).1, (hgm x hx).1]
      exact ⟨⟨h0, h1.1⟩, h1.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases hcov x (List.mem_range.2 (by omega)) with h0 | h0 | h0
      · omega
      · exact absurd h0 h3
      · exact List.mem_append.1 h0
  · rw [Nat.add_zero, Nat.add_zero, e3, e4, eH]

/-! ## (a) `n`-free partition certificates (symbolic `n`) -/

/-- An `n`-free certificate: `n`-free blocks, pairwise disjoint, entries at most `B`, with counts
`(t, q, h)`, partitioning the set listed by `Tl`. Decidable; proved by `decide +kernel`. -/
abbrev FreeOK (B : ℕ) (Tl : List ℕ) (t q h : ℕ) (ps : List Piece) : Prop :=
  (∀ p ∈ ps, p.okFree = true) ∧ (flat ps).Nodup ∧ c3 ps = t ∧ c4 ps = q ∧ cH ps = h ∧
    (∀ x ∈ flat ps, x ≤ B ∧ x ∈ Tl) ∧ (∀ x ∈ Tl, x ∈ flat ps)

/-- **(a) Partition soundness.** For every `n > 2B`, `⟨T⟩_n` has a `(3^{tn}, 4^{qn}, n^h)`
decomposition. -/
theorem plain_of_free {n : ℕ} [NeZero n] {T : Finset ℕ} {Tl : List ℕ} {B t q h : ℕ}
    {ps : List Piece} (hT : ∀ x, x ∈ T ↔ x ∈ Tl) (hr : FreeOK B Tl t q h ps) (hn : 2 * B < n) :
    Plain n T (shape n t q h) := by
  obtain ⟨hf, hnd, e3, e4, eH, hin, hcov⟩ := hr
  have hok : ∀ p ∈ ps, p.ok n = true := fun p hp =>
    p.ok_of_free (hf p hp) (fun x hx => by
      have := (hin x (mem_flat.2 ⟨p, hp, hx⟩)).1; omega)
  refine ((plain_of_list ps hok hnd).congr ?_).perm (perm_of_eq (by rw [e3, e4, eH]))
  ext x
  rw [List.mem_toFinset, hT]
  exact ⟨fun hx => (hin x hx).2, hcov x⟩

/-- `Icc a b` as a list, for stating `Tl` (`hT` by `Finset.Icc_eq_range'`-style rewriting). -/
theorem mem_Icc_range' (a b x : ℕ) : x ∈ Finset.Icc a b ↔ x ∈ List.range' a (b + 1 - a) := by
  rw [Finset.mem_Icc, List.mem_range'_1]
  omega

/-! ## Example: V Case A1, `π_1` on `S_1 = {5, …, 11}`, both readings of `Q = {7, 8, 9, 10}` -/

example {n : ℕ} [NeZero n] (hn : 22 < n) : Plain n (Finset.Icc 5 11) (shape n 1 1 0) :=
  plain_of_free (Tl := List.range' 5 7) (B := 11)
    (ps := [.tri 5 6 11, .quad 7 8 9 10]) (fun x => mem_Icc_range' 5 11 x) (by decide +kernel) hn

example {n : ℕ} [NeZero n] (hn : 22 < n) : Plain n (Finset.Icc 5 11) (shape n 1 0 4) :=
  plain_of_free (Tl := List.range' 5 7) (B := 11)
    (ps := [.tri 5 6 11, .quadH 7 8 9 10]) (fun x => mem_Icc_range' 5 11 x) (by decide +kernel) hn

end KS34
end Alspach
