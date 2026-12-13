module

public import Alspach.H4

@[expose] public section

/-!
# KS5, part 1: difference quintuples and `(5^{rn}, n^h)` output shapes

V = Bryant, Horsley, Pettersson, arXiv:1204.3709, §7.3 (proof of Lemma 12).

* `Quints n S r`: `⟨S⟩_n` has a `(5^{rn})`-decomposition (`r n` cycles of length 5).
* `Mixed5 n S r h`: V's `(5^{rn}, n^h)`-decomposition of `⟨S⟩_n`, with a perfect matching `F` removed
  when `n` is even (V §2: an `(M)`-decomposition of an odd-degree graph contains a perfect matching),
  exactly as `H4.Mixed` does for 4-cycles.
* `quint_nat`: a base 5-cycle on naturals `v0, ..., v4 < n` whose five edges have five distinct
  differences `d1, ..., d5` (each `2 d < n`) gives, by its `n` translates (`isDecomp_orbit`),
  a `(5^n)`-decomposition of `⟨{d1, ..., d5}⟩_n`. This is V's remark (§2) that a difference
  quintuple `D` gives a `(5^n)`-decomposition of `⟨D⟩_n` for all `n ≥ 2 max(D) + 1`.
* `okL`/`quints_list`: the kernel checker for the appendix tables (Tables 27–31). A table row is a
  list of base cycles `(0, a, b, c, d)` on naturals; `okL M L` checks each is a 5-cycle with all
  vertices `≤ 2M` and differences in `[1, M]`, and that the `5 |L|` differences are distinct.
  It is a statement for every `n > 2M` (V's tables are used for all large `n`).
-/

namespace Alspach
namespace KS5

open Finset

variable {n : ℕ} [NeZero n]

/-! ## Output shapes and gluing -/

/-- `⟨S⟩_n` has a `(5^{rn})`-decomposition: `r n` cycles of length 5. -/
abbrev Quints (n : ℕ) [NeZero n] (S : Finset ℕ) (r : ℕ) : Prop :=
  ∃ cs : List (List (ZMod n)), IsDecomp (circulant n S) cs ∧
    cs.map List.length = List.replicate (r * n) 5

/-- V's `(5^{rn}, n^h)`-decomposition of `⟨S⟩_n` (with a perfect matching `F` when `n` is even). -/
abbrev Mixed5 (n : ℕ) [NeZero n] (S : Finset ℕ) (r h : ℕ) : Prop :=
  ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
    F ⊆ circulant n S ∧ (n % 2 = 1 → F = ∅) ∧ (n % 2 = 0 → C5R.IsPM F) ∧
    IsDecomp (circulant n S \ F) cs ∧
    cs.map List.length = List.replicate (r * n) 5 ++ List.replicate h n

theorem quints_empty : Quints n ∅ 0 :=
  ⟨[], by rw [circulant_empty]; exact isDecomp_nil, by simp⟩

theorem quints_union {S T : Finset ℕ} {p q : ℕ} (h1 : Quints n S p) (h2 : Quints n T q)
    (hST : Disjoint S T) (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) :
    Quints n (S ∪ T) (p + q) := by
  obtain ⟨cs, hc, hl⟩ := h1
  obtain ⟨ds, hd, hl'⟩ := h2
  refine ⟨cs ++ ds, Gap.glue hc hd hST hS hT, ?_⟩
  rw [List.map_append, hl, hl', add_mul, List.replicate_add]

theorem quints_union' {S T U : Finset ℕ} {p q r : ℕ} (h1 : Quints n S p) (h2 : Quints n T q)
    (hU : ∀ s, s ∈ U ↔ s ∈ S ∨ s ∈ T) (hST : ∀ s ∈ S, s ∉ T)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) (hr : r = p + q) :
    Quints n U r := by
  have hUe : U = S ∪ T := by ext s; rw [hU, Finset.mem_union]
  subst hUe hr
  exact quints_union h1 h2 (Finset.disjoint_left.2 hST) hS hT

theorem quints_congr {S T : Finset ℕ} {r : ℕ} (h : Quints n S r) (hST : ∀ s, s ∈ S ↔ s ∈ T) :
    Quints n T r := by
  have : S = T := Finset.ext hST
  exact this ▸ h

/-- `(5^{rn})` on `A` and `h` Hamilton cycles (plus a matching for even `n`) on `B`. -/
theorem mixed5_union' {A B U : Finset ℕ} {r h : ℕ} (hq : Quints n A r) (hh : H4.HamPM n B h)
    (hU : ∀ s, s ∈ U ↔ s ∈ A ∨ s ∈ B) (hAB : ∀ s ∈ A, s ∉ B)
    (hA : ∀ s ∈ A, 1 ≤ s ∧ 2 * s ≤ n) (hB : ∀ s ∈ B, 1 ≤ s ∧ 2 * s ≤ n) :
    Mixed5 n U r h := by
  have hUe : U = A ∪ B := by ext s; rw [hU, Finset.mem_union]
  subst hUe
  obtain ⟨ds, hd, hl⟩ := hq
  obtain ⟨F, cs, hF, ho, he, hc, hl'⟩ := hh
  obtain ⟨hF', hdec⟩ := H4.combine hA hB (Finset.disjoint_left.2 hAB) hF hd hc
  exact ⟨F, ds ++ cs, hF', ho, he, hdec, by rw [List.map_append, hl, hl']⟩

/-- `k` Hamilton cycles on `⟨B⟩_n` and a `HamPM` on `⟨C⟩_n` give a `HamPM` on `⟨B ∪ C⟩_n`. -/
theorem hamPM_union {B C U : Finset ℕ} {k h : ℕ}
    (hb : ∃ cs : List (List (ZMod n)), IsDecomp (circulant n B) cs ∧
      cs.map List.length = List.replicate k n)
    (hc : H4.HamPM n C h) (hU : ∀ s, s ∈ U ↔ s ∈ B ∨ s ∈ C) (hBC : ∀ s ∈ B, s ∉ C)
    (hB : ∀ s ∈ B, 1 ≤ s ∧ 2 * s ≤ n) (hC : ∀ s ∈ C, 1 ≤ s ∧ 2 * s ≤ n) :
    H4.HamPM n U (k + h) := by
  have hUe : U = B ∪ C := by ext s; rw [hU, Finset.mem_union]
  subst hUe
  obtain ⟨ds, hd, hl⟩ := hb
  obtain ⟨F, cs, hF, ho, he, hcs, hl'⟩ := hc
  obtain ⟨hF', hdec⟩ := H4.combine hB hC (Finset.disjoint_left.2 hBC) hF hd hcs
  exact ⟨F, ds ++ cs, hF', ho, he, hdec, by rw [List.map_append, hl, hl', List.replicate_add]⟩

/-- V Theorem 87 (BFM, `Alspach.bfm`) for a coprime pair: `⟨{a, b}⟩_n` is two Hamilton cycles. -/
theorem ham2 {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb2 : 2 * b < n)
    (hg : Nat.gcd (Nat.gcd a b) n = 1) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {a, b}) cs ∧
      cs.map List.length = List.replicate 2 n := by
  obtain ⟨H1, H2, hH, l1, l2⟩ := bfm (n := n) ha (by omega) (by omega) (by omega) hb2 hg
  exact ⟨[H1, H2], hH, by simp [l1, l2, List.replicate_succ]⟩

/-! ## One base 5-cycle -/

/-- `u w` is an edge of difference `k` on `ZMod n`, stated on naturals (with wrap-around). -/
def Adj (n u w k : ℕ) : Prop := w = u + k ∨ u = w + k ∨ w + k = u + n ∨ u + k = w + n

theorem adj_of {u w k : ℕ} (h : w = u + k ∨ u = w + k) : Adj n u w k := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem castE {u w k : ℕ} (he : Adj n u w k) :
    (w : ZMod n) = (u : ZMod n) + (k : ZMod n) ∨ (u : ZMod n) = (w : ZMod n) + (k : ZMod n) := by
  rcases he with h | h | h | h
  · left; rw [h, Nat.cast_add]
  · right; rw [h, Nat.cast_add]
  · right
    have h' := congrArg (Nat.cast : ℕ → ZMod n) h
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at h'
    exact h'.symm
  · left
    have h' := congrArg (Nat.cast : ℕ → ZMod n) h
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at h'
    exact h'.symm

theorem edge_mem {S : Finset ℕ} {u w k : ℕ} (hu : u < n) (hw : w < n) (hne : u ≠ w) (hk : k ∈ S)
    (he : Adj n u w k) : s((u : ZMod n), (w : ZMod n)) ∈ circulant n S :=
  mk_mem_circulant.2 ⟨H4.ne_cast hu hw hne, k, hk, castE he⟩

/-- A base 5-cycle `(v0, ..., v4)` on naturals below `n` whose edges have the five distinct
differences `d1, ..., d5` (edges may wrap around: `Adj`) gives a `(5^n)`-decomposition of
`⟨{d1, ..., d5}⟩_n`. -/
theorem quint_nat {v0 v1 v2 v3 v4 d1 d2 d3 d4 d5 : ℕ}
    (hv : [v0, v1, v2, v3, v4].Nodup) (hlt : ∀ v ∈ [v0, v1, v2, v3, v4], v < n)
    (hd : [d1, d2, d3, d4, d5].Nodup) (hS : ∀ s ∈ [d1, d2, d3, d4, d5], 1 ≤ s ∧ 2 * s < n)
    (e1 : Adj n v0 v1 d1) (e2 : Adj n v1 v2 d2) (e3 : Adj n v2 v3 d3) (e4 : Adj n v3 v4 d4)
    (e5 : Adj n v4 v0 d5) :
    Quints n [d1, d2, d3, d4, d5].toFinset 1 := by
  have l0 := hlt v0 (by simp)
  have l1 := hlt v1 (by simp)
  have l2 := hlt v2 (by simp)
  have l3 := hlt v3 (by simp)
  have l4 := hlt v4 (by simp)
  have n01 : v0 ≠ v1 := by rintro rfl; simp at hv
  have n12 : v1 ≠ v2 := by rintro rfl; simp at hv
  have n23 : v2 ≠ v3 := by rintro rfl; simp at hv
  have n34 : v3 ≠ v4 := by rintro rfl; simp at hv
  have n40 : v4 ≠ v0 := by rintro rfl; simp at hv
  have hcn : ([v0, v1, v2, v3, v4].map (fun x : ℕ => (x : ZMod n))).Nodup := by
    refine List.Nodup.map_on ?_ hv
    intro x hx y hy hxy
    exact eq_of_natCast_eq (hlt x hx) (hlt y hy) hxy
  have hce : cycleEdges ([v0, v1, v2, v3, v4].map (fun x : ℕ => (x : ZMod n))) =
      [s((v0 : ZMod n), (v1 : ZMod n)), s((v1 : ZMod n), (v2 : ZMod n)),
        s((v2 : ZMod n), (v3 : ZMod n)), s((v3 : ZMod n), (v4 : ZMod n)),
        s((v4 : ZMod n), (v0 : ZMod n))] := rfl
  have m : ∀ {k}, k ∈ [d1, d2, d3, d4, d5] → k ∈ [d1, d2, d3, d4, d5].toFinset :=
    fun h => List.mem_toFinset.2 h
  refine ⟨orbit ([v0, v1, v2, v3, v4].map (fun x : ℕ => (x : ZMod n))),
    isDecomp_orbit ⟨hcn, by simp⟩ (fun s hs => hS s (List.mem_toFinset.1 hs))
      (by rw [List.toFinset_card_of_nodup hd]; simp) ?_ ?_, ?_⟩
  · rw [hce]
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact edge_mem l0 l1 n01 (m (by simp)) e1
    · exact edge_mem l1 l2 n12 (m (by simp)) e2
    · exact edge_mem l2 l3 n23 (m (by simp)) e3
    · exact edge_mem l3 l4 n34 (m (by simp)) e4
    · exact edge_mem l4 l0 n40 (m (by simp)) e5
  · intro s hs
    rw [hce]
    have hs' := List.mem_toFinset.1 hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl
    · exact H4.cov_of (by simp) (castE e1)
    · exact H4.cov_of (by simp) (castE e2)
    · exact H4.cov_of (by simp) (castE e3)
    · exact H4.cov_of (by simp) (castE e4)
    · exact H4.cov_of (by simp) (castE e5)
  · rw [map_length_orbit]
    simp

/-! ## The table checker -/

/-- `|u - w|` on naturals. -/
def ad (u w : ℕ) : ℕ := (u - w) + (w - u)

theorem ad_spec (u w : ℕ) : w = u + ad u w ∨ u = w + ad u w := by unfold ad; omega

/-- A table quintuple: the base 5-cycle `(0, a, b, c, d)` on naturals. -/
abbrev Q5 := ℕ × ℕ × ℕ × ℕ

def qverts (q : Q5) : List ℕ := [0, q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- The five edge differences of the base cycle. -/
def qdiffs (q : Q5) : List ℕ :=
  [ad 0 q.1, ad q.1 q.2.1, ad q.2.1 q.2.2.1, ad q.2.2.1 q.2.2.2, ad q.2.2.2 0]

def okQ (M : ℕ) (q : Q5) : Bool :=
  decide (qverts q).Nodup && (qverts q).all (fun v => decide (v ≤ 2 * M)) &&
    (qdiffs q).all (fun d => decide (1 ≤ d ∧ d ≤ M)) && decide (qdiffs q).Nodup

def okL (M : ℕ) (L : List Q5) : Bool := L.all (okQ M) && decide (L.flatMap qdiffs).Nodup

theorem okQ_bound {M : ℕ} {q : Q5} (h : okQ M q = true) : ∀ s ∈ qdiffs q, 1 ≤ s ∧ s ≤ M := by
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2

theorem quint_of_ok {M : ℕ} (hM : 2 * M < n) (q : Q5) (h : okQ M q = true) :
    Quints n (qdiffs q).toFinset 1 := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hv, hb⟩, hdb⟩, hd⟩ := h
  exact quint_nat (v0 := 0) (v1 := a) (v2 := b) (v3 := c) (v4 := d) hv
    (fun v hv' => by have := hb v hv'; omega) hd (fun s hs => by have := hdb s hs; omega)
    (adj_of (ad_spec _ _)) (adj_of (ad_spec _ _)) (adj_of (ad_spec _ _)) (adj_of (ad_spec _ _))
    (adj_of (ad_spec _ _))

/-- Soundness of the table checker: a passing row of `r` base cycles is a `(5^{rn})`-decomposition
of `⟨D⟩_n`, `D` the set of their differences, for every `n > 2M`. -/
theorem quints_list {M : ℕ} (hM : 2 * M < n) : ∀ L : List Q5, okL M L = true →
    Quints n (L.flatMap qdiffs).toFinset L.length
  | [], _ => by simpa using (quints_empty (n := n))
  | q :: L, h => by
    simp only [okL, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hL⟩, hnd⟩ := h
    rw [List.flatMap_cons] at hnd
    have ih := quints_list hM L (by
      simp only [okL, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hL, hnd.of_append_right⟩)
    have hb : ∀ s ∈ L.flatMap qdiffs, 1 ≤ s ∧ s ≤ M := by
      intro s hs
      obtain ⟨q', hq', hs'⟩ := List.mem_flatMap.1 hs
      exact okQ_bound (List.all_eq_true.1 hL q' hq') s hs'
    refine quints_union' (quint_of_ok hM q hq) ih (fun s => ?_) (fun s h1 h2 => ?_)
      (fun s hs => ?_) (fun s hs => ?_) (by simp only [List.length_cons]; omega)
    · rw [List.flatMap_cons, List.toFinset_append, Finset.mem_union]
    · exact List.disjoint_of_nodup_append hnd (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2)
    · have := okQ_bound hq s (List.mem_toFinset.1 hs); omega
    · have := hb s (List.mem_toFinset.1 hs); omega

/-- A table row as used in the case proofs: `okL M L` and the row's differences are `S`. -/
theorem quints_row {M : ℕ} (hM : 2 * M < n) {L : List Q5} {S : Finset ℕ}
    (h : okL M L = true) (hS : (L.flatMap qdiffs).toFinset = S) : Quints n S L.length :=
  hS ▸ quints_list hM L h

/-! ## V's sets `S_r` (§7.3) -/

/-- `{lo, ..., top}`, or with `hk` (the hooked case) `{lo, ..., top - 1} ∪ {top + 1}`. -/
def blk (lo top : ℕ) (hk : Bool) : Finset ℕ :=
  if hk then insert (top + 1) (Icc lo (top - 1)) else Icc lo top

theorem mem_blk {lo top x : ℕ} {hk : Bool} :
    x ∈ blk lo top hk ↔ (hk = true ∧ (x = top + 1 ∨ lo ≤ x ∧ x ≤ top - 1)) ∨
      (hk = false ∧ lo ≤ x ∧ x ≤ top) := by
  unfold blk
  cases hk <;> simp

/-- Case A, `S = {1,2,3,4}`: `S_r = {5, ..., 5r+4}` (`r ≡ 0, 3`), `{5, ..., 5r+3, 5r+5}` (`r ≡ 1, 2`). -/
def SA (r : ℕ) : Finset ℕ := blk 5 (5 * r + 4) (r % 4 == 1 || r % 4 == 2)
/-- Case B, `S = {1,2,3,4,6}`: `S_r = {5} ∪ {7, ..., 5r+5}` (`r ≡ 2, 3`), `{5} ∪ {7, ..., 5r+4, 5r+6}`. -/
def SB (r : ℕ) : Finset ℕ := insert 5 (blk 7 (5 * r + 5) (r % 4 == 0 || r % 4 == 1))
/-- Case C, `S = {1,...,5,7}`: `S_r = {6} ∪ {8, ..., 5r+6}` (`r ≡ 1, 2`), `{6} ∪ {8, ..., 5r+5, 5r+7}`. -/
def SC (r : ℕ) : Finset ℕ := insert 6 (blk 8 (5 * r + 6) (r % 4 == 0 || r % 4 == 3))
/-- Case D, `S = {1,...,7}`: `S_r = {8, ..., 5r+7}` (`r ≡ 0, 1`), `{8, ..., 5r+6, 5r+8}` (`r ≡ 2, 3`). -/
def SD (r : ℕ) : Finset ℕ := blk 8 (5 * r + 7) (r % 4 == 2 || r % 4 == 3)
/-- Case E, `S = {1,...,8}`: `S_r = {9, ..., 5r+8}` (`r ≡ 0, 3`), `{9, ..., 5r+7, 5r+9}` (`r ≡ 1, 2`). -/
def SE (r : ℕ) : Finset ℕ := blk 9 (5 * r + 8) (r % 4 == 1 || r % 4 == 2)

end KS5
end Alspach
