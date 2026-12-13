module

public import Alspach.Gap
public import Alspach.BM31
public import Alspach.Difference

@[expose] public section

/-!
# H4: 4-cycle difference quadruples and (4^{qn}, n^h)-decompositions of tail circulants

V = Bryant, Horsley, Pettersson, arXiv:1204.3709, §7.2, the three preliminary lemmas of the proof
of Lemma 11 (TeX labels `4cycledifftrips`, `hamsand4snogap`, `hamsand4swithgap`):

* V Lemma 92 (`quads_Icc`, `quads_formB`, `quads_top`): if `S ⊆ {1, ..., ⌊(n-1)/2⌋}` is `{x+1, ..., x+4q}`, or
  `{x} ∪ {x+2, ..., x+4q-1} ∪ {x+4q+1}`, or (`n` odd) `{(n-1)/2-4q} ∪ {(n-1)/2-4q+2, ..., (n-1)/2}`,
  then `⟨S⟩_n` has a `(4^{qn})`-decomposition. (For the last two forms V tacitly has `q ≥ 1`:
  with `q = 0` those sets are nonempty, so we assume `1 ≤ q` there.)
* `lemma93` (V Lemma 93): `1 ≤ 4q + h ≤ ⌊(n-1)/2⌋` gives a `(4^{qn}, n^h)`-decomposition of
  `⟨{⌊(n-1)/2⌋ - h - 4q + 1, ..., ⌊n/2⌋}⟩_n`.
* `lemma94` (V Lemma 94): `1 ≤ 4q + h ≤ ⌊(n-3)/2⌋`, `n` odd when `h = 0`,
  `n ≡ 1, 2, 5, 6, 7, 10, 11 (mod 12)` when `h = 1`, gives a `(4^{qn}, n^h)`-decomposition of
  `⟨{⌊(n-1)/2⌋ - h - 4q} ∪ {⌊(n-1)/2⌋ - h - 4q + 2, ..., ⌊n/2⌋}⟩_n`.

Form KS34 calls (`Quads`, `Mixed`): V's `(M)`-decomposition of a graph with odd degrees contains a
perfect matching (V §2). So `Mixed n S q h` gives a set of edges `F ⊆ ⟨S⟩_n` that is empty for odd
`n` and a perfect matching of `K_n` for even `n` (`C5R.IsPM`, as in `Gap.gap_even`), and a cycle
decomposition of `⟨S⟩_n - F` whose length list is exactly `4` repeated `qn` times followed by `n`
repeated `h` times.

Proofs as in V: each difference quadruple `{a, b, c, d}` (`a + d = b + c`, or `a + n = b + c + d`)
gives a base 4-cycle whose `n` translates decompose `⟨{a,b,c,d}⟩_n` (`isDecomp_orbit`);
Lemma 10 is `BM31.bm31_circ`; Lemmas 90 and 91 are `Gap.gap_odd` and `Gap.gap_even`.
-/

namespace Alspach
namespace H4

open Finset

variable {n : ℕ} [NeZero n]

/-! ## Output shapes -/

/-- `⟨S⟩_n` has a `(4^{qn})`-decomposition: `q n` cycles of length 4. -/
abbrev Quads (n : ℕ) [NeZero n] (S : Finset ℕ) (q : ℕ) : Prop :=
  ∃ cs : List (List (ZMod n)), IsDecomp (circulant n S) cs ∧
    cs.map List.length = List.replicate (q * n) 4

/-- `⟨T⟩_n` is `h` Hamilton cycles plus, for even `n`, a perfect matching `F`. -/
abbrev HamPM (n : ℕ) [NeZero n] (T : Finset ℕ) (h : ℕ) : Prop :=
  ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
    F ⊆ circulant n T ∧ (n % 2 = 1 → F = ∅) ∧ (n % 2 = 0 → C5R.IsPM F) ∧
    IsDecomp (circulant n T \ F) cs ∧ cs.map List.length = List.replicate h n

/-- V's `(4^{qn}, n^h)`-decomposition of `⟨S⟩_n` (with a perfect matching `F` when `n` is even). -/
abbrev Mixed (n : ℕ) [NeZero n] (S : Finset ℕ) (q h : ℕ) : Prop :=
  ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
    F ⊆ circulant n S ∧ (n % 2 = 1 → F = ∅) ∧ (n % 2 = 0 → C5R.IsPM F) ∧
    IsDecomp (circulant n S \ F) cs ∧
    cs.map List.length = List.replicate (q * n) 4 ++ List.replicate h n

/-! ## Gluing -/

theorem quads_empty : Quads n ∅ 0 :=
  ⟨[], by rw [circulant_empty]; exact isDecomp_nil, by simp⟩

theorem quads_of_empty {S : Finset ℕ} (h : ∀ s, s ∉ S) : Quads n S 0 := by
  rw [Finset.eq_empty_iff_forall_notMem.2 h]
  exact quads_empty

theorem quads_union {S T : Finset ℕ} {p q : ℕ} (h1 : Quads n S p) (h2 : Quads n T q)
    (hST : Disjoint S T) (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) :
    Quads n (S ∪ T) (p + q) := by
  obtain ⟨cs, hc, hl⟩ := h1
  obtain ⟨ds, hd, hl'⟩ := h2
  refine ⟨cs ++ ds, Gap.glue hc hd hST hS hT, ?_⟩
  rw [List.map_append, hl, hl', add_mul, List.replicate_add]

theorem quads_union' {S T U : Finset ℕ} {p q r : ℕ} (h1 : Quads n S p) (h2 : Quads n T q)
    (hU : ∀ s, s ∈ U ↔ s ∈ S ∨ s ∈ T) (hST : ∀ s ∈ S, s ∉ T)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) (hr : r = p + q) :
    Quads n U r := by
  have hUe : U = S ∪ T := by ext s; rw [hU, Finset.mem_union]
  subst hUe hr
  exact quads_union h1 h2 (Finset.disjoint_left.2 hST) hS hT

/-- Decompositions of `⟨A⟩_n` and of `⟨B⟩_n - F` give one of `⟨A ∪ B⟩_n - F`. -/
theorem combine {A B : Finset ℕ} {F : Finset (Sym2 (ZMod n))} {ds cs : List (List (ZMod n))}
    (hA : ∀ s ∈ A, 1 ≤ s ∧ 2 * s ≤ n) (hB : ∀ s ∈ B, 1 ≤ s ∧ 2 * s ≤ n) (hAB : Disjoint A B)
    (hF : F ⊆ circulant n B) (h1 : IsDecomp (circulant n A) ds)
    (h2 : IsDecomp (circulant n B \ F) cs) :
    F ⊆ circulant n (A ∪ B) ∧ IsDecomp (circulant n (A ∪ B) \ F) (ds ++ cs) := by
  have hd := disjoint_circulant hAB hA hB
  rw [circulant_union]
  refine ⟨hF.trans Finset.subset_union_right, ?_⟩
  have hset : (circulant n A ∪ circulant n B) \ F = circulant n A ∪ (circulant n B \ F) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hn⟩
    · rintro (h | ⟨h, hn⟩)
      · exact ⟨Or.inl h, fun hf => Finset.disjoint_left.1 hd h (hF hf)⟩
      · exact ⟨Or.inr h, hn⟩
  rw [hset]
  exact h1.append h2 (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)

theorem mixed_union' {A B U : Finset ℕ} {q h : ℕ} (hq : Quads n A q) (hh : HamPM n B h)
    (hU : ∀ s, s ∈ U ↔ s ∈ A ∨ s ∈ B) (hAB : ∀ s ∈ A, s ∉ B)
    (hA : ∀ s ∈ A, 1 ≤ s ∧ 2 * s ≤ n) (hB : ∀ s ∈ B, 1 ≤ s ∧ 2 * s ≤ n) :
    Mixed n U q h := by
  have hUe : U = A ∪ B := by ext s; rw [hU, Finset.mem_union]
  subst hUe
  obtain ⟨ds, hd, hl⟩ := hq
  obtain ⟨F, cs, hF, ho, he, hc, hl'⟩ := hh
  obtain ⟨hF', hdec⟩ := combine hA hB (Finset.disjoint_left.2 hAB) hF hd hc
  exact ⟨F, ds ++ cs, hF', ho, he, hdec, by rw [List.map_append, hl, hl']⟩

/-! ## One difference quadruple: `n` translates of a base 4-cycle -/

theorem ne_cast {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) :=
  fun h => hab (eq_of_natCast_eq ha hb h)

theorem nodup4 {w x y z : ℕ} (hw : w < n) (hx : x < n) (hy : y < n) (hz : z < n)
    (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z) (h4 : x ≠ y) (h5 : x ≠ z) (h6 : y ≠ z) :
    [((w : ℕ) : ZMod n), ((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n), ((z : ℕ) : ZMod n)].Nodup := by
  have c1 := ne_cast hw hx h1
  have c2 := ne_cast hw hy h2
  have c3 := ne_cast hw hz h3
  have c4 := ne_cast hx hy h4
  have c5 := ne_cast hx hz h5
  have c6 := ne_cast hy hz h6
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
    List.nodup_singleton _⟩⟩⟩
  · intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    exacts [c1 hm, c2 hm, c3 hm]
  · intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    exacts [c4 hm, c5 hm]
  · intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    exact c6 hm

theorem cov_of {a b : ZMod n} {d : ℕ} {L : List (Sym2 (ZMod n))} (hL : s(a, b) ∈ L)
    (h : b = a + (d : ZMod n) ∨ a = b + (d : ZMod n)) :
    ∃ y : ZMod n, s(y, y + (d : ZMod n)) ∈ L := by
  rcases h with h | h
  · exact ⟨a, by rw [← h]; exact hL⟩
  · exact ⟨b, by rw [← h, Sym2.eq_swap]; exact hL⟩

/-- A base 4-cycle `(a, b, c, d)` whose four edges have the four differences of `S`. -/
theorem quad_core {S : Finset ℕ} (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s < n) (hcard : S.card = 4)
    {a b c d : ZMod n} (hnd : [a, b, c, d].Nodup) {d1 d2 d3 d4 : ℕ}
    (hmem : ∀ s ∈ S, s = d1 ∨ s = d2 ∨ s = d3 ∨ s = d4)
    (m1 : d1 ∈ S) (m2 : d2 ∈ S) (m3 : d3 ∈ S) (m4 : d4 ∈ S)
    (e1 : b = a + (d1 : ZMod n) ∨ a = b + (d1 : ZMod n))
    (e2 : c = b + (d2 : ZMod n) ∨ b = c + (d2 : ZMod n))
    (e3 : d = c + (d3 : ZMod n) ∨ c = d + (d3 : ZMod n))
    (e4 : a = d + (d4 : ZMod n) ∨ d = a + (d4 : ZMod n)) :
    Quads n S 1 := by
  have hce : cycleEdges [a, b, c, d] = [s(a, b), s(b, c), s(c, d), s(d, a)] := rfl
  have nab : a ≠ b := by rintro rfl; simp at hnd
  have nbc : b ≠ c := by rintro rfl; simp at hnd
  have ncd : c ≠ d := by rintro rfl; simp at hnd
  have nda : d ≠ a := by rintro rfl; simp at hnd
  have edge : ∀ {u v : ZMod n} {k : ℕ}, u ≠ v → k ∈ S →
      (v = u + (k : ZMod n) ∨ u = v + (k : ZMod n)) → s(u, v) ∈ circulant n S :=
    fun hne hk he => mk_mem_circulant.2 ⟨hne, _, hk, he⟩
  have hin : ∀ e ∈ cycleEdges [a, b, c, d], e ∈ circulant n S := by
    rw [hce]
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact edge nab m1 e1
    · exact edge nbc m2 e2
    · exact edge ncd m3 e3
    · exact edge nda m4 e4
  have hcov : ∀ s ∈ S, ∃ y : ZMod n, s(y, y + (s : ZMod n)) ∈ cycleEdges [a, b, c, d] := by
    intro s hs
    rw [hce]
    rcases hmem s hs with rfl | rfl | rfl | rfl
    · exact cov_of (by simp) e1
    · exact cov_of (by simp) e2
    · exact cov_of (by simp) e3
    · exact cov_of (by simp) e4
  refine ⟨orbit [a, b, c, d], isDecomp_orbit ⟨hnd, by simp⟩ hS (by simp [hcard]) hin hcov, ?_⟩
  rw [map_length_orbit]
  simp

theorem card4 {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
    Finset.card_singleton]

/-- A difference quadruple `a + d = b + c`: base cycle `(0, a, a + d, c)`. -/
theorem quad_sum {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : 2 * d < n) (hsum : a + d = b + c) : Quads n {a, b, c, d} 1 := by
  refine quad_core (d1 := a) (d2 := d) (d3 := b) (d4 := c) ?_ (card4 hab hbc hcd)
    (nodup4 (w := 0) (x := a) (y := a + d) (z := c) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    ?_ (by simp) (by simp) (by simp) (by simp)
    (Or.inl (by simp)) (Or.inl (Nat.cast_add a d))
    (Or.inr (by rw [hsum, Nat.cast_add, add_comm])) (Or.inr (by simp))
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega

/-- A modulo `n` difference quadruple `a + n = b + c + d`: base cycle `(0, b, b + c, a)`. -/
theorem quad_wrap {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : 2 * d < n) (hsum : a + n = b + c + d) : Quads n {a, b, c, d} 1 := by
  have h3 : ((a : ℕ) : ZMod n) = ((b + c : ℕ) : ZMod n) + ((d : ℕ) : ZMod n) := by
    have h' : ((a + n : ℕ) : ZMod n) = ((b + c + d : ℕ) : ZMod n) := by rw [hsum]
    rw [Nat.cast_add a n, ZMod.natCast_self, add_zero, Nat.cast_add (b + c) d] at h'
    exact h'
  refine quad_core (d1 := b) (d2 := c) (d3 := d) (d4 := a) ?_ (card4 hab hbc hcd)
    (nodup4 (w := 0) (x := b) (y := b + c) (z := a) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    ?_ (by simp) (by simp) (by simp) (by simp)
    (Or.inl (by simp)) (Or.inl (Nat.cast_add b c)) (Or.inl h3) (Or.inr (by simp))
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega

/-! ## V Lemma 92 -/

/-- First form: `{x+1, ..., x+4q}`, quadruples `{y, y+1, y+2, y+3}`. -/
theorem quads_Icc (x : ℕ) : ∀ q : ℕ, 2 * (x + 4 * q) < n → Quads n (Icc (x + 1) (x + 4 * q)) q
  | 0, _ => quads_of_empty (fun s hs => by simp only [Finset.mem_Icc] at hs; omega)
  | q + 1, hq => by
    have ih := quads_Icc x q (by omega)
    have hb := quad_sum (n := n) (a := x + 4 * q + 1) (b := x + 4 * q + 2) (c := x + 4 * q + 3)
      (d := x + 4 * q + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine quads_union' ih hb (fun s => ?_) (fun s h1 h2 => ?_) (fun s hs => ?_) (fun s hs => ?_)
      rfl
    · simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro hx <;> omega
    · simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    · simp only [Finset.mem_Icc] at hs
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega

/-- `{x} ∪ {x+2, ..., x+4q-1} ∪ {x+4q+1}` (empty for `q = 0`). -/
def formB (x q : ℕ) : Finset ℕ :=
  (Icc x (x + 4 * q + 1)).filter (fun s => s ≠ x + 1 ∧ s ≠ x + 4 * q)

/-- Second form: quadruples `{y, y+2, y+3, y+5}`, `y = x, x+4, ...`. -/
theorem quads_formB : ∀ (q x : ℕ), 1 ≤ x → 2 * (x + 4 * q + 1) < n → Quads n (formB x q) q
  | 0, x, _, _ => quads_of_empty (fun s hs => by
      simp only [formB, Finset.mem_filter, Finset.mem_Icc] at hs; omega)
  | q + 1, x, hx, hq => by
    have ih := quads_formB q (x + 4) (by omega) (by omega)
    have hb := quad_sum (n := n) (a := x) (b := x + 2) (c := x + 3) (d := x + 5)
      hx (by omega) (by omega) (by omega) (by omega) (by omega)
    refine quads_union' hb ih (fun s => ?_) (fun s h1 h2 => ?_) (fun s hs => ?_) (fun s hs => ?_)
      (by omega)
    · simp only [formB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      constructor <;> intro hx <;> omega
    · simp only [formB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    · simp only [formB, Finset.mem_filter, Finset.mem_Icc] at hs
      omega

/-- Third form (`n` odd): `{m-4q} ∪ {m-4q+2, ..., m}`, `m = (n-1)/2`: `q - 1` quadruples of the
second form and the modulo `n` quadruple `{m-4, m-2, m-1, m}`. -/
theorem quads_top (hn : n % 2 = 1) {q : ℕ} (hq : 1 ≤ q) (hle : 4 * q + 1 ≤ (n - 1) / 2) :
    Quads n (insert ((n - 1) / 2 - 4 * q) (Icc ((n - 1) / 2 - 4 * q + 2) ((n - 1) / 2))) q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hB := quads_formB (n := n) p ((n - 1) / 2 - 4 * (p + 1)) (by omega) (by omega)
  have hW := quad_wrap (n := n) (a := (n - 1) / 2 - 4) (b := (n - 1) / 2 - 2)
    (c := (n - 1) / 2 - 1) (d := (n - 1) / 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine quads_union' hB hW (fun s => ?_) (fun s h1 h2 => ?_) (fun s hs => ?_) (fun s hs => ?_)
    rfl
  · simp only [formB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> intro hx <;> omega
  · simp only [formB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    omega
  · simp only [formB, Finset.mem_filter, Finset.mem_Icc] at hs
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega

/-! ## The Hamilton parts: Lemma 10 (BM31) and Lemmas 90, 91 (GAP) -/

theorem decomp_sdiff_leave {E : Finset (Sym2 (ZMod n))} {cs : List (List (ZMod n))}
    (hP : IsPacking E cs) : IsDecomp (E \ leave E cs) cs := by
  refine ⟨⟨hP.isCycle, hP.nodup, fun e he => Finset.mem_sdiff.2
    ⟨hP.subset e he, fun hl => (mem_leave.1 hl).2 he⟩⟩, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
  by_contra hn
  exact h2 (mem_leave.2 ⟨h1, hn⟩)

theorem pm_of_unique {L E : Finset (Sym2 (ZMod n))} (hLE : L ⊆ E) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hu : ∀ v, ∃! w, s(v, w) ∈ L) : C5R.IsPM L := by
  refine ⟨fun e he => hE e (hLE he), fun v => ?_⟩
  obtain ⟨w, hw, huniq⟩ := hu v
  refine ⟨s(v, w), ⟨hw, Sym2.mem_mk_left _ _⟩, ?_⟩
  rintro e ⟨he, hv⟩
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
  rw [huniq u he]

/-- V Lemma 10 (`BM31.bm31_circ`) in the `HamPM` shape. -/
theorem hamPM_bm {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ (n - 1) / 2) :
    HamPM n (Icc ((n - 1) / 2 + 1 - h) (n / 2)) h := by
  obtain ⟨cs, hP, hl, hlen, hodd, heven⟩ := BM31.bm31_circ (n := n) h1 hh
  refine ⟨leave _ cs, cs, leave_subset, hodd,
    fun he => pm_of_unique leave_subset (fun e he' => (mem_circulant.1 he').1) (heven he),
    decomp_sdiff_leave hP, ?_⟩
  refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, hl], fun b hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact hlen c hc

/-- `h = 0`: `⟨{⌊(n-1)/2⌋+1, ..., ⌊n/2⌋}⟩_n` is empty (`n` odd) or the matching `⟨{n/2}⟩_n`. -/
theorem hamPM_zero : HamPM n (Icc ((n - 1) / 2 + 1) (n / 2)) 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · obtain ⟨k, hk⟩ : ∃ k, n = k * 2 := ⟨n / 2, by omega⟩
    subst hk
    have hk0 := NeZero.ne (k * 2)
    haveI : NeZero k := ⟨by omega⟩
    have hI : Icc ((k * 2 - 1) / 2 + 1) (k * 2 / 2) = {k} := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hI]
    refine ⟨circulant (k * 2) {k}, [], Finset.Subset.refl _, fun h => absurd h (by omega),
      fun _ => C5R.isPM_half, ?_, rfl⟩
    rw [Finset.sdiff_self]
    exact isDecomp_nil
  · have hI : Icc ((n - 1) / 2 + 1) (n / 2) = ∅ := Finset.eq_empty_iff_forall_notMem.2
      (fun s hs => by simp only [Finset.mem_Icc] at hs; omega)
    rw [hI]
    exact ⟨∅, [], Finset.empty_subset _, fun _ => rfl, fun h => absurd h (by omega),
      by rw [circulant_empty, Finset.sdiff_empty]; exact isDecomp_nil, rfl⟩

theorem hamPM_empty (hn : n % 2 = 1) : HamPM n ∅ 0 :=
  ⟨∅, [], Finset.empty_subset _, fun _ => rfl, fun h => absurd h (by omega),
    by rw [circulant_empty, Finset.sdiff_empty]; exact isDecomp_nil, rfl⟩

/-- V Lemmas 90 (`n` odd) and 91 (`n` even) in the `HamPM` shape, with `m = ⌊(n-1)/2⌋`:
`⟨{m - h} ∪ {m - h + 2, ..., ⌊n/2⌋}⟩_n`. -/
theorem hamPM_gap {h : ℕ} (h1 : 1 ≤ h) (hle : h ≤ (n - 3) / 2)
    (hexc : h = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11) :
    HamPM n (insert ((n - 1) / 2 - h) (Icc ((n - 1) / 2 - h + 2) (n / 2))) h := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hS : insert ((n - 1) / 2 - h) (Icc ((n - 1) / 2 - h + 2) (n / 2)) =
        insert (n / 2 - h - 1) (Icc (n / 2 - h + 1) (n / 2)) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_Icc]
      constructor <;> intro hx <;> omega
    rw [hS]
    obtain ⟨F, cs, hF, hPM, hd, hl⟩ := Gap.gap_even (n := n) hn h1 (by omega)
      (fun ⟨ha, hb⟩ => by have := hexc ha; omega)
    exact ⟨F, cs, hF, fun h => absurd h (by omega), fun _ => hPM, hd, hl⟩
  · rw [show n / 2 = (n - 1) / 2 by omega]
    obtain ⟨cs, hd, hl⟩ := Gap.gap_odd (n := n) hn h1 (by omega)
      (fun ⟨ha, hb⟩ => by have := hexc ha; omega)
    exact ⟨∅, cs, Finset.empty_subset _, fun _ => rfl, fun h => absurd h (by omega),
      by rw [Finset.sdiff_empty]; exact hd, hl⟩

/-! ## V Lemmas 93 and 94 -/

/-- **V Lemma 93** (`hamsand4snogap`). If `1 ≤ 4q + h ≤ ⌊(n-1)/2⌋`, then
`⟨{⌊(n-1)/2⌋ - h - 4q + 1, ..., ⌊n/2⌋}⟩_n` has a `(4^{qn}, n^h)`-decomposition (plus a perfect
matching when `n` is even). -/
theorem lemma93 {h q : ℕ} (_h1 : 1 ≤ 4 * q + h) (hle : 4 * q + h ≤ (n - 1) / 2) :
    Mixed n (Icc ((n - 1) / 2 - h - 4 * q + 1) (n / 2)) q h := by
  have hQ := quads_Icc (n := n) ((n - 1) / 2 - h - 4 * q) q (by omega)
  have hH : HamPM n (Icc ((n - 1) / 2 + 1 - h) (n / 2)) h := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · rw [Nat.sub_zero]
      exact hamPM_zero
    · exact hamPM_bm hh (by omega)
  refine mixed_union' hQ hH (fun s => ?_) (fun s h1 h2 => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · simp only [Finset.mem_Icc]
    constructor <;> intro hx <;> omega
  · simp only [Finset.mem_Icc] at h1 h2
    omega
  · simp only [Finset.mem_Icc] at hs
    omega
  · simp only [Finset.mem_Icc] at hs
    omega

set_option maxHeartbeats 1000000 in
/-- **V Lemma 94** (`hamsand4swithgap`). If `1 ≤ 4q + h ≤ ⌊(n-3)/2⌋`, `n` is odd when `h = 0`,
and `n ≡ 1, 2, 5, 6, 7, 10, 11 (mod 12)` when `h = 1`, then
`⟨{⌊(n-1)/2⌋ - h - 4q} ∪ {⌊(n-1)/2⌋ - h - 4q + 2, ..., ⌊n/2⌋}⟩_n` has a
`(4^{qn}, n^h)`-decomposition (plus a perfect matching when `n` is even). -/
theorem lemma94 {h q : ℕ} (h1 : 1 ≤ 4 * q + h) (hle : 4 * q + h ≤ (n - 3) / 2)
    (h0 : h = 0 → n % 2 = 1)
    (hone : h = 1 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 10 ∨ n % 12 = 11) :
    Mixed n (insert ((n - 1) / 2 - h - 4 * q) (Icc ((n - 1) / 2 - h - 4 * q + 2) (n / 2))) q h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hn := h0 rfl
    have hQ := quads_top (n := n) hn (q := q) (by omega) (by omega)
    refine mixed_union' hQ (hamPM_empty hn) (fun s => ?_) (fun s _ h2 => ?_) (fun s hs => ?_)
      (fun s hs => ?_)
    · simp only [Finset.mem_insert, Finset.mem_Icc, Finset.notMem_empty, or_false]
      constructor <;> intro hx <;> omega
    · simp at h2
    · simp only [Finset.mem_insert, Finset.mem_Icc] at hs
      omega
    · simp at hs
  · have hQ := quads_formB (n := n) q ((n - 1) / 2 - h - 4 * q) (by omega) (by omega)
    have hH := hamPM_gap (n := n) hh (by omega) hone
    refine mixed_union' hQ hH (fun s => ?_) (fun s h1 h2 => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · simp only [formB, Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
      constructor <;> intro hx <;> omega
    · simp only [formB, Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc] at h1 h2
      omega
    · simp only [formB, Finset.mem_filter, Finset.mem_Icc] at hs
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc] at hs
      omega

end H4
end Alspach
