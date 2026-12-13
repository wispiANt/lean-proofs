module

public import Alspach.Basic

@[expose] public section

/-!
# Circulant graphs `⟨S⟩_n` on `ZMod n`

`circulant n S` has the edges `{x, x + s}` for `x : ZMod n` and `s ∈ S` (loops dropped).
Natural-number shifts are reduced modulo `n`; zero residues give no edges and opposite residues
give the same undirected edges.

Allowed differences versus the canonical half-range. In arXiv:1204.3709 (paper V), §2, `⟨S⟩_n`
uses nonzero residues with at most one of each pair of distinct opposites, so for `n = 7` the
paper may write `S = {5}`, the same graph as `{2}`. `S ⊆ {1, ..., ⌊n/2⌋}` is a canonical choice
of representatives, not a restriction on `circulant`: it also accepts `{2, 5, 7}` for `n = 7`
and gives that same graph (the opposite aliases collapse, the zero residue is dropped). The
definition and `mk_mem_circulant`, `circulant_union` take any `S`. The
counting and disjointness lemmas assume canonical representatives: `diff_unique` and
`disjoint_circulant` ask `1 ≤ s ∧ 2s ≤ n`, `card_circulant_singleton` and `card_circulant` ask
`1 ≤ s ∧ 2s < n` (excluding `n/2`, which gives a matching of `n/2` edges). Outside these
bounds, raw disjointness or cardinality of `S` need not be disjointness or edge count of the
graphs (`{2}` and `{5}` are disjoint but give the same graph for `n = 7`). Before applying
them to a paper's `S`, replace each difference by its representative in `[1, ⌊n/2⌋]`.

* `mk_mem_circulant`: `{x, y}` is an edge iff `x ≠ y` and `y = x + s` or `x = y + s`, `s ∈ S`;
* `circulant_union`;
* `disjoint_circulant`: disjoint difference sets in `[1, n/2]` give edge-disjoint circulants;
* `completeEdges_eq_circulant`: `K_n = ⟨{1, ..., ⌊n/2⌋}⟩_n`;
* `card_circulant`: `|⟨S⟩_n| = n |S|` when every `s ∈ S` has `1 ≤ s` and `2s < n`.
-/

namespace Alspach

open Finset

variable {n : ℕ} [NeZero n]

/-- The circulant graph `⟨S⟩_n`: edges `{x, x + s}`, `x ∈ ZMod n`, `s ∈ S`, without loops. -/
def circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : Finset (Sym2 (ZMod n)) :=
  ((Finset.univ ×ˢ S).image (fun p : ZMod n × ℕ => s(p.1, p.1 + (p.2 : ZMod n)))).filter
    (fun e => ¬ e.IsDiag)

theorem mem_circulant {S : Finset ℕ} {e : Sym2 (ZMod n)} :
    e ∈ circulant n S ↔ ¬ e.IsDiag ∧ ∃ x : ZMod n, ∃ s ∈ S, s(x, x + (s : ZMod n)) = e := by
  unfold circulant
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, s⟩, hp, rfl⟩, hd⟩
    exact ⟨hd, x, s, (Finset.mem_product.1 hp).2, rfl⟩
  · rintro ⟨hd, x, s, hs, rfl⟩
    exact ⟨⟨(x, s), Finset.mem_product.2 ⟨Finset.mem_univ _, hs⟩, rfl⟩, hd⟩

theorem mk_mem_circulant {S : Finset ℕ} {x y : ZMod n} :
    s(x, y) ∈ circulant n S ↔ x ≠ y ∧ ∃ s ∈ S, y = x + s ∨ x = y + s := by
  rw [mem_circulant, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨hne, z, s, hs, he⟩
    refine ⟨hne, s, hs, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [← h1, ← h2]
    · right; rw [← h1, ← h2]
  · rintro ⟨hne, s, hs, h | h⟩
    · exact ⟨hne, x, s, hs, by rw [h]⟩
    · exact ⟨hne, y, s, hs, by rw [h, Sym2.eq_swap]⟩

theorem circulant_union (S T : Finset ℕ) :
    circulant n (S ∪ T) = circulant n S ∪ circulant n T := by
  ext e
  simp only [Finset.mem_union, mem_circulant]
  constructor
  · rintro ⟨hd, x, s, hs | hs, he⟩
    · exact Or.inl ⟨hd, x, s, hs, he⟩
    · exact Or.inr ⟨hd, x, s, hs, he⟩
  · rintro (⟨hd, x, s, hs, he⟩ | ⟨hd, x, s, hs, he⟩)
    · exact ⟨hd, x, s, Or.inl hs, he⟩
    · exact ⟨hd, x, s, Or.inr hs, he⟩

@[simp] theorem circulant_empty : circulant n ∅ = ∅ := by
  ext e
  simp [mem_circulant]

theorem eq_of_natCast_eq {s t : ℕ} (hs : s < n) (ht : t < n) (h : (s : ZMod n) = t) :
    s = t := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h

/-- An edge of a circulant determines its difference in `[1, n/2]`. -/
theorem diff_unique {s t : ℕ} (hs : 1 ≤ s ∧ 2 * s ≤ n) (ht : 1 ≤ t ∧ 2 * t ≤ n)
    {x y : ZMod n} (h : s(x, x + (s : ZMod n)) = s(y, y + (t : ZMod n))) : s = t := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    exact eq_of_natCast_eq (by omega) (by omega) (add_left_cancel h2)
  · have h3 : ((s + t : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      linear_combination h2 - h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at h3
    have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
    omega

theorem disjoint_circulant {S T : Finset ℕ} (hST : Disjoint S T)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) :
    Disjoint (circulant n S) (circulant n T) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨_, x, s, hs, rfl⟩ := mem_circulant.1 he
  obtain ⟨_, y, t, ht, h⟩ := mem_circulant.1 he'
  have hst := diff_unique (hS s hs) (hT t ht) h.symm
  subst hst
  exact Finset.disjoint_left.1 hST hs ht

/-- `K_n = ⟨{1, ..., ⌊n/2⌋}⟩_n`. -/
theorem completeEdges_eq_circulant :
    completeEdges (ZMod n) = circulant n (Finset.Icc 1 (n / 2)) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_completeEdges, mk_mem_circulant, Sym2.mk_isDiag_iff]
    constructor
    · intro hne
      refine ⟨hne, ?_⟩
      have hdlt : (y - x).val < n := ZMod.val_lt _
      have hd0 : (y - x).val ≠ 0 := by
        intro h0
        rw [ZMod.val_eq_zero, sub_eq_zero] at h0
        exact hne h0.symm
      by_cases h : 2 * (y - x).val ≤ n
      · refine ⟨(y - x).val, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Or.inl ?_⟩
        rw [ZMod.natCast_zmod_val]
        ring
      · refine ⟨n - (y - x).val, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Or.inr ?_⟩
        rw [Nat.cast_sub hdlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring
    · exact fun h => h.1

theorem card_circulant_singleton {s : ℕ} (h1 : 1 ≤ s) (hlt : 2 * s < n) :
    (circulant n {s}).card = n := by
  have heq : circulant n {s} =
      Finset.univ.image (fun x : ZMod n => s(x, x + (s : ZMod n))) := by
    ext e
    rw [mem_circulant, Finset.mem_image]
    constructor
    · rintro ⟨_, x, t, ht, rfl⟩
      rw [Finset.mem_singleton] at ht
      subst ht
      exact ⟨x, Finset.mem_univ _, rfl⟩
    · rintro ⟨x, _, rfl⟩
      refine ⟨?_, x, s, Finset.mem_singleton_self _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      intro h
      have h0 : ((s : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        push_cast
        linear_combination -h
      rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt (show s < n by omega)] at h0
      omega
  rw [heq, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro x y hxy
  rcases Sym2.eq_iff.1 hxy with ⟨h, _⟩ | ⟨ha, hb⟩
  · exact h
  · exfalso
    have h0 : ((2 * s : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      linear_combination hb - ha
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h0
    omega

/-- `|⟨S⟩_n| = n |S|` when every difference `s` has `1 ≤ s` and `2s < n`. -/
theorem card_circulant {S : Finset ℕ} (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s < n) :
    (circulant n S).card = n * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha' := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ s ∈ S, 1 ≤ s ∧ 2 * s < n := fun s hs => hS s (Finset.mem_insert_of_mem hs)
    have hdisj : Disjoint (circulant n {a}) (circulant n S) := by
      refine disjoint_circulant (Finset.disjoint_singleton_left.2 ha) ?_ ?_
      · intro s hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact ⟨ha'.1, by omega⟩
      · intro t ht
        have := hS' t ht
        exact ⟨this.1, by omega⟩
    rw [Finset.insert_eq, circulant_union, Finset.card_union_of_disjoint hdisj,
      card_circulant_singleton ha'.1 ha'.2, ih hS',
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 ha), Finset.card_singleton]
    ring

end Alspach
