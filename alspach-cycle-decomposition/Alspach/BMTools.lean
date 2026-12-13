module

public import Alspach.BM31

@[expose] public section

/-!
# BMTools: shared tools for Bryant-Maenhaut 2004, Section 3

* `decomp_of_cover`: cycles inside `E` that cover `E` and whose lengths sum to at most `|E|`
  decompose `E` (no edge can be used twice).
* `circ_edge`: an edge of `⟨S⟩_n` as `s(a, b)` with naturals `a, b < n` and `b ≡ a + s`.
* `tri`, `tris`: triangles given by three naturals below `n`.
* `hl_mem`: an edge of the Hamilton cycle `BM31.hl n f`.
-/

namespace Alspach
namespace BMT

open Finset

/-- Cover plus edge count gives a decomposition. -/
theorem decomp_of_cover {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {cs : List (List V)}
    (hc : ∀ c ∈ cs, IsCycleList c) (hsub : ∀ e ∈ edgesOf cs, e ∈ E)
    (hcov : ∀ e ∈ E, e ∈ edgesOf cs) (hlen : (cs.map List.length).sum ≤ E.card) :
    IsDecomp E cs := by
  have hT : (edgesOf cs).toFinset = E := by
    ext e; rw [List.mem_toFinset]; exact ⟨hsub e, hcov e⟩
  have h1 := List.toFinset_card_le (edgesOf cs)
  have h2 : (edgesOf cs).length ≤ (edgesOf cs).toFinset.card := by
    rw [length_edgesOf, hT]; exact hlen
  have h3 : ((edgesOf cs : Multiset (Sym2 V))).toFinset.card =
      Multiset.card (edgesOf cs : Multiset (Sym2 V)) := by
    rw [Multiset.coe_card]; exact le_antisymm h1 h2
  exact ⟨⟨hc, Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h3), hsub⟩, hcov⟩

variable {n : ℕ} [NeZero n]

/-- An edge of `⟨S⟩_n` in natural-number form. -/
theorem circ_edge {S : Finset ℕ} {e : Sym2 (ZMod n)} (he : e ∈ circulant n S)
    (hS : ∀ s ∈ S, s < n) :
    ∃ a b s : ℕ, a < n ∧ b < n ∧ s ∈ S ∧ e = s(((a : ℕ) : ZMod n), ((b : ℕ) : ZMod n)) ∧
      (b = a + s ∨ b + n = a + s) := by
  obtain ⟨_, x, s, hs, rfl⟩ := mem_circulant.1 he
  have hsn := hS s hs
  have hxl := ZMod.val_lt x
  refine ⟨x.val, (x.val + s) % n, s, hxl, Nat.mod_lt _ (NeZero.pos n), hs, ?_, ?_⟩
  · rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  · rcases Nat.lt_or_ge (x.val + s) n with h | h
    · left; rw [Nat.mod_eq_of_lt h]
    · right; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- An edge between naturals `x, y < n` whose difference is `s ∈ S`. -/
theorem edge_d {S : Finset ℕ} {x y s : ℕ} (hs : s ∈ S) (hs1 : 1 ≤ s) (hsn : s < n)
    (hx : x < n) (hy : y < n)
    (h : x = y + s ∨ y = x + s ∨ x + n = y + s ∨ y + n = x + s) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n S :=
  BM31.edge_nat hx hy (by omega) hs h

/-! ## Triangles from naturals -/

/-- The triangle `(a, b, c)` in `ZMod n`. -/
def tri (n : ℕ) (a b c : ℕ) : List (ZMod n) := [(a : ZMod n), (b : ZMod n), (c : ZMod n)]

theorem tri_length (a b c : ℕ) : (tri n a b c).length = 3 := rfl

theorem tri_edges (a b c : ℕ) :
    cycleEdges (tri n a b c) =
      [s(((a : ℕ) : ZMod n), ((b : ℕ) : ZMod n)), s(((b : ℕ) : ZMod n), ((c : ℕ) : ZMod n)),
        s(((c : ℕ) : ZMod n), ((a : ℕ) : ZMod n))] := rfl

theorem tri_cycle {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : IsCycleList (tri n a b c) := by
  refine ⟨?_, by simp [tri]⟩
  have h1 := BM31.natCast_ne (n := n) ha hb hab
  have h2 := BM31.natCast_ne (n := n) ha hc hac
  have h3 := BM31.natCast_ne (n := n) hb hc hbc
  simp [tri, h1, h2, h3]

/-- The triangles of a list of natural triples. -/
def tris (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : List (List (ZMod n)) :=
  L.map (fun t => tri n t.1 t.2.1 t.2.2)

theorem tris_length (L : List (ℕ × ℕ × ℕ)) : (tris n L).length = L.length := by
  simp [tris]

theorem tris_sum (L : List (ℕ × ℕ × ℕ)) :
    ((tris n L).map List.length).sum = 3 * L.length := by
  induction L with
  | nil => simp [tris]
  | cons t L ih =>
    simp only [tris, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, tri_length]; ring

theorem tris_len3 (L : List (ℕ × ℕ × ℕ)) : ∀ c ∈ tris n L, c.length = 3 := by
  intro c hc
  simp only [tris, List.mem_map] at hc
  obtain ⟨t, _, rfl⟩ := hc
  rfl

theorem tris_cycle {L : List (ℕ × ℕ × ℕ)}
    (hL : ∀ t ∈ L, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∀ c ∈ tris n L, IsCycleList c := by
  intro c hc
  simp only [tris, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL t ht
  exact tri_cycle h1 h2 h3 h4 h5 h6

theorem tris_sub {L : List (ℕ × ℕ × ℕ)} {E : Finset (Sym2 (ZMod n))}
    (hL : ∀ t ∈ L, s(((t.1 : ℕ) : ZMod n), ((t.2.1 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.1 : ℕ) : ZMod n), ((t.2.2 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.2 : ℕ) : ZMod n), ((t.1 : ℕ) : ZMod n)) ∈ E) :
    ∀ e ∈ edgesOf (tris n L), e ∈ E := by
  intro e he
  obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
  simp only [tris, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  rw [tri_edges] at he
  obtain ⟨h1, h2, h3⟩ := hL t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem tris_mem {L : List (ℕ × ℕ × ℕ)} {a b c : ℕ} (ht : (a, b, c) ∈ L) :
    s(((a : ℕ) : ZMod n), ((b : ℕ) : ZMod n)) ∈ edgesOf (tris n L) ∧
    s(((b : ℕ) : ZMod n), ((c : ℕ) : ZMod n)) ∈ edgesOf (tris n L) ∧
    s(((c : ℕ) : ZMod n), ((a : ℕ) : ZMod n)) ∈ edgesOf (tris n L) := by
  have hc : tri n a b c ∈ tris n L := by
    simp only [tris, List.mem_map]
    exact ⟨(a, b, c), ht, rfl⟩
  refine ⟨mem_edgesOf.2 ⟨_, hc, ?_⟩, mem_edgesOf.2 ⟨_, hc, ?_⟩, mem_edgesOf.2 ⟨_, hc, ?_⟩⟩ <;>
    rw [tri_edges] <;> simp

/-! ## Edges of a Hamilton cycle `BM31.hl n f` -/

theorem hl_mem {f : ℕ → ℕ} {i x y : ℕ} (hi : i < n) (hx : f i = x)
    (hy : f ((i + 1) % n) = y) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ cycleEdges (BM31.hl n f) := by
  rw [mem_cycleEdges]
  refine ⟨i, by rw [BM31.hl_length]; exact hi, ?_⟩
  subst hx hy
  simp [BM31.hl]

/-- `edgesOf (cs ++ [H])` membership from `H`. -/
theorem mem_last {V : Type*} [DecidableEq V] {cs : List (List V)} {H : List V} {e : Sym2 V}
    (h : e ∈ cycleEdges H) : e ∈ edgesOf (cs ++ [H]) := by
  rw [edgesOf_append, List.mem_append]
  exact Or.inr (by rw [BM31.edgesOf_single]; exact h)

theorem mem_first {V : Type*} [DecidableEq V] {cs ds : List (List V)} {e : Sym2 V}
    (h : e ∈ edgesOf cs) : e ∈ edgesOf (cs ++ ds) := by
  rw [edgesOf_append, List.mem_append]
  exact Or.inl h

end BMT
end Alspach
