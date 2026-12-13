module

public import Alspach.BMTools

@[expose] public section

/-!
# BMFrame: triangles plus Hamilton cycles by an edge count

Vertices are given as naturals below `2n` (cast into `ZMod n`), so the paper's families can be
written without reducing mod `n`. A list of cycles decomposes `E` when its cycles lie in `E`, no
edge repeats and the lengths add up to `|E|` (`decomp_of_nodup`). No-repeat is checked forward only:
* triangles pairwise share no edge (`tdisj`, a statement about naturals for `omega`),
* no Hamilton edge `(v i, v (i+1))` is a triangle edge,
* two Hamilton cycles share no edge.
-/

namespace Alspach
namespace BMF

open Finset BMT

/-- `x ≡ y (mod n)` for `x, y < 2n`, written out for `omega`. -/
def cg (n x y : ℕ) : Prop := x = y ∨ x = y + n ∨ y = x + n

/-- The unordered pairs `{x, y}` and `{p, q}` are different mod `n`. -/
def nd (n x y p q : ℕ) : Prop := ¬ ((cg n x p ∧ cg n y q) ∨ (cg n x q ∧ cg n y p))

/-- Decomposition from no repeated edge plus an edge count. -/
theorem decomp_of_nodup {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {cs : List (List V)}
    (hc : ∀ c ∈ cs, IsCycleList c) (hsub : ∀ e ∈ edgesOf cs, e ∈ E)
    (hnd : (edgesOf cs).Nodup) (hlen : E.card ≤ (cs.map List.length).sum) :
    IsDecomp E cs := by
  have hF : (edgesOf cs).toFinset ⊆ E := fun e he => hsub e (List.mem_toFinset.1 he)
  have hc2 : E.card ≤ (edgesOf cs).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, length_edgesOf]; exact hlen
  have heq := Finset.eq_of_subset_of_card_le hF hc2
  refine ⟨⟨hc, hnd, hsub⟩, fun e he => ?_⟩
  rw [← heq] at he
  exact List.mem_toFinset.1 he

variable {n : ℕ} [NeZero n]

theorem cast_eq_cg {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n)
    (h : ((x : ℕ) : ZMod n) = ((y : ℕ) : ZMod n)) : cg n x y := by
  unfold cg
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge x n with h1 | h1 <;> rcases Nat.lt_or_ge y n with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2,
      Nat.mod_eq_of_lt (show y - n < n by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (show x - n < n by omega),
      Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (show x - n < n by omega),
      Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (show y - n < n by omega)] at h; omega

theorem sym_nd {x y p q : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) (hp : p < 2 * n) (hq : q < 2 * n)
    (h : nd n x y p q) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ≠ s(((p : ℕ) : ZMod n), ((q : ℕ) : ZMod n)) := by
  intro he
  apply h
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨cast_eq_cg hx hp h1, cast_eq_cg hy hq h2⟩
  · exact Or.inr ⟨cast_eq_cg hx hq h1, cast_eq_cg hy hp h2⟩

/-- An edge of difference `s ∈ S` between naturals, up to adding multiples of `n`. -/
theorem edge_mod {S : Finset ℕ} {x y s : ℕ} (hs : s ∈ S) (hs1 : 1 ≤ s) (hsn : s < n)
    (h : x = y + s ∨ y = x + s ∨ x + n = y + s ∨ y + n = x + s ∨
      x = y + s + n ∨ y = x + s + n ∨ x + 2 * n = y + s ∨ y + 2 * n = x + s) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n S := by
  have hn : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  have key : ((y : ℕ) : ZMod n) = ((x : ℕ) : ZMod n) + ((s : ℕ) : ZMod n) ∨
      ((x : ℕ) : ZMod n) = ((y : ℕ) : ZMod n) + ((s : ℕ) : ZMod n) := by
    rcases h with h | h | h | h | h | h | h | h <;>
      have h2 := congrArg (Nat.cast : ℕ → ZMod n) h <;> push_cast at h2
    · right; linear_combination h2
    · left; linear_combination h2
    · right; linear_combination h2 - hn
    · left; linear_combination h2 - hn
    · right; linear_combination h2 + hn
    · left; linear_combination h2 + hn
    · right; linear_combination h2 - 2 * hn
    · left; linear_combination h2 - 2 * hn
  have hs0 : ((s : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    have := eq_of_natCast_eq (n := n) hsn (NeZero.pos n) (by rw [Nat.cast_zero]; exact h0)
    omega
  rw [mk_mem_circulant]
  refine ⟨fun hxy => hs0 ?_, s, hs, key⟩
  rcases key with k | k
  · linear_combination -hxy - k
  · linear_combination hxy - k

/-! ## Hamilton cycles `BM31.hl n v` with `v i < 2n` -/

theorem hl_cycle2 {v : ℕ → ℕ} (hn : 3 ≤ n) (hlt : ∀ i < n, v i < 2 * n)
    (hinj : ∀ i < n, ∀ j < n, cg n (v i) (v j) → i = j) : IsCycleList (BM31.hl n v) := by
  refine ⟨?_, by rw [BM31.hl_length]; exact hn⟩
  unfold BM31.hl
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  exact hinj i hi j hj (cast_eq_cg (hlt i hi) (hlt j hj) h)

theorem hl_edge {v : ℕ → ℕ} {e : Sym2 (ZMod n)} (he : e ∈ cycleEdges (BM31.hl n v)) :
    ∃ i < n, e = s(((v i : ℕ) : ZMod n), ((v ((i + 1) % n) : ℕ) : ZMod n)) := by
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  have hi' : i < n := by rwa [BM31.hl_length] at hi
  exact ⟨i, hi', by simp [BM31.hl]⟩

/-! ## Triangles with vertices below `2n` -/

/-- A triangle of naturals below `2n`, distinct mod `n`. -/
def tok (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < 2 * n ∧ t.2.1 < 2 * n ∧ t.2.2 < 2 * n ∧ ¬ cg n t.1 t.2.1 ∧ ¬ cg n t.1 t.2.2 ∧
    ¬ cg n t.2.1 t.2.2

/-- Two triangles share no edge mod `n`. -/
def tdisj (n : ℕ) (t u : ℕ × ℕ × ℕ) : Prop :=
  nd n t.1 t.2.1 u.1 u.2.1 ∧ nd n t.1 t.2.1 u.2.1 u.2.2 ∧ nd n t.1 t.2.1 u.2.2 u.1 ∧
  nd n t.2.1 t.2.2 u.1 u.2.1 ∧ nd n t.2.1 t.2.2 u.2.1 u.2.2 ∧ nd n t.2.1 t.2.2 u.2.2 u.1 ∧
  nd n t.2.2 t.1 u.1 u.2.1 ∧ nd n t.2.2 t.1 u.2.1 u.2.2 ∧ nd n t.2.2 t.1 u.2.2 u.1

/-- A Hamilton edge `(x, y)` meets no edge of the triangle `t`. -/
def htd (n x y : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  nd n x y t.1 t.2.1 ∧ nd n x y t.2.1 t.2.2 ∧ nd n x y t.2.2 t.1

theorem tri_cycle2 {t : ℕ × ℕ × ℕ} (h : tok n t) : IsCycleList (tri n t.1 t.2.1 t.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, by simp [tri]⟩
  have e1 : ((t.1 : ℕ) : ZMod n) ≠ ((t.2.1 : ℕ) : ZMod n) := fun e => h4 (cast_eq_cg h1 h2 e)
  have e2 : ((t.1 : ℕ) : ZMod n) ≠ ((t.2.2 : ℕ) : ZMod n) := fun e => h5 (cast_eq_cg h1 h3 e)
  have e3 : ((t.2.1 : ℕ) : ZMod n) ≠ ((t.2.2 : ℕ) : ZMod n) := fun e => h6 (cast_eq_cg h2 h3 e)
  simp [tri, e1, e2, e3]

theorem tri_tri_ne {t u : ℕ × ℕ × ℕ} (ht : tok n t) (hu : tok n u) (hd : tdisj n t u) :
    ∀ e ∈ cycleEdges (tri n t.1 t.2.1 t.2.2), ∀ e' ∈ cycleEdges (tri n u.1 u.2.1 u.2.2),
      e ≠ e' := by
  obtain ⟨a1, a2, a3, -, -, -⟩ := ht
  obtain ⟨b1, b2, b3, -, -, -⟩ := hu
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
  intro e he e' he'
  rw [tri_edges] at he he'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · exact sym_nd a1 a2 b1 b2 d1
  · exact sym_nd a1 a2 b2 b3 d2
  · exact sym_nd a1 a2 b3 b1 d3
  · exact sym_nd a2 a3 b1 b2 d4
  · exact sym_nd a2 a3 b2 b3 d5
  · exact sym_nd a2 a3 b3 b1 d6
  · exact sym_nd a3 a1 b1 b2 d7
  · exact sym_nd a3 a1 b2 b3 d8
  · exact sym_nd a3 a1 b3 b1 d9

theorem mem_tris {L : List (ℕ × ℕ × ℕ)} {e : Sym2 (ZMod n)} (he : e ∈ edgesOf (tris n L)) :
    ∃ t ∈ L, e ∈ cycleEdges (tri n t.1 t.2.1 t.2.2) := by
  obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
  simp only [tris, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  exact ⟨t, ht, he⟩

theorem tris_nodup {L : List (ℕ × ℕ × ℕ)} (hok : ∀ t ∈ L, tok n t)
    (hp : L.Pairwise (tdisj n)) : (edgesOf (tris n L)).Nodup := by
  induction L with
  | nil => simp [tris, edgesOf]
  | cons t L ih =>
    rw [List.pairwise_cons] at hp
    have h1 : tris n (t :: L) = tri n t.1 t.2.1 t.2.2 :: tris n L := rfl
    have hokt := hok t List.mem_cons_self
    have hokL : ∀ u ∈ L, tok n u := fun u hu => hok u (List.mem_cons_of_mem _ hu)
    rw [h1, edgesOf_cons, List.nodup_append]
    refine ⟨nodup_cycleEdges (tri_cycle2 hokt), ih hokL hp.2, ?_⟩
    intro e he e' he'
    obtain ⟨u, hu, he'⟩ := mem_tris he'
    exact tri_tri_ne hokt (hokL u hu) (hp.1 u hu) e he e' he'

theorem tris_cycles {L : List (ℕ × ℕ × ℕ)} (hok : ∀ t ∈ L, tok n t) :
    ∀ c ∈ tris n L, IsCycleList c := by
  intro c hc
  simp only [tris, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  exact tri_cycle2 (hok t ht)

theorem ham_tri {v : ℕ → ℕ} {L : List (ℕ × ℕ × ℕ)} (hv : ∀ i < n, v i < 2 * n)
    (hok : ∀ t ∈ L, tok n t) (h : ∀ i < n, ∀ t ∈ L, htd n (v i) (v ((i + 1) % n)) t) :
    ∀ e ∈ edgesOf (tris n L), ∀ e' ∈ cycleEdges (BM31.hl n v), e ≠ e' := by
  intro e he e' he'
  obtain ⟨t, ht, he⟩ := mem_tris he
  obtain ⟨i, hi, rfl⟩ := hl_edge he'
  obtain ⟨a1, a2, a3, -, -, -⟩ := hok t ht
  obtain ⟨d1, d2, d3⟩ := h i hi t ht
  have x1 := hv i hi
  have x2 := hv _ (Nat.mod_lt (i + 1) (NeZero.pos n))
  rw [tri_edges] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact (sym_nd x1 x2 a1 a2 d1).symm
  · exact (sym_nd x1 x2 a2 a3 d2).symm
  · exact (sym_nd x1 x2 a3 a1 d3).symm

theorem ham_ham {v w : ℕ → ℕ} (hv : ∀ i < n, v i < 2 * n) (hw : ∀ i < n, w i < 2 * n)
    (h : ∀ i < n, ∀ j < n, nd n (v i) (v ((i + 1) % n)) (w j) (w ((j + 1) % n))) :
    ∀ e ∈ cycleEdges (BM31.hl n v), ∀ e' ∈ cycleEdges (BM31.hl n w), e ≠ e' := by
  intro e he e' he'
  obtain ⟨i, hi, rfl⟩ := hl_edge he
  obtain ⟨j, hj, rfl⟩ := hl_edge he'
  exact sym_nd (hv i hi) (hv _ (Nat.mod_lt _ (NeZero.pos n))) (hw j hj)
    (hw _ (Nat.mod_lt _ (NeZero.pos n))) (h i hi j hj)

/-- The data of one Hamilton cycle `BM31.hl n v` inside `E`. -/
structure HamOK (n : ℕ) [NeZero n] (E : Finset (Sym2 (ZMod n))) (v : ℕ → ℕ) : Prop where
  lt : ∀ i < n, v i < 2 * n
  inj : ∀ i < n, ∀ j < n, cg n (v i) (v j) → i = j
  sub : ∀ i < n, s(((v i : ℕ) : ZMod n), ((v ((i + 1) % n) : ℕ) : ZMod n)) ∈ E

/-- Triangles `L` and one Hamilton cycle `v` decompose `E`. -/
theorem assemble1 {E : Finset (Sym2 (ZMod n))} {L : List (ℕ × ℕ × ℕ)} {v : ℕ → ℕ}
    (hn : 3 ≤ n) (hok : ∀ t ∈ L, tok n t) (hp : L.Pairwise (tdisj n))
    (htE : ∀ t ∈ L, s(((t.1 : ℕ) : ZMod n), ((t.2.1 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.1 : ℕ) : ZMod n), ((t.2.2 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.2 : ℕ) : ZMod n), ((t.1 : ℕ) : ZMod n)) ∈ E)
    (hH : HamOK n E v) (hht : ∀ i < n, ∀ t ∈ L, htd n (v i) (v ((i + 1) % n)) t)
    (hcard : E.card ≤ 3 * L.length + n) :
    IsDecomp E (tris n L ++ [BM31.hl n v]) := by
  apply decomp_of_nodup
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact tris_cycles hok c hc
    · rw [List.mem_singleton] at hc; rw [hc]; exact hl_cycle2 hn hH.lt hH.inj
  · intro e he
    rw [edgesOf_append, List.mem_append] at he
    rcases he with he | he
    · exact tris_sub htE e he
    · rw [BM31.edgesOf_single] at he
      obtain ⟨i, hi, rfl⟩ := hl_edge he
      exact hH.sub i hi
  · rw [edgesOf_append, List.nodup_append, BM31.edgesOf_single]
    exact ⟨tris_nodup hok hp, nodup_cycleEdges (hl_cycle2 hn hH.lt hH.inj),
      ham_tri hH.lt hok hht⟩
  · rw [List.map_append, List.sum_append, tris_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BM31.hl_length]
    omega

/-- Triangles `L` and two Hamilton cycles `v`, `w` decompose `E`. -/
theorem assemble2 {E : Finset (Sym2 (ZMod n))} {L : List (ℕ × ℕ × ℕ)} {v w : ℕ → ℕ}
    (hn : 3 ≤ n) (hok : ∀ t ∈ L, tok n t) (hp : L.Pairwise (tdisj n))
    (htE : ∀ t ∈ L, s(((t.1 : ℕ) : ZMod n), ((t.2.1 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.1 : ℕ) : ZMod n), ((t.2.2 : ℕ) : ZMod n)) ∈ E ∧
      s(((t.2.2 : ℕ) : ZMod n), ((t.1 : ℕ) : ZMod n)) ∈ E)
    (hH : HamOK n E v) (hW : HamOK n E w)
    (hht : ∀ i < n, ∀ t ∈ L, htd n (v i) (v ((i + 1) % n)) t)
    (hwt : ∀ i < n, ∀ t ∈ L, htd n (w i) (w ((i + 1) % n)) t)
    (hvw : ∀ i < n, ∀ j < n, nd n (v i) (v ((i + 1) % n)) (w j) (w ((j + 1) % n)))
    (hcard : E.card ≤ 3 * L.length + 2 * n) :
    IsDecomp E (tris n L ++ [BM31.hl n v, BM31.hl n w]) := by
  have cv := hl_cycle2 hn hH.lt hH.inj
  have cw := hl_cycle2 hn hW.lt hW.inj
  apply decomp_of_nodup
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact tris_cycles hok c hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact cv
      · exact cw
  · intro e he
    rw [edgesOf_append, List.mem_append, edgesOf_cons, BM31.edgesOf_single,
      List.mem_append] at he
    rcases he with he | he | he
    · exact tris_sub htE e he
    · obtain ⟨i, hi, rfl⟩ := hl_edge he; exact hH.sub i hi
    · obtain ⟨i, hi, rfl⟩ := hl_edge he; exact hW.sub i hi
  · rw [edgesOf_append, List.nodup_append, edgesOf_cons, BM31.edgesOf_single,
      List.nodup_append]
    refine ⟨tris_nodup hok hp, ⟨nodup_cycleEdges cv, nodup_cycleEdges cw,
      ham_ham hH.lt hW.lt hvw⟩, ?_⟩
    intro e he e' he'
    rw [List.mem_append] at he'
    rcases he' with he' | he'
    · exact ham_tri hH.lt hok hht e he e' he'
    · exact ham_tri hW.lt hok hwt e he e' he'
  · rw [List.map_append, List.sum_append, tris_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BM31.hl_length]
    omega

/-! ## Pairwise conditions on concrete families -/

theorem pw_range {α : Type*} {R : α → α → Prop} {g : ℕ → α} {k : ℕ}
    (h : ∀ i j, i < j → j < k → R (g i) (g j)) : ((List.range k).map g).Pairwise R := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem
    (fun _ hb hab => h _ _ hab (List.mem_range.1 hb))

end BMF
end Alspach
