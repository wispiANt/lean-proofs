module

public import Alspach.JFW

@[expose] public section

/-!
# Checker: kernel certificates for the J-graph base decompositions (V §6.1, appendix)

The appendix tables of Bryant–Horsley–Pettersson (arXiv:1204.3709, Tables 3, 6, 9, 12, 15, 18)
list base decompositions of the strips `J_n` of `Alspach.JFW` (and of `J⁺_y`, a strip plus a few
extra edges, decomposed into cycles and one path). This file is the checker pattern of
`Alspach/Check.lean` for strips on `ℕ`:

* `jList P n` lists the edges of `edges P n` (`mem_jList`);
* `checkCover cs L` tests that every entry of `cs` is a cycle and that the edges of `cs`, as
  natural-number keys (`nkey`), are a permutation of the keys of `L`, and `L` has no repeats;
* `isDecomp_of_checkCover` is its soundness; `isPlusDecomp_of_checkPlus` the same with a path;
* the side conditions of the paper (`KPrefix`, `Star`, `PlusPath`) are decidable `Prop`s.

The certificate data in `SofData*.lean` and `SofPlusData.lean` are checked with `decide +kernel`.
-/

namespace Alspach.JFW

open Finset

/-- `Shape.pattern` as a list (the order is irrelevant). -/
def Shape.patList : Shape → List (ℕ × ℕ)
  | .s3 => [(0,1), (1,2), (0,3)]
  | .s4 => [(2,1), (2,2), (0,3), (0,4)]
  | .s5 => [(2,1), (2,2), (3,3), (0,4), (0,6)]
  | .s6 => [(6,1), (5,2), (3,3), (3,4), (0,5), (0,7)]
  | .s7 => [(3,1), (5,2), (3,3), (0,4), (0,5), (0,6), (0,7)]
  | .s8 => [(7,1), (5,2), (5,3), (5,4), (0,5), (1,6), (0,7), (1,8)]

theorem Shape.patList_toFinset (P : Shape) : P.patList.toFinset = P.pattern := by
  cases P <;> decide

theorem Shape.mem_patList {P : Shape} {p : ℕ × ℕ} : p ∈ P.patList ↔ p ∈ P.pattern := by
  rw [← List.mem_toFinset, Shape.patList_toFinset]

/-- The edges of the strip `J_n`, as a list. -/
def jList (P : Shape) (n : ℕ) : List (Sym2 ℕ) :=
  (List.range n).flatMap (fun i => P.patList.map (fun p => s(i + p.1, i + p.1 + p.2)))

theorem mem_jList {P : Shape} {n : ℕ} {e : Sym2 ℕ} : e ∈ jList P n ↔ e ∈ edges P n := by
  rw [mem_edges]
  simp only [jList, List.mem_flatMap, List.mem_range, List.mem_map, Shape.mem_patList]

/-- A natural-number key of an edge on `ℕ`: `Nat.pair` of its smaller and larger endpoint. -/
def nkey : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => Nat.pair (min a b) (max a b), fun a b => by
    dsimp only
    rw [Nat.min_comm, Nat.max_comm]⟩

theorem nkey_injective : Function.Injective nkey := by
  intro e f h
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h c d =>
      simp only [nkey, Sym2.lift_mk, Nat.pair_eq_pair] at h
      obtain ⟨hm, hM⟩ := h
      apply Sym2.eq_iff.2
      rw [Nat.min_def, Nat.min_def] at hm
      rw [Nat.max_def, Nat.max_def] at hM
      split_ifs at hm hM <;> omega

theorem perm_of_map_nkey {l l' : List (Sym2 ℕ)} (h : (l.map nkey).Perm (l'.map nkey)) :
    l.Perm l' := by
  have h' : ((l.map nkey : List ℕ) : Multiset ℕ) = (l'.map nkey : List ℕ) := Multiset.coe_eq_coe.2 h
  rw [← Multiset.map_coe, ← Multiset.map_coe] at h'
  exact Multiset.coe_eq_coe.1 (Multiset.map_injective nkey_injective h')

/-- The certificate check: all entries of `cs` are cycles, and their edges (with multiplicity)
are a permutation of the repeat-free list `L`. -/
def checkCover (cs : List (List ℕ)) (L : List (Sym2 ℕ)) : Bool :=
  cs.all (fun c => decide (IsCycleList c)) &&
    decide (((edgesOf cs).map nkey).Perm (L.map nkey)) && decide ((L.map nkey).Nodup)

theorem of_checkCover {cs : List (List ℕ)} {L : List (Sym2 ℕ)} (h : checkCover cs L = true) :
    (∀ c ∈ cs, IsCycleList c) ∧ (edgesOf cs).Perm L ∧ L.Nodup := by
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hp⟩, hn⟩ := h
  exact ⟨hc, perm_of_map_nkey hp, hn.of_map _⟩

/-- Soundness: a passing check is a decomposition of any edge set with the members of `L`. -/
theorem isDecomp_of_checkCover {E : Finset (Sym2 ℕ)} {cs : List (List ℕ)} {L : List (Sym2 ℕ)}
    (hE : ∀ e, e ∈ L ↔ e ∈ E) (h : checkCover cs L = true) : IsDecomp E cs := by
  obtain ⟨hc, hp, hn⟩ := of_checkCover h
  exact ⟨⟨hc, hp.nodup_iff.2 hn, fun e he => (hE e).1 (hp.subset he)⟩,
    fun e he => hp.symm.subset ((hE e).2 he)⟩

/-- Soundness for a strip `J_n`. -/
theorem isDecomp_strip {P : Shape} {n : ℕ} {cs : List (List ℕ)}
    (h : checkCover cs (jList P n) = true) : IsDecomp (edges P n) cs :=
  isDecomp_of_checkCover (fun _ => mem_jList) h

/-! ## Graphs `J⁺_y`: a strip plus extra edges, decomposed into cycles and one path -/

/-- The edges of the path visiting the vertices of `p` in order. -/
def pathEdges (p : List ℕ) : List (Sym2 ℕ) := (p.zip p.tail).map (fun q => s(q.1, q.2))

/-- `cs` and the path `p` decompose `J_y` plus the edges `extra` (V §6.1, `J⁺_y → M, l⁺`):
cycles, a path without repeated vertices, and every edge exactly once. -/
structure IsPlusDecomp (extra : List (Sym2 ℕ)) (P : Shape) (y : ℕ) (cs : List (List ℕ))
    (p : List ℕ) : Prop where
  isCycle : ∀ c ∈ cs, IsCycleList c
  pathNodup : p.Nodup
  perm : (edgesOf cs ++ pathEdges p).Perm (extra ++ jList P y)
  nodup : (extra ++ jList P y).Nodup

def checkPlus (extra : List (Sym2 ℕ)) (P : Shape) (y : ℕ) (cs : List (List ℕ)) (p : List ℕ) :
    Bool :=
  cs.all (fun c => decide (IsCycleList c)) && decide p.Nodup &&
    decide (((edgesOf cs ++ pathEdges p).map nkey).Perm ((extra ++ jList P y).map nkey)) &&
    decide (((extra ++ jList P y).map nkey).Nodup)

theorem isPlusDecomp_of_checkPlus {extra : List (Sym2 ℕ)} {P : Shape} {y : ℕ}
    {cs : List (List ℕ)} {p : List ℕ} (h : checkPlus extra P y cs p = true) :
    IsPlusDecomp extra P y cs p := by
  simp only [checkPlus, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hpn⟩, hp⟩, hn⟩ := h
  exact ⟨hc, hpn, perm_of_map_nkey hp, hn.of_map _⟩

/-! ## Side conditions on the long cycle (V §6.1.1; the other strips state their own in later files) -/

/-- Lemma 47: the `k`-cycle has length `k` and lies on the vertices `{0, …, k-1}`. -/
def KPrefix (k : ℕ) (c : List ℕ) : Prop := c.length = k ∧ ∀ v ∈ c, v < k

instance (k : ℕ) (c : List ℕ) : Decidable (KPrefix k c) := by unfold KPrefix; infer_instance

/-- `J_n → M, k∗` for `S = {1,2,3}`: the `k`-cycle has length `k`, lies on
`{n-k+3, …, n+2}` and uses the edge `{n, n+2}`. -/
def Star (n k : ℕ) (c : List ℕ) : Prop :=
  c.length = k ∧ (∀ v ∈ c, n + 3 ≤ v + k) ∧ s(n, n + 2) ∈ cycleEdges c

instance (n k : ℕ) (c : List ℕ) : Decidable (Star n k c) := by unfold Star; infer_instance

/-- `J⁺_y → M, l⁺` for `S = {1,2,3}`: a path from `0` to `2` avoiding `1` with `l + 1` edges. -/
def PlusPath (l : ℕ) (p : List ℕ) : Prop :=
  p.head? = some 0 ∧ p.getLast? = some 2 ∧ 1 ∉ p ∧ p.length = l + 2

instance (l : ℕ) (p : List ℕ) : Decidable (PlusPath l p) := by unfold PlusPath; infer_instance

/-- `J⁺_y → M, y⁺∗`: in addition `l = y` and the path uses the edge `{y, y+2}`. -/
def PlusStar (y : ℕ) (p : List ℕ) : Prop := PlusPath y p ∧ s(y, y + 2) ∈ pathEdges p

instance (y : ℕ) (p : List ℕ) : Decidable (PlusStar y p) := by unfold PlusStar; infer_instance

end Alspach.JFW
