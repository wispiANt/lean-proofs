module

public import Alspach.Switch

@[expose] public section

/-!
# Leave shapes: chains, rings, diamonds (Asym §2, pp. 1260-1261)

Source: Bryant-Horsley 2010, "An asymptotic solution to the cycle decomposition problem for
complete graphs", JCTA 117, §2.

A leave is an edge set `L : Finset (Sym2 V)` (`leave` in `Basic`). A chain, ring or diamond is
connected, so "the only non-trivial component of the leave is an `(a₁,…,a_s)`-chain" is written
`IsChain (leave E P) [a₁, …, a_s]` (the leave's edge set *is* the chain's edge set), and likewise
for rings and diamonds. Every shape is given by explicit vertex sequences:

* `IsChainSeq A x`: the cycles `A = [A₁, …, A_s]` (vertex lists) and the junctions
  `x = [x₁, …, x_{s-1}]`, `{xᵢ} = V(Aᵢ) ∩ V(Aᵢ₊₁)`, exactly the three bullets of p. 1260.
  `IsChain L as`: `L` is the edge set of such a chain with `as = A.map length`.
* `IsRingSeq A x` / `IsRing L as`: the three bullets of the ring definition, p. 1260.
* `IsDiamond L a b c d`: four paths `u ~ v` of lengths `a, b, c, d` (p. 1261), as `u`, `v` and
  the interior lists.
* `chain2 x c y` is the paper's `(x₁, …, x_{p-1}, c) · (c, y₁, …, y_{q-1})`;
  `isChain_two_iff` says every `(p, q)`-chain has this form.

Degrees (`deg` from `Basic`): `deg_cyc` (a cycle: 2 on its vertices); for a chain,
`IsChainSeq.deg_eq_four_iff` (degree 4 exactly at the junctions); sizes: `IsChain.card` (`|E| = Σ aᵢ`).
-/

namespace Alspach

open Finset

section Shapes

variable {V : Type*} [DecidableEq V]

/-! ## Edge sets of cycles -/

/-- The edge set of the cycle through `l`. -/
def cyc (l : List V) : Finset (Sym2 V) := (cycleEdges l).toFinset

/-- The edge set of the cycles `A`. -/
def cycs (A : List (List V)) : Finset (Sym2 V) := (edgesOf A).toFinset

theorem mem_cyc {l : List V} {e : Sym2 V} : e ∈ cyc l ↔ e ∈ cycleEdges l := List.mem_toFinset

theorem mem_cycs {A : List (List V)} {e : Sym2 V} : e ∈ cycs A ↔ ∃ c ∈ A, e ∈ cycleEdges c := by
  rw [cycs, List.mem_toFinset, mem_edgesOf]

@[simp] theorem cycs_nil : cycs ([] : List (List V)) = ∅ := rfl

theorem cycs_cons (c : List V) (A : List (List V)) : cycs (c :: A) = cyc c ∪ cycs A := by
  rw [cycs, edgesOf_cons, List.toFinset_append]; rfl

theorem cyc_rotate (l : List V) (k : ℕ) : cyc (l.rotate k) = cyc l := by
  ext e
  rw [mem_cyc, mem_cyc]
  exact (cycleEdges_rotate l k).mem_iff

theorem isCycleList_rotate {l : List V} (k : ℕ) : IsCycleList (l.rotate k) ↔ IsCycleList l := by
  simp only [isCycleList_iff, List.nodup_rotate, List.length_rotate]

/-- Any vertex of a list can be rotated to the front. -/
theorem exists_rotate_eq_cons {l : List V} {v : V} (h : v ∈ l) :
    ∃ k t, l.rotate k = v :: t := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.length, t ++ s, by rw [List.rotate_append_length_eq]; simp⟩

theorem mem_of_mem_pe {l : List V} {e : Sym2 V} {v : V} (he : e ∈ pe l) (hv : v ∈ e) : v ∈ l := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_pe he
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption

theorem cycleEdges_cons_cons (v b : V) (r : List V) :
    cycleEdges (v :: b :: r) = s(v, b) :: (pe (b :: r) ++ [s(lastOr v (b :: r), v)]) := by
  rw [cycleEdges_cons, ← pe_snoc]
  rfl

theorem card_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) :
    l.toFinset.card = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using h.1), ih h.2,
      List.length_cons]

/-- The degree in the edge set of a list without repeats counts the edges at `v`. -/
theorem deg_toFinset {l : List (Sym2 V)} (h : l.Nodup) (v : V) :
    deg l.toFinset v = l.countP (fun e => decide (v ∈ e)) := by
  induction l with
  | nil => simp [deg]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, List.countP_cons, ← ih h.2]
    unfold deg
    rw [Finset.filter_insert]
    have hn : a ∉ l.toFinset.filter (fun e => v ∈ e) := fun h' =>
      h.1 (List.mem_toFinset.1 (Finset.mem_filter.1 h').1)
    by_cases hv : v ∈ a
    · rw [if_pos hv, Finset.card_insert_of_notMem hn, if_pos (decide_eq_true hv)]
    · rw [if_neg hv, if_neg (by simpa using hv)]
      rfl

theorem deg_cyc_cons {v : V} {t : List V} (hl : IsCycleList (v :: t)) :
    deg (cyc (v :: t)) v = 2 := by
  obtain ⟨hnd, h3⟩ := isCycleList_iff.1 hl
  obtain ⟨b, r, rfl⟩ : ∃ b r, t = b :: r := by
    cases t with
    | nil => simp at h3
    | cons b r => exact ⟨b, r, rfl⟩
  rw [cyc, deg_toFinset (nodup_cycleEdges hl), cycleEdges_cons_cons]
  have hv : v ∉ b :: r := (List.nodup_cons.1 hnd).1
  have h0 : (pe (b :: r)).countP (fun e => decide (v ∈ e)) = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    simpa using fun h => hv (mem_of_mem_pe he h)
  rw [List.countP_cons, List.countP_append, h0]
  simp

/-- A vertex of a cycle has degree 2 in it; any other vertex has degree 0. -/
theorem deg_cyc {l : List V} (hl : IsCycleList l) (v : V) :
    deg (cyc l) v = if v ∈ l then 2 else 0 := by
  by_cases hv : v ∈ l
  · rw [if_pos hv]
    obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hv
    rw [← cyc_rotate l k, hk]
    exact deg_cyc_cons (hk ▸ (isCycleList_rotate k).2 hl)
  · rw [if_neg hv]
    unfold deg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hve
    exact hv (mem_of_mem_cycleEdges (mem_cyc.1 he) hve)

theorem card_cyc {l : List V} (hl : IsCycleList l) : (cyc l).card = l.length := by
  rw [cyc, card_toFinset_of_nodup (nodup_cycleEdges hl), length_cycleEdges]

/-! ## Edge-disjointness -/

/-- Two cycles with at most one common vertex share no edge. -/
theorem not_mem_cycleEdges_of_meet {c d : List V} (hc : IsCycleList c)
    (h : ∀ a ∈ c, ∀ b ∈ c, a ∈ d → b ∈ d → a = b) {e : Sym2 V} (he : e ∈ cycleEdges c) :
    e ∉ cycleEdges d := by
  intro hd
  have hnd := not_isDiag_of_mem_cycleEdges hc he
  revert he hd hnd
  induction e using Sym2.ind with
  | h a b =>
    intro he hd hnd
    apply hnd
    rw [Sym2.mk_isDiag_iff]
    exact h a (mem_of_mem_cycleEdges he (Sym2.mem_mk_left a b)) b
      (mem_of_mem_cycleEdges he (Sym2.mem_mk_right a b))
      (mem_of_mem_cycleEdges hd (Sym2.mem_mk_left a b))
      (mem_of_mem_cycleEdges hd (Sym2.mem_mk_right a b))

/-- Cycles pairwise meeting in at most one vertex are edge-disjoint. -/
theorem nodup_edgesOf_of_meet {A : List (List V)} (hc : ∀ c ∈ A, IsCycleList c)
    (hp : A.Pairwise (fun c d => ∀ a ∈ c, ∀ b ∈ c, a ∈ d → b ∈ d → a = b)) :
    (edgesOf A).Nodup := by
  induction A with
  | nil => simp
  | cons c A ih =>
    rw [List.pairwise_cons] at hp
    rw [edgesOf_cons, List.nodup_append]
    refine ⟨nodup_cycleEdges (hc c (by simp)), ih (fun d hd => hc d (by simp [hd])) hp.2, ?_⟩
    intro e he f hf hef
    subst hef
    obtain ⟨d, hd, hfd⟩ := mem_edgesOf.1 hf
    exact not_mem_cycleEdges_of_meet (hc c (by simp)) (hp.1 d hd) he hfd

theorem card_cycs {A : List (List V)} (hn : (edgesOf A).Nodup) :
    (cycs A).card = (A.map List.length).sum := by
  rw [cycs, card_toFinset_of_nodup hn, length_edgesOf]

theorem countP_mem_cons (c : List V) (A : List (List V)) (v : V) :
    (c :: A).countP (fun d => decide (v ∈ d)) =
      A.countP (fun d => decide (v ∈ d)) + if v ∈ c then 1 else 0 := by
  rw [List.countP_cons]
  simp

/-- The degree in edge-disjoint cycles is twice the number of cycles through `v`. -/
theorem deg_cycs {A : List (List V)} (hc : ∀ c ∈ A, IsCycleList c) (hn : (edgesOf A).Nodup)
    (v : V) : deg (cycs A) v = 2 * A.countP (fun c => decide (v ∈ c)) := by
  induction A with
  | nil => simp [deg]
  | cons c A ih =>
    rw [edgesOf_cons, List.nodup_append] at hn
    have hd : Disjoint (cyc c) (cycs A) := by
      rw [Finset.disjoint_left]
      intro e he hf
      exact hn.2.2 e (mem_cyc.1 he) e (List.mem_toFinset.1 hf) rfl
    rw [cycs_cons, deg_union hd, deg_cyc (hc c (by simp)),
      ih (fun d hd => hc d (by simp [hd])) hn.2.1, countP_mem_cons]
    by_cases h : v ∈ c
    · rw [if_pos h, if_pos h]; omega
    · rw [if_neg h, if_neg h]; omega

/-! ## Counting the cycles through a vertex -/

/-- If `v` lies only in consecutive entries of `A`, it lies in at most two of them. -/
theorem countP_le_two {A : List (List V)} {v : V}
    (h : ∀ i j (hj : j < A.length) (_ : i < j), v ∈ A[i]'(by omega) → v ∈ A[j] → j = i + 1) :
    A.countP (fun c => decide (v ∈ c)) ≤ 2 := by
  induction A with
  | nil => simp
  | cons c A ih =>
    have h' : ∀ i j (hj : j < A.length) (_ : i < j), v ∈ A[i]'(by omega) → v ∈ A[j] → j = i + 1 :=
      fun i j hj hij hi hj' => by
        have := h (i + 1) (j + 1) (by simp; omega) (by omega) (by simpa using hi)
          (by simpa using hj')
        omega
    rw [countP_mem_cons]
    by_cases hv : v ∈ c
    · have h0 : ∀ j (hj : j < A.length), 1 ≤ j → v ∉ A[j] := fun j hj h1 hvj => by
        have := h 0 (j + 1) (by simp; omega) (by omega) (by simpa using hv) (by simpa using hvj)
        omega
      have hA : A.countP (fun c => decide (v ∈ c)) ≤ 1 := by
        cases A with
        | nil => simp
        | cons d A =>
          rw [countP_mem_cons]
          have hz : A.countP (fun c => decide (v ∈ c)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he hve
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
            exact h0 (k + 1) (by simp; omega) (by omega) (by simpa using hve)
          rw [hz]
          split_ifs <;> omega
      rw [if_pos hv]
      omega
    · rw [if_neg hv]
      exact Nat.add_zero _ ▸ ih h'

/-- Two entries of `A` through `v` give `v` in at least two cycles. -/
theorem two_le_countP {A : List (List V)} {v : V} {i j : ℕ} (hij : i < j) (hj : j < A.length)
    (hi : v ∈ A[i]'(by omega)) (hj' : v ∈ A[j]) : 2 ≤ A.countP (fun c => decide (v ∈ c)) := by
  induction A generalizing i j with
  | nil => simp at hj
  | cons c A ih =>
    rw [countP_mem_cons]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj'' : j' < A.length := by simp at hj; omega
    cases i with
    | zero =>
      have h1 : 0 < A.countP (fun c => decide (v ∈ c)) :=
        List.countP_pos_iff.2 ⟨A[j'], List.mem_iff_getElem.2 ⟨j', hj'', rfl⟩, by simpa using hj'⟩
      have hc : v ∈ c := by simpa using hi
      rw [if_pos hc]
      omega
    | succ i =>
      have := ih (i := i) (j := j') (by omega) hj'' (by simpa using hi) (by simpa using hj')
      split_ifs <;> omega

theorem exists_two_of_two_le_countP {A : List (List V)} {v : V}
    (h : 2 ≤ A.countP (fun c => decide (v ∈ c))) :
    ∃ i j, ∃ (hij : i < j) (hj : j < A.length), v ∈ A[i]'(by omega) ∧ v ∈ A[j] := by
  induction A with
  | nil => simp at h
  | cons c A ih =>
    rw [countP_mem_cons] at h
    by_cases hv : v ∈ c
    · rw [if_pos hv] at h
      obtain ⟨d, hd, hvd⟩ := List.countP_pos_iff.1 (by omega : 0 < A.countP (fun c => decide (v ∈ c)))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      exact ⟨0, k + 1, by omega, by simp; omega, by simpa using hv, by simpa using hvd⟩
    · rw [if_neg hv] at h
      obtain ⟨i, j, hij, hj, h1, h2⟩ := ih h
      exact ⟨i + 1, j + 1, by omega, by simp; omega, by simpa using h1, by simpa using h2⟩

/-! ## Chains (Asym p. 1260) -/

/-- Asym p. 1260: `A = [A₁, …, A_s]` (`s ≥ 2`) are cycles, `x = [x₁, …, x_{s-1}]`, with
* `|V(Aᵢ) ∩ V(Aᵢ₊₁)| = 1`, namely `{xᵢ} = V(Aᵢ) ∩ V(Aᵢ₊₁)` (`meet`);
* `|V(Aᵢ) ∩ V(Aⱼ)| = 0` for `j ≥ i + 2` (`apart`);
* `x₁x₂, x₂x₃, …, x_{s-2}x_{s-1}` are edges of the chain (`adj`; vacuous for `s = 2`).
The cycles meet in at most one vertex, so the union is edge-disjoint
(`IsChainSeq.nodup_edgesOf`). 0-indexed: `A[i] = A_{i+1}`, `x[i] = x_{i+1}`. -/
structure IsChainSeq (A : List (List V)) (x : List V) : Prop where
  two_le : 2 ≤ A.length
  isCycle : ∀ c ∈ A, IsCycleList c
  length_x : x.length + 1 = A.length
  meet : ∀ i (h : i + 1 < A.length) (y : V),
    (y ∈ A[i]'(by omega) ∧ y ∈ A[i + 1]) ↔ y = x[i]'(by omega)
  apart : ∀ i j (h : j < A.length) (_ : i + 2 ≤ j), ∀ y ∈ A[i]'(by omega), y ∉ A[j]
  adj : ∀ i (h : i + 1 < x.length), s(x[i], x[i + 1]) ∈ cycs A

/-- `L` is (the edge set of) an `(a₁, …, a_s)`-chain, `as = [a₁, …, a_s]` (Asym p. 1260). The
end-cycles are `A₁ = A.head` and `A_s = A.getLast`. -/
def IsChain (L : Finset (Sym2 V)) (as : List ℕ) : Prop :=
  ∃ A x, IsChainSeq A x ∧ A.map List.length = as ∧ L = cycs A

/-- An `s`-chain. -/
def IsSChain (L : Finset (Sym2 V)) (s : ℕ) : Prop := ∃ as : List ℕ, as.length = s ∧ IsChain L as

/-- Odd / even / mixed chain (Asym p. 1260): parities of the end-cycles. -/
def ChainOdd (as : List ℕ) : Prop := (∀ a ∈ as.head?, a % 2 = 1) ∧ ∀ a ∈ as.getLast?, a % 2 = 1

variable {A : List (List V)} {x : List V}

theorem IsChainSeq.meet_le_one (hA : IsChainSeq A x) {i j : ℕ} (hij : i < j) (hj : j < A.length) :
    ∀ a ∈ A[i]'(by omega), ∀ b ∈ A[i]'(by omega), a ∈ A[j] → b ∈ A[j] → a = b := by
  intro a ha b hb haj hbj
  by_cases h1 : j = i + 1
  · subst h1
    rw [(hA.meet i hj a).1 ⟨ha, haj⟩, (hA.meet i hj b).1 ⟨hb, hbj⟩]
  · exact absurd haj (hA.apart i j hj (by omega) a ha)

/-- A chain is an edge-disjoint union of its cycles. -/
theorem IsChainSeq.nodup_edgesOf (hA : IsChainSeq A x) : (edgesOf A).Nodup :=
  nodup_edgesOf_of_meet hA.isCycle
    (List.pairwise_iff_getElem.2 fun _ _ _ hj hij => hA.meet_le_one hij hj)

/-- `|E(G)| = a₁ + ⋯ + a_s`. -/
theorem IsChain.card {L : Finset (Sym2 V)} {as : List ℕ} (h : IsChain L as) : L.card = as.sum := by
  obtain ⟨A, x, hA, rfl, rfl⟩ := h
  exact card_cycs hA.nodup_edgesOf

theorem IsChainSeq.consec (hA : IsChainSeq A x) {v : V} :
    ∀ i j (hj : j < A.length) (_ : i < j), v ∈ A[i]'(by omega) → v ∈ A[j] → j = i + 1 :=
  fun i j hj hij hi hj' => by
    by_contra hne
    exact hA.apart i j hj (by omega) v hi hj'

theorem IsChainSeq.deg_eq (hA : IsChainSeq A x) (v : V) :
    deg (cycs A) v = 2 * A.countP (fun c => decide (v ∈ c)) :=
  deg_cycs hA.isCycle hA.nodup_edgesOf v

/-- The degree-4 vertices of a chain are exactly its junctions `x₁, …, x_{s-1}`. -/
theorem IsChainSeq.deg_eq_four_iff (hA : IsChainSeq A x) (v : V) :
    deg (cycs A) v = 4 ↔ v ∈ x := by
  rw [hA.deg_eq]
  have hle := countP_le_two (v := v) hA.consec
  have hlx := hA.length_x
  constructor
  · intro h
    obtain ⟨i, j, hij, hj, h1, h2⟩ := exists_two_of_two_le_countP (A := A) (v := v) (by omega)
    have := hA.consec i j hj hij h1 h2
    subst this
    rw [(hA.meet i hj v).1 ⟨h1, h2⟩]
    exact List.mem_iff_getElem.2 ⟨i, by omega, rfl⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hm := (hA.meet i (by omega) x[i]).2 rfl
    have := two_le_countP (A := A) (Nat.lt_succ_self i) (by omega) hm.1 hm.2
    omega

/-- The junctions are distinct, so a chain has exactly `s - 1` vertices of degree 4. -/
theorem IsChainSeq.nodup_x (hA : IsChainSeq A x) : x.Nodup := by
  have hlx := hA.length_x
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij heq => ?_
  have h1 := ((hA.meet i (by omega) x[i]).2 rfl).1
  have h2 := ((hA.meet j (by omega) x[j]).2 rfl).2
  rw [← heq] at h2
  exact hA.apart i (j + 1) (by omega) (by omega) _ h1 h2

/-- A vertex of a chain lies on one of its cycles. -/
theorem IsChainSeq.deg_pos_iff (hA : IsChainSeq A x) (v : V) :
    0 < deg (cycs A) v ↔ ∃ c ∈ A, v ∈ c := by
  rw [hA.deg_eq, Nat.mul_pos_iff_of_pos_left (by norm_num), List.countP_pos_iff]
  simp

/-! ## The explicit form of a 2-chain -/

/-- Asym p. 1260: the `(p, q)`-chain `(x₁, …, x_{p-1}, c) · (c, y₁, …, y_{q-1})`. -/
def chain2 (x : List V) (c : V) (y : List V) : List (List V) := [x ++ [c], c :: y]

theorem nodup_mid {x y : List V} {c : V} (h : (x ++ c :: y).Nodup) :
    x.Nodup ∧ y.Nodup ∧ c ∉ x ∧ c ∉ y ∧ ∀ a ∈ x, a ∉ y := by
  rw [List.nodup_append, List.nodup_cons] at h
  obtain ⟨hx, ⟨hcy, hy⟩, hd⟩ := h
  exact ⟨hx, hy, fun hc => hd c hc c (by simp) rfl, hcy,
    fun a ha hay => hd a ha a (List.mem_cons_of_mem _ hay) rfl⟩

theorem isChainSeq_chain2 {x y : List V} {c : V} (h : (x ++ c :: y).Nodup) (hx : 2 ≤ x.length)
    (hy : 2 ≤ y.length) : IsChainSeq (chain2 x c y) [c] := by
  obtain ⟨hxn, hyn, hcx, hcy, hxy⟩ := nodup_mid h
  refine ⟨by simp [chain2], ?_, by simp [chain2], ?_, ?_, ?_⟩
  · intro d hd
    simp only [chain2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine isCycleList_iff.2 ⟨?_, by simp; omega⟩
      rw [List.nodup_append]
      refine ⟨hxn, List.nodup_singleton c, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hcx ha
    · exact isCycleList_iff.2 ⟨List.nodup_cons.2 ⟨hcy, hyn⟩, by simp; omega⟩
  · intro i hi z
    have : i = 0 := by simp [chain2] at hi; omega
    subst this
    simp only [chain2, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_append,
      List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd h2 (by rw [h2] at h1; exact absurd h1 hcx)
      · exact absurd h2 (hxy z h1)
      · exact h1
      · exact h1
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  · intro i j hj hij
    simp [chain2] at hj
    omega
  · intro i hi
    simp at hi

theorem cycs_chain2 (x : List V) (c : V) (y : List V) :
    cycs (chain2 x c y) = cyc (x ++ [c]) ∪ cyc (c :: y) := by
  rw [chain2, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty]

/-- Every `(p, q)`-chain is `(x₁, …, x_{p-1}, c) · (c, y₁, …, y_{q-1})` with all vertices
distinct, and conversely (Asym p. 1260, the notation after the chain definition). -/
theorem isChain_two_iff {L : Finset (Sym2 V)} {p q : ℕ} :
    IsChain L [p, q] ↔ ∃ (x : List V) (c : V) (y : List V), x.length + 1 = p ∧
      y.length + 1 = q ∧ 2 ≤ x.length ∧ 2 ≤ y.length ∧ (x ++ c :: y).Nodup ∧
      L = cyc (x ++ [c]) ∪ cyc (c :: y) := by
  constructor
  · rintro ⟨A, x, hA, hlen, rfl⟩
    have h2 : A.length = 2 := by simpa using congrArg List.length hlen
    obtain ⟨A0, A1, rfl⟩ := List.length_eq_two.1 h2
    have hx1 : x.length = 1 := by have := hA.length_x; simp at this; omega
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hx1
    have hmeet : ∀ z, (z ∈ A0 ∧ z ∈ A1) ↔ z = j := fun z => by
      simpa using hA.meet 0 (by simp) z
    have hc0 := hA.isCycle A0 (by simp)
    have hc1 := hA.isCycle A1 (by simp)
    obtain ⟨hj0, hj1⟩ := (hmeet j).2 rfl
    obtain ⟨k0, t0, hk0⟩ := exists_rotate_eq_cons hj0
    obtain ⟨k1, t1, hk1⟩ := exists_rotate_eq_cons hj1
    have hc0' : IsCycleList (j :: t0) := hk0 ▸ (isCycleList_rotate k0).2 hc0
    have hc1' : IsCycleList (j :: t1) := hk1 ▸ (isCycleList_rotate k1).2 hc1
    have hm0 : ∀ z, z ∈ A0 ↔ z ∈ j :: t0 := fun z => by rw [← hk0, List.mem_rotate]
    have hm1 : ∀ z, z ∈ A1 ↔ z ∈ j :: t1 := fun z => by rw [← hk1, List.mem_rotate]
    have hl0 := List.length_rotate A0 k0
    have hl1 := List.length_rotate A1 k1
    rw [hk0] at hl0
    rw [hk1] at hl1
    simp only [List.length_cons] at hl0 hl1
    obtain ⟨hn0, h30⟩ := isCycleList_iff.1 hc0'
    obtain ⟨hn1, h31⟩ := isCycleList_iff.1 hc1'
    simp only [List.length_cons] at h30 h31
    rw [List.nodup_cons] at hn0 hn1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlen
    refine ⟨t0, j, t1, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hn0.2, List.nodup_cons.2 ⟨hn1.1, hn1.2⟩, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hn0.1 ha
      · have := (hmeet a).1 ⟨(hm0 a).2 (List.mem_cons_of_mem _ ha),
          (hm1 a).2 (List.mem_cons_of_mem _ hb')⟩
        subst this
        exact hn1.1 hb'
    · rw [cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, ← cyc_rotate A0 k0, hk0,
        ← cyc_rotate A1 k1, hk1, ← cyc_rotate (j :: t0) 1, rotate_one_cons]
  · rintro ⟨x, c, y, rfl, rfl, hx2, hy2, hnd, rfl⟩
    refine ⟨chain2 x c y, [c], isChainSeq_chain2 hnd hx2 hy2, ?_, (cycs_chain2 x c y).symm⟩
    simp [chain2]

/-! ## Rings (Asym p. 1260) -/

/-- Asym p. 1260: `A = [A₁, …, A_s]` (`s ≥ 3`) are cycles, `x = [x₀, x₁, …, x_{s-1}]` with
`{x₀} = V(A₁) ∩ V(A_s)` and `{xᵢ} = V(Aᵢ) ∩ V(Aᵢ₊₁)`; other pairs of cycles are disjoint;
`x₀x₁, x₁x₂, …, x_{s-2}x_{s-1}` are edges. (0-indexed: `A[i] = A_{i+1}`, `x[i] = xᵢ`.) -/
structure IsRingSeq (A : List (List V)) (x : List V) : Prop where
  three_le : 3 ≤ A.length
  isCycle : ∀ c ∈ A, IsCycleList c
  length_x : x.length = A.length
  meet : ∀ i (h : i + 1 < A.length) (y : V),
    (y ∈ A[i]'(by omega) ∧ y ∈ A[i + 1]) ↔ y = x[i + 1]'(by omega)
  meet_end : ∀ y : V, (y ∈ A[0]'(by omega) ∧ y ∈ A[A.length - 1]'(by omega)) ↔
    y = x[0]'(by omega)
  apart : ∀ i j (h : j < A.length) (_ : i + 2 ≤ j), ¬ (i = 0 ∧ j + 1 = A.length) →
    ∀ y ∈ A[i]'(by omega), y ∉ A[j]
  adj : ∀ i (h : i + 1 < x.length), s(x[i], x[i + 1]) ∈ cycs A

/-- `L` is an `(a₁, …, a_s)`-ring (Asym p. 1260). -/
def IsRing (L : Finset (Sym2 V)) (as : List ℕ) : Prop :=
  ∃ A x, IsRingSeq A x ∧ A.map List.length = as ∧ L = cycs A

theorem IsRingSeq.meet_le_one (hA : IsRingSeq A x) {i j : ℕ} (hij : i < j) (hj : j < A.length) :
    ∀ a ∈ A[i]'(by omega), ∀ b ∈ A[i]'(by omega), a ∈ A[j] → b ∈ A[j] → a = b := by
  intro a ha b hb haj hbj
  by_cases h1 : j = i + 1
  · subst h1
    rw [(hA.meet i hj a).1 ⟨ha, haj⟩, (hA.meet i hj b).1 ⟨hb, hbj⟩]
  · by_cases h2 : i = 0 ∧ j + 1 = A.length
    · obtain ⟨rfl, h2⟩ := h2
      have e : j = A.length - 1 := by omega
      subst e
      rw [(hA.meet_end a).1 ⟨ha, haj⟩, (hA.meet_end b).1 ⟨hb, hbj⟩]
    · exact absurd haj (hA.apart i j hj (by omega) h2 a ha)

/-- A ring is an edge-disjoint union of its cycles. -/
theorem IsRingSeq.nodup_edgesOf (hA : IsRingSeq A x) : (edgesOf A).Nodup :=
  nodup_edgesOf_of_meet hA.isCycle
    (List.pairwise_iff_getElem.2 fun _ _ _ hj hij => hA.meet_le_one hij hj)

theorem IsRing.card {L : Finset (Sym2 V)} {as : List ℕ} (h : IsRing L as) : L.card = as.sum := by
  obtain ⟨A, x, hA, rfl, rfl⟩ := h
  exact card_cycs hA.nodup_edgesOf

/-! ## Diamonds (Asym p. 1261) -/

/-- The edges of the four paths `[u, W.., v]`, `[u, X.., v]`, `[u, Y.., v]`, `[u, Z.., v]`. -/
def diamondEdges (u v : V) (W X Y Z : List V) : List (Sym2 V) :=
  pe (u :: (W ++ [v])) ++ pe (u :: (X ++ [v])) ++ pe (u :: (Y ++ [v])) ++ pe (u :: (Z ++ [v]))

/-- Asym p. 1261: `L` is an `(a, b, c, d)`-diamond: the edge-disjoint union of four paths
`[w₀, …, w_a]`, `[x₀, …, x_b]`, `[y₀, …, y_c]`, `[z₀, …, z_d]` with `w₀ = x₀ = y₀ = z₀ = u`,
`w_a = x_b = y_c = z_d = v` and distinct interior vertices. Here `W, X, Y, Z` are the interiors;
"paths" gives `u ≠ v` and `u, v` off the interiors, hence `(u :: v :: interiors).Nodup`. -/
def IsDiamond (L : Finset (Sym2 V)) (a b c d : ℕ) : Prop :=
  ∃ (u v : V) (W X Y Z : List V), W.length + 1 = a ∧ X.length + 1 = b ∧ Y.length + 1 = c ∧
    Z.length + 1 = d ∧ (u :: v :: (W ++ X ++ Y ++ Z)).Nodup ∧
    (diamondEdges u v W X Y Z).Nodup ∧ L = (diamondEdges u v W X Y Z).toFinset

/-! ## Two cycles -/

/-- The edge-disjoint union of an `m`-cycle and an `m'`-cycle (the outcome of Asym 2.3-2.5). -/
def IsCyclePair (L : Finset (Sym2 V)) (m m' : ℕ) : Prop :=
  ∃ c d : List V, IsCycleList c ∧ IsCycleList d ∧ c.length = m ∧ d.length = m' ∧
    Disjoint (cyc c) (cyc d) ∧ L = cyc c ∪ cyc d

end Shapes

end Alspach
