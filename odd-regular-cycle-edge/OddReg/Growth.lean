module

public import Mathlib

@[expose] public section

/-!
# Odd regular graphs: extend parity solutions from a seed cycle and bound their cost

Incidence `inc J x`, the odd-incidence set `boundary J`, and the growth invariant: a set `F` of
edges on a vertex set `U` is *flexible* (`Flex`) when every even subset of `U` is the boundary
of a subset of `F`; a *seed* (`Seed`) is a flexible cycle or the empty pair.
Main result: `OddReg.cheap_of_seed`.
-/

namespace OddReg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges of `J` incident to `x`. -/
def inc (J : Finset (Sym2 V)) (x : V) : ℕ := (J.filter fun e => x ∈ e).card

/-- Odd-incidence vertices of `J`. -/
def boundary (J : Finset (Sym2 V)) : Finset V := Finset.univ.filter fun x => Odd (inc J x)

/-- Every edge of `F` is an edge of `G` with both ends in `U`. -/
def On (G : SimpleGraph V) (U : Finset V) (F : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ F, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ U

/-- `F` is supported on `U` and solves every even demand inside `U`. -/
def Flex (G : SimpleGraph V) (U : Finset V) (F : Finset (Sym2 V)) : Prop :=
  On G U F ∧ ∀ T ⊆ U, Even T.card → ∃ D ⊆ F, boundary D = T

/-- A flexible edge set on S with degree two throughout S, allowing S and C both empty. -/
def Seed (G : SimpleGraph V) (S : Finset V) (C : Finset (Sym2 V)) : Prop :=
  Flex G S C ∧ C.card = S.card ∧ ∀ x, inc C x = if x ∈ S then 2 else 0

/-- The growth invariant. -/
def Good (G : SimpleGraph V) (S : Finset V) (C : Finset (Sym2 V)) (U : Finset V)
    (F : Finset (Sym2 V)) : Prop :=
  S ⊆ U ∧ C ⊆ F ∧ F.card = U.card ∧ Flex G U F

/-! ## Step 1: incidence -/

theorem card_union_disj {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  have := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at this
  omega

theorem card_split {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card = (s \ t).card + (s ∩ t).card := by
  rw [← card_union_disj (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem even_card_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Even (symmDiff s t).card ↔ Even (s.card + t.card) := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 : symmDiff s t = (s ∪ t) \ (s ∩ t) := symmDiff_eq_sup_sdiff_inf s t
  have h3 := card_split (s ∪ t) (s ∩ t)
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_union] at h3
  rw [h2, Nat.even_iff, Nat.even_iff]
  omega

theorem mem_boundary {J : Finset (Sym2 V)} {x : V} : x ∈ boundary J ↔ Odd (inc J x) := by
  simp [boundary]

theorem boundary_empty : boundary (∅ : Finset (Sym2 V)) = ∅ := by
  ext x; simp [boundary, inc, Nat.odd_iff]

omit [Fintype V] in
theorem inc_insert {D : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ D) (x : V) :
    inc (insert e D) x = inc D x + if x ∈ e then 1 else 0 := by
  unfold inc
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro h'
    exact he (Finset.mem_filter.mp h').1
  · simp

omit [Fintype V] in
theorem inc_union {D R : Finset (Sym2 V)} (h : Disjoint D R) (x : V) :
    inc (D ∪ R) x = inc D x + inc R x := by
  unfold inc
  rw [Finset.filter_union]
  exact card_union_disj (Finset.disjoint_filter_filter h)

omit [Fintype V] in
theorem inc_split (s t : Finset (Sym2 V)) (x : V) :
    inc s x = inc (s \ t) x + inc (s ∩ t) x := by
  rw [← inc_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem mem_boundary_insert {D : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ D) (x : V) :
    x ∈ boundary (insert e D) ↔ (x ∈ boundary D ↔ x ∉ e) := by
  simp only [mem_boundary, inc_insert he]
  by_cases h : x ∈ e
  · simp [h, Nat.odd_add_one]
  · simp [h]

/-! ## Step 2: extension -/

theorem flex_singleton (G : SimpleGraph V) (x : V) : Flex G {x} ∅ := by
  refine ⟨fun e he => by simp at he, fun T hT hev => ⟨∅, subset_refl _, ?_⟩⟩
  have hc : T.card ≤ 1 := (Finset.card_le_card hT).trans (Finset.card_singleton x).le
  have h0 : T.card = 0 := by rcases hev with ⟨r, hr⟩; omega
  rw [Finset.card_eq_zero.mp h0, boundary_empty]

/-- Monotonicity under supported edge enlargement. -/
theorem flex_mono {G : SimpleGraph V} {U : Finset V} {F F' : Finset (Sym2 V)}
    (h : Flex G U F) (hF : F ⊆ F') (hOn : On G U F') : Flex G U F' := by
  refine ⟨hOn, fun T hT hev => ?_⟩
  obtain ⟨D, hD, hb⟩ := h.2 T hT hev
  exact ⟨D, hD.trans hF, hb⟩

/-- One fresh adjacent vertex: the new edge is fresh, and `Flex` extends. -/
theorem flex_insert {G : SimpleGraph V} {U : Finset V} {F : Finset (Sym2 V)} {u z : V}
    (h : Flex G U F) (hu : u ∈ U) (hz : z ∉ U) (hadj : G.Adj u z) :
    s(u, z) ∉ F ∧ Flex G (insert z U) (insert s(u, z) F) := by
  have hfresh : s(u, z) ∉ F := fun hm => hz ((h.1 _ hm).2 z (Sym2.mem_mk_right u z))
  refine ⟨hfresh, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · refine ⟨hadj, fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_insert_of_mem hu
      · exact Finset.mem_insert_self _ _
    · exact ⟨(h.1 e he).1, fun x hx => Finset.mem_insert_of_mem ((h.1 e he).2 x hx)⟩
  · intro T' hT' hev
    have hne : u ≠ z := G.ne_of_adj hadj
    by_cases hzT : z ∈ T'
    · -- the parent request is `T' ∆ {u, z}`; covers both `u ∈ T'` and `u ∉ T'`
      have hTU : symmDiff T' {u, z} ⊆ U := by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rcases Finset.mem_insert.mp (hT' hx1) with rfl | h'
          · exact absurd (by simp) hx2
          · exact h'
        · rcases Finset.mem_insert.mp hx1 with rfl | h'
          · exact hu
          · rw [Finset.mem_singleton] at h'
            subst h'
            exact absurd hzT hx2
      have hTev : Even (symmDiff T' {u, z}).card := by
        rw [even_card_symmDiff, Finset.card_pair hne]
        exact hev.add even_two
      obtain ⟨D, hD, hb⟩ := h.2 _ hTU hTev
      have hDe : s(u, z) ∉ D := fun hm => hfresh (hD hm)
      refine ⟨insert s(u, z) D, Finset.insert_subset_insert _ hD, ?_⟩
      ext x
      rw [mem_boundary_insert hDe, hb, Finset.mem_symmDiff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
      tauto
    · have hTU : T' ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp (hT' hx) with rfl | h'
        · exact absurd hx hzT
        · exact h'
      obtain ⟨D, hD, hb⟩ := h.2 T' hTU hev
      exact ⟨D, hD.trans (Finset.subset_insert _ _), hb⟩

theorem good_insert {G : SimpleGraph V} {S U : Finset V} {C F : Finset (Sym2 V)} {u z : V}
    (h : Good G S C U F) (hu : u ∈ U) (hz : z ∉ U) (hadj : G.Adj u z) :
    Good G S C (insert z U) (insert s(u, z) F) := by
  obtain ⟨hSU, hCF, hcard, hflex⟩ := h
  obtain ⟨hfresh, hflex'⟩ := flex_insert hflex hu hz hadj
  refine ⟨hSU.trans (Finset.subset_insert _ _), hCF.trans (Finset.subset_insert _ _), ?_, hflex'⟩
  rw [Finset.card_insert_of_notMem hz, Finset.card_insert_of_notMem hfresh, hcard]

/-! ## Step 5: growth -/

omit [Fintype V] in
theorem exists_cross_of_walk (G : SimpleGraph V) (U : Finset V) {a b : V} (p : G.Walk a b) :
    a ∈ U → b ∉ U → ∃ u ∈ U, ∃ z, z ∉ U ∧ G.Adj u z := by
  induction p with
  | nil => intro ha hb; exact absurd ha hb
  | @cons x y w hxy p ih =>
    intro ha hb
    by_cases hy : y ∈ U
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hxy⟩

omit [Fintype V] in
theorem exists_cross {G : SimpleGraph V} (hG : G.Connected) {U : Finset V} (hU : U.Nonempty)
    (hW : ∃ w, w ∉ U) : ∃ u ∈ U, ∃ z, z ∉ U ∧ G.Adj u z := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨w, hw⟩ := hW
  obtain ⟨p⟩ := hG.preconnected a w
  exact exists_cross_of_walk G U p ha hw

theorem grow {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} {C : Finset (Sym2 V)} :
    ∀ n (U : Finset V) (F : Finset (Sym2 V)), Fintype.card V - U.card = n →
      Good G S C U F → U.Nonempty → ∃ F', Good G S C Finset.univ F' := by
  intro n
  induction n with
  | zero =>
    intro U F hn hgood _
    have hU : U = Finset.univ :=
      Finset.eq_univ_of_card U (by have := Finset.card_le_univ U; omega)
    subst hU
    exact ⟨F, hgood⟩
  | succ n ih =>
    intro U F hn hgood hne
    have hlt : U.card < Fintype.card V := by omega
    have hW : ∃ w, w ∉ U := by
      by_contra hcon
      have hU : U = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun w => by
          by_contra hw
          exact hcon ⟨w, hw⟩
      rw [hU, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨u, hu, z, hz, hadj⟩ := exists_cross hG hne hW
    refine ih (insert z U) (insert s(u, z) F) ?_ (good_insert hgood hu hz hadj)
      (Finset.insert_nonempty _ _)
    rw [Finset.card_insert_of_notMem hz]
    omega

theorem good_univ_of_seed {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    {C : Finset (Sym2 V)} (hS : S.Nonempty) (hseed : Seed G S C) :
    ∃ F, Good G S C Finset.univ F :=
  grow hG _ S C rfl ⟨subset_refl _, subset_refl _, hseed.2.1, hseed.1⟩ hS

/-! ## Step 6: pair and price -/

/-- Pricing from the explicit `Good` invariant on the full vertex set. -/
theorem price {G : SimpleGraph V} {S : Finset V} {C F : Finset (Sym2 V)} (hseed : Seed G S C)
    (hgood : Good G S C Finset.univ F) {T : Finset V} (hT : Even T.card) :
    ∃ J ⊆ F, boundary J = T ∧ 2 * J.card + C.card ≤ 2 * Fintype.card V := by
  obtain ⟨-, hCF, hcard, hflex⟩ := hgood
  rw [Finset.card_univ] at hcard
  obtain ⟨D, hDF, hb⟩ := hflex.2 T (Finset.subset_univ T) hT
  -- cycle portion `D ∩ C` is complemented inside `C`, outside portion `D \ C` is kept
  have hYF : (C \ D) ∪ (D \ C) ⊆ F :=
    Finset.union_subset (Finset.sdiff_subset.trans hCF) (Finset.sdiff_subset.trans hDF)
  have hYb : boundary ((C \ D) ∪ (D \ C)) = T := by
    rw [← hb]
    ext x
    simp only [mem_boundary]
    have e1 : inc ((C \ D) ∪ (D \ C)) x = inc (C \ D) x + inc (D \ C) x :=
      inc_union disjoint_sdiff_sdiff x
    have e2 := inc_split D C x
    have e3 := inc_split C D x
    rw [Finset.inter_comm C D] at e3
    have e5 : Even (inc C x) := by
      rw [hseed.2.2 x]
      split_ifs
      · exact even_two
      · exact ⟨0, rfl⟩
    rw [Nat.odd_iff, Nat.odd_iff]
    rcases e5 with ⟨r, hr⟩
    omega
  have c1 := card_split D C
  have c2 := card_split C D
  rw [Finset.inter_comm C D] at c2
  have cY : ((C \ D) ∪ (D \ C)).card = (C \ D).card + (D \ C).card :=
    card_union_disj disjoint_sdiff_sdiff
  have cF : (D \ C).card + C.card ≤ F.card := by
    rw [← card_union_disj Finset.sdiff_disjoint]
    exact Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset.trans hDF) hCF)
  by_cases hle : D.card ≤ ((C \ D) ∪ (D \ C)).card
  · exact ⟨D, hDF, hb, by omega⟩
  · exact ⟨_, hYF, hYb, by omega⟩

/-- A connected graph with a seed cycle `C` solves every even demand `T`
with a supported edge set `J` such that `2|J| + |C| ≤ 2|V|`. -/
theorem cheap_of_seed {G : SimpleGraph V} {S T : Finset V} {C : Finset (Sym2 V)}
    (hG : G.Connected) (hS : S.Nonempty) (hseed : Seed G S C) (hT : Even T.card) :
    ∃ J : Finset (Sym2 V), (↑J : Set (Sym2 V)) ⊆ G.edgeSet ∧ boundary J = T ∧
      2 * J.card + C.card ≤ 2 * Fintype.card V := by
  obtain ⟨F, hgood⟩ := good_univ_of_seed hG hS hseed
  obtain ⟨J, hJF, hb, hc⟩ := price hseed hgood hT
  exact ⟨J, fun e he => (hgood.2.2.2.1 e (hJF he)).1, hb, hc⟩

end OddReg
