module

public import Alspach.AsymEquit

@[expose] public section

/-
All declarations here live in namespace `Alspach.EF` Reason: `AsymTwoDeg4` also
declares `Alspach.exists_pe_of_mem`, so the unnamespaced version could not be imported next to it.
Users write `EF.<name>`.
-/

/-!
# Asym Lemma 2.15 in full: the component counts (i)-(iii), `n` odd

Bryant-Horsley 2010, Lemma 2.15 (p. 1266). `asym_2_15` (AsymEquit.lean) gives the switch and the
degree part. This file adds the three claims on the number of non-trivial components (`NComp`,
ChainComp.lean) of the new leave `L' = L ∆ {uy, vy, uz, vz}`:

* (i) if `uv ∈ L`, then `L'` has as many non-trivial components as `L`;
* (ii) if `deg_L(u) = 0` and `v` is not a cut-vertex of `L` (`NotCut L v`), the same;
* (iii) if `deg_L(u) = 0`, `L'` has as many non-trivial components as `L`, or one more.

The proof is local. Let `Q` be the part of `L` holding `vy` (it holds `vz` too) and
`Q' = Q ∆ {uy, vy, uz, vz}`. Then `L' = (L \ Q) ∪ Q'`, and `Q'` shares no vertex with the other
parts (`u` lies on no edge of another part). The key step (`side_touches_v`): if `Q'` splits into
two vertex-disjoint parts, the part without `uy` (and so without `uz`) lies in `Q` and, since `Q` is
one component, must meet `v`. Two such parts would both meet `v`, so `Q'` has at most two parts
(iii); when `uv ∈ Q'` the part with `uy` also meets `v`, so there is one (i); when `v` is not a
cut-vertex, a second part would split `Q` at `v` (ii).

Main results: `asym_2_15_full`, and the leave-level forms `ncomp_switch_adj`,
`ncomp_switch_notCut`, `ncomp_switch_iso`. `notCut_of_cycle` gives the hypothesis of (ii) in the
form Asym 3.1 uses: if a cycle inside `L` passes through every vertex of `L`, no vertex is a
cut-vertex.
-/

namespace Alspach

namespace EF

open Finset

section A215Full

variable {V : Type*} [DecidableEq V]

/-- Asym 2.15 (ii): "`v` is not a cut-vertex of `L`". Whenever `L` is split into two edge sets
sharing no vertex other than `v`, one of them has no edge at `v`. -/
def NotCut (L : Finset (Sym2 V)) (v : V) : Prop :=
  ∀ K M : Finset (Sym2 V), K ∪ M = L → (∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∈ f → a = v) →
    (∀ e ∈ K, v ∉ e) ∨ (∀ e ∈ M, v ∉ e)

theorem vsep_symm {K M : Finset (Sym2 V)} (h : VSep K M) : VSep M K :=
  fun e he f hf a hae haf => h f hf e he a haf hae

theorem sym2_ne_of_not_mem {a b c d : V} (h : a ∉ s(c, d)) : s(a, b) ≠ s(c, d) :=
  fun he => h (he ▸ Sym2.mem_mk_left a b)

/-- Membership in the switched edge set. -/
theorem mem_sw {Q : Finset (Sym2 V)} {u v y z : V} (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) {e : Sym2 V} :
    e ∈ symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)} ↔
      (e ∈ Q ∧ e ≠ s(v, y) ∧ e ≠ s(v, z)) ∨ e = s(u, y) ∨ e = s(u, z) := by
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, fun h => h2 (Or.inr (Or.inl h)), fun h => h2 (Or.inr (Or.inr (Or.inr h)))⟩
    · rcases h1 with h | h | h | h
      · exact Or.inr (Or.inl h)
      · rw [h] at h2
        exact absurd hvy h2
      · exact Or.inr (Or.inr h)
      · rw [h] at h2
        exact absurd hvz h2
  · rintro (⟨h1, h2, h3⟩ | h | h)
    · refine Or.inl ⟨h1, ?_⟩
      rintro (h | h | h | h)
      · rw [h] at h1
        exact huy h1
      · exact h2 h
      · rw [h] at h1
        exact huz h1
      · exact h3 h
    · rw [h]
      exact Or.inr ⟨Or.inl rfl, huy⟩
    · rw [h]
      exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), huz⟩

/-! ## The switched component `Q'` -/

section Local

variable {Q : Finset (Sym2 V)} {u v y z : V}

/-- In a split `K ∪ M` of `Q'` with `uy ∈ K`: `uz ∈ K`, and every edge of `M` is an edge of `Q`
other than `vy`, `vz`, avoiding `y` and `z`. -/
theorem split_facts (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q) (huy : s(u, y) ∉ Q)
    (huz : s(u, z) ∉ Q) {K M : Finset (Sym2 V)}
    (hKM : K ∪ M = symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) (hsep : VSep K M)
    (hK : s(u, y) ∈ K) :
    s(u, z) ∈ K ∧ ∀ e ∈ M, e ∈ Q ∧ e ≠ s(v, y) ∧ e ≠ s(v, z) ∧ y ∉ e ∧ z ∉ e := by
  have huzK : s(u, z) ∈ K := by
    have h : s(u, z) ∈ K ∪ M := by
      rw [hKM, mem_sw hvy hvz huy huz]
      exact Or.inr (Or.inr rfl)
    rcases Finset.mem_union.1 h with h | h
    · exact h
    · exact absurd (Sym2.mem_mk_left u z) (hsep _ hK _ h u (Sym2.mem_mk_left u y))
  refine ⟨huzK, fun e he => ?_⟩
  have heQ : e ∈ K ∪ M := Finset.mem_union_right _ he
  rw [hKM, mem_sw hvy hvz huy huz] at heQ
  rcases heQ with ⟨h1, h2, h3⟩ | h | h
  · exact ⟨h1, h2, h3, hsep _ hK e he y (Sym2.mem_mk_right u y),
      hsep _ huzK e he z (Sym2.mem_mk_right u z)⟩
  · rw [h] at he
    exact absurd he (vsep_not_mem hsep hK)
  · rw [h] at he
    exact absurd he (vsep_not_mem hsep huzK)

/-- The key step: in a split of `Q'` into vertex-disjoint `K ∪ M` with `uy ∈ K` and `M` nonempty,
`M` has an edge at `v` (otherwise `M` would split off the one component `Q`). -/
theorem side_touches_v (hQ : OneComp Q) (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) {K M : Finset (Sym2 V)}
    (hKM : K ∪ M = symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) (hsep : VSep K M)
    (hK : s(u, y) ∈ K) (hM : M.Nonempty) : ∃ e ∈ M, v ∈ e := by
  by_contra hno
  push_neg at hno
  obtain ⟨-, hMf⟩ := split_facts hvy hvz huy huz hKM hsep hK
  have hMQ : M ⊆ Q := fun e he => (hMf e he).1
  have hsepM : ∀ e ∈ M, ∀ f ∈ Q \ M, ∀ a ∈ e, a ∉ f := by
    intro e he f hf a hae haf
    obtain ⟨hfQ, hfM⟩ := Finset.mem_sdiff.1 hf
    by_cases f1 : f = s(v, y)
    · rw [f1, Sym2.mem_iff] at haf
      rcases haf with h | h
      · rw [h] at hae
        exact hno e he hae
      · rw [h] at hae
        exact (hMf e he).2.2.2.1 hae
    by_cases f2 : f = s(v, z)
    · rw [f2, Sym2.mem_iff] at haf
      rcases haf with h | h
      · rw [h] at hae
        exact hno e he hae
      · rw [h] at hae
        exact (hMf e he).2.2.2.2 hae
    have hfQ' : f ∈ K ∪ M := by
      rw [hKM, mem_sw hvy hvz huy huz]
      exact Or.inl ⟨hfQ, f1, f2⟩
    rcases Finset.mem_union.1 hfQ' with hfK | hfM'
    · exact hsep f hfK e he a haf hae
    · exact hfM hfM'
  rcases hQ.2 M (Q \ M) (Finset.union_sdiff_of_subset hMQ) hsepM with h | h
  · exact hM.ne_empty h
  · have : s(v, y) ∈ Q \ M := Finset.mem_sdiff.2 ⟨hvy, fun h' => (hMf _ h').2.1 rfl⟩
    rw [h] at this
    simp at this

theorem mem_sw_uy (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q) (huy : s(u, y) ∉ Q)
    (huz : s(u, z) ∉ Q) : s(u, y) ∈ symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)} :=
  (mem_sw hvy hvz huy huz).2 (Or.inr (Or.inl rfl))

/-- Reduce a split of `Q'` to the side holding `uy`. -/
theorem sw_split_cases (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q) (huy : s(u, y) ∉ Q)
    (huz : s(u, z) ∉ Q)
    (key : ∀ K M : Finset (Sym2 V), K ∪ M = symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)} →
      VSep K M → s(u, y) ∈ K → M = ∅) :
    OneComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) := by
  refine ⟨⟨_, mem_sw_uy hvy hvz huy huz⟩, fun K M hKM hsep => ?_⟩
  have h2 : s(u, y) ∈ K ∪ M := by
    rw [hKM]
    exact mem_sw_uy hvy hvz huy huz
  rcases Finset.mem_union.1 h2 with h | h
  · exact Or.inr (key K M hKM hsep h)
  · exact Or.inl (key M K (by rw [Finset.union_comm]; exact hKM) (vsep_symm hsep) h)

/-- Claim (i), local form: if `uv ∈ Q`, `Q'` is one component. -/
theorem oneComp_sw_adj (hQ : OneComp Q) (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) (huv : u ≠ v) (hyu : y ≠ u) (hzu : z ≠ u)
    (huvQ : s(u, v) ∈ Q) :
    OneComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) := by
  refine sw_split_cases hvy hvz huy huz fun K M hKM hsep hK => ?_
  by_contra hne
  obtain ⟨e, he, hve⟩ :=
    side_touches_v hQ hvy hvz huy huz hKM hsep hK (Finset.nonempty_iff_ne_empty.2 hne)
  have n1 : s(u, v) ≠ s(v, y) := sym2_ne_of_not_mem (by
    rw [Sym2.mem_iff]
    rintro (h | h)
    · exact huv h
    · exact hyu h.symm)
  have n2 : s(u, v) ≠ s(v, z) := sym2_ne_of_not_mem (by
    rw [Sym2.mem_iff]
    rintro (h | h)
    · exact huv h
    · exact hzu h.symm)
  have huvQ' : s(u, v) ∈ K ∪ M := by
    rw [hKM, mem_sw hvy hvz huy huz]
    exact Or.inl ⟨huvQ, n1, n2⟩
  rcases Finset.mem_union.1 huvQ' with h | h
  · exact hsep _ h e he v (Sym2.mem_mk_right u v) hve
  · exact hsep _ hK _ h u (Sym2.mem_mk_left u y) (Sym2.mem_mk_left u v)

/-- Claim (ii), local form: if `v` is not a cut-vertex of `Q`, `Q'` is one component. -/
theorem oneComp_sw_notCut (hQ : OneComp Q) (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) (hnc : NotCut Q v) :
    OneComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) := by
  refine sw_split_cases hvy hvz huy huz fun K M hKM hsep hK => ?_
  by_contra hne
  obtain ⟨e0, he0, hv0⟩ :=
    side_touches_v hQ hvy hvz huy huz hKM hsep hK (Finset.nonempty_iff_ne_empty.2 hne)
  obtain ⟨-, hMf⟩ := split_facts hvy hvz huy huz hKM hsep hK
  have hMQ : M ⊆ Q := fun e he => (hMf e he).1
  have hsh : ∀ e ∈ M, ∀ f ∈ Q \ M, ∀ a ∈ e, a ∈ f → a = v := by
    intro e he f hf a hae haf
    obtain ⟨hfQ, hfM⟩ := Finset.mem_sdiff.1 hf
    by_cases f1 : f = s(v, y)
    · rw [f1, Sym2.mem_iff] at haf
      rcases haf with h | h
      · exact h
      · rw [h] at hae
        exact absurd hae (hMf e he).2.2.2.1
    by_cases f2 : f = s(v, z)
    · rw [f2, Sym2.mem_iff] at haf
      rcases haf with h | h
      · exact h
      · rw [h] at hae
        exact absurd hae (hMf e he).2.2.2.2
    have hfQ' : f ∈ K ∪ M := by
      rw [hKM, mem_sw hvy hvz huy huz]
      exact Or.inl ⟨hfQ, f1, f2⟩
    rcases Finset.mem_union.1 hfQ' with hfK | hfM'
    · exact absurd hae (hsep f hfK e he a haf)
    · exact absurd hfM' hfM
  rcases hnc M (Q \ M) (Finset.union_sdiff_of_subset hMQ) hsh with h | h
  · exact h e0 he0 hv0
  · exact h _ (Finset.mem_sdiff.2 ⟨hvy, fun h' => (hMf _ h').2.1 rfl⟩) (Sym2.mem_mk_left v y)

/-- A split of `Q'` with `uy ∈ K` and `M` nonempty has both sides one component. -/
theorem sw_two_parts (hQ : OneComp Q) (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) {K M : Finset (Sym2 V)}
    (hKM : K ∪ M = symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) (hsep : VSep K M)
    (hK : s(u, y) ∈ K) (hM : M.Nonempty) : OneComp K ∧ OneComp M := by
  obtain ⟨e0, he0, hv0⟩ := side_touches_v hQ hvy hvz huy huz hKM hsep hK hM
  constructor
  · have key : ∀ K1 K2 : Finset (Sym2 V), K1 ∪ K2 = K → VSep K1 K2 → s(u, y) ∈ K1 → K2 = ∅ := by
      intro K1 K2 h12 hs12 h1
      by_contra hne
      have hK2 : ∀ f ∈ K2, f ∈ K := fun f hf => by
        rw [← h12]
        exact Finset.mem_union_right _ hf
      obtain ⟨e2, he2, hv2⟩ := side_touches_v (K := K1 ∪ M) (M := K2) hQ hvy hvz huy huz
        (by rw [← hKM, ← h12]; ext x; simp only [Finset.mem_union]; tauto)
        (fun e he f hf a hae haf => by
          rcases Finset.mem_union.1 he with h | h
          · exact hs12 e h f hf a hae haf
          · exact hsep f (hK2 f hf) e h a haf hae)
        (Finset.mem_union_left _ h1) (Finset.nonempty_iff_ne_empty.2 hne)
      exact hsep e2 (hK2 e2 he2) e0 he0 v hv2 hv0
    refine ⟨⟨_, hK⟩, fun K1 K2 h12 hs12 => ?_⟩
    have h2 : s(u, y) ∈ K1 ∪ K2 := by
      rw [h12]
      exact hK
    rcases Finset.mem_union.1 h2 with h | h
    · exact Or.inr (key K1 K2 h12 hs12 h)
    · exact Or.inl (key K2 K1 (by rw [Finset.union_comm]; exact h12) (vsep_symm hs12) h)
  · refine ⟨hM, fun M1 M2 h12 hs12 => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hM1 : ∀ f ∈ M1, f ∈ M := fun f hf => by
      rw [← h12]
      exact Finset.mem_union_left _ hf
    have hM2 : ∀ f ∈ M2, f ∈ M := fun f hf => by
      rw [← h12]
      exact Finset.mem_union_right _ hf
    obtain ⟨e1, he1, hv1⟩ := side_touches_v (K := K ∪ M2) (M := M1) hQ hvy hvz huy huz
      (by rw [← hKM, ← h12]; ext x; simp only [Finset.mem_union]; tauto)
      (fun e he f hf a hae haf => by
        rcases Finset.mem_union.1 he with h | h
        · exact hsep e h f (hM1 f hf) a hae haf
        · exact hs12 f hf e h a haf hae)
      (Finset.mem_union_left _ hK) hcon.1
    obtain ⟨e2, he2, hv2⟩ := side_touches_v (K := K ∪ M1) (M := M2) hQ hvy hvz huy huz
      (by rw [← hKM, ← h12]; ext x; simp only [Finset.mem_union]; tauto)
      (fun e he f hf a hae haf => by
        rcases Finset.mem_union.1 he with h | h
        · exact hsep e h f (hM2 f hf) a hae haf
        · exact hs12 e h f hf a hae haf)
      (Finset.mem_union_left _ hK) hcon.2
    exact hs12 e1 he1 e2 he2 v hv1 hv2

theorem ncomp_one {L : Finset (Sym2 V)} (h : OneComp L) : NComp L 1 :=
  ⟨[L], rfl, fun P hP => by rw [List.mem_singleton] at hP; rw [hP]; exact h,
    List.pairwise_singleton _ _, by simp⟩

/-- Claim (iii), local form: `Q'` has one or two non-trivial components. -/
theorem ncomp_sw (hQ : OneComp Q) (hvy : s(v, y) ∈ Q) (hvz : s(v, z) ∈ Q)
    (huy : s(u, y) ∉ Q) (huz : s(u, z) ∉ Q) :
    NComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) 1 ∨
      NComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) 2 := by
  by_cases hc : OneComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)})
  · exact Or.inl (ncomp_one hc)
  right
  have hne : (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}).Nonempty :=
    ⟨_, mem_sw_uy hvy hvz huy huz⟩
  unfold OneComp at hc
  push_neg at hc
  obtain ⟨K, M, hKM, hsep, hK0, hM0⟩ := hc hne
  have two : ∀ K M : Finset (Sym2 V),
      K ∪ M = symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)} → VSep K M → s(u, y) ∈ K →
      M.Nonempty → NComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) 2 := by
    intro K M hKM hsep hK hM
    obtain ⟨h1, h2⟩ :=
      sw_two_parts hQ hvy hvz huy huz hKM hsep hK hM
    refine ⟨[K, M], rfl, ?_, List.pairwise_pair.2 hsep, by rw [← hKM]; simp⟩
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact h1
    · exact h2
  have h2 : s(u, y) ∈ K ∪ M := by
    rw [hKM]
    exact mem_sw_uy hvy hvz huy huz
  rcases Finset.mem_union.1 h2 with h | h
  · exact two K M hKM hsep h hM0
  · exact two M K (by rw [Finset.union_comm]; exact hKM) (vsep_symm hsep) h hK0

end Local

/-! ## From the component `Q` to the whole leave -/

/-- Replace one part `Q` of a component partition of `L` by a partition of `Q'`, when `Q'` shares no
vertex with the other parts. -/
theorem ncomp_replace {L Q Q' : Finset (Sym2 V)} {Ps Qs : List (Finset (Sym2 V))}
    (hP1 : ∀ P ∈ Ps, OneComp P) (hP2 : Ps.Pairwise VSep) (hPL : L = Ps.foldr (· ∪ ·) ∅)
    (hQ : Q ∈ Ps) (hQ1 : ∀ P ∈ Qs, OneComp P) (hQ2 : Qs.Pairwise VSep)
    (hQL : Q' = Qs.foldr (· ∪ ·) ∅) (hsep : ∀ R ∈ Ps, R ≠ Q → VSep Q' R) :
    NComp ((L \ Q) ∪ Q') (Qs.length + (Ps.length - 1)) := by
  have hnd := nodup_of_parts hP1 hP2
  refine ⟨Qs ++ Ps.erase Q, by rw [List.length_append, List.length_erase_of_mem hQ], ?_, ?_, ?_⟩
  · intro P hP
    rcases List.mem_append.1 hP with h | h
    · exact hQ1 P h
    · exact hP1 P (List.mem_of_mem_erase h)
  · rw [List.pairwise_append]
    refine ⟨hQ2, hP2.sublist (List.erase_sublist ..), fun A hA B hB => ?_⟩
    rw [hnd.mem_erase_iff] at hB
    intro e he f hf a hae haf
    have heQ' : e ∈ Q' := by
      rw [hQL, mem_foldr_union]
      exact ⟨A, hA, he⟩
    exact hsep B hB.2 hB.1 e heQ' f hf a hae haf
  · subst hPL hQL
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_foldr_union]
    constructor
    · rintro (⟨⟨P, hP, heP⟩, heQ⟩ | ⟨A, hA, heA⟩)
      · refine ⟨P, List.mem_append_right _ ?_, heP⟩
        rw [hnd.mem_erase_iff]
        exact ⟨fun h => heQ (h ▸ heP), hP⟩
      · exact ⟨A, List.mem_append_left _ hA, heA⟩
    · rintro ⟨P, hP, heP⟩
      rcases List.mem_append.1 hP with h | h
      · exact Or.inr ⟨P, h, heP⟩
      · rw [hnd.mem_erase_iff] at h
        exact Or.inl ⟨⟨P, h.2, heP⟩, fun heQ =>
          vsep_not_mem (vsep_of_pairwise hP2 h.2 hQ h.1) heP heQ⟩

theorem NComp.pos {L : Finset (Sym2 V)} {k : ℕ} (h : NComp L k) {e : Sym2 V} (he : e ∈ L) :
    0 < k := by
  obtain ⟨Ps, rfl, -, -, hPL⟩ := h
  rw [hPL, mem_foldr_union] at he
  obtain ⟨P, hP, -⟩ := he
  exact List.length_pos_of_mem hP

/-- The localisation: the part `Q` of `L` holding `vy` also holds `vz`, is split off from the rest,
and any partition of `Q'` into `j` parts gives one of `L'` into `j + (k - 1)` parts. Needs `u` to
lie on no edge of `L` outside `Q`: true when `u` is isolated or `uv ∈ L`. -/
theorem ncomp_switch_of {L : Finset (Sym2 V)} {u v y z : V} (hvy : s(v, y) ∈ L)
    (hvz : s(v, z) ∈ L) (huy : s(u, y) ∉ L) (huz : s(u, z) ∉ L)
    (hu : (∀ e ∈ L, u ∉ e) ∨ s(u, v) ∈ L) {k : ℕ} (hk : NComp L k) :
    ∃ Q, OneComp Q ∧ Q ⊆ L ∧ s(v, y) ∈ Q ∧ s(v, z) ∈ Q ∧ s(u, y) ∉ Q ∧ s(u, z) ∉ Q ∧
      VSep Q (L \ Q) ∧ ∀ j, NComp (symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)}) j →
        NComp (symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)}) (j + (k - 1)) := by
  obtain ⟨Ps, rfl, hP1, hP2, hPL⟩ := hk
  have hsub : ∀ P ∈ Ps, P ⊆ L := fun P hP e he => by
    rw [hPL, mem_foldr_union]
    exact ⟨P, hP, he⟩
  obtain ⟨Q, hQ, hvyQ⟩ : ∃ Q ∈ Ps, s(v, y) ∈ Q := by
    have h := hvy
    rw [hPL, mem_foldr_union] at h
    exact h
  have hsepQ : VSep Q (L \ Q) := by
    intro e he f hf a hae haf
    obtain ⟨hfL, hfQ⟩ := Finset.mem_sdiff.1 hf
    have h := hfL
    rw [hPL, mem_foldr_union] at h
    obtain ⟨R, hR, hfR⟩ := h
    have hne : Q ≠ R := by
      rintro rfl
      exact hfQ hfR
    exact vsep_of_pairwise hP2 hQ hR hne e he f hfR a hae haf
  have hvzQ : s(v, z) ∈ Q := by
    by_contra h
    exact hsepQ _ hvyQ _ (Finset.mem_sdiff.2 ⟨hvz, h⟩) v (Sym2.mem_mk_left v y)
      (Sym2.mem_mk_left v z)
  have huyQ : s(u, y) ∉ Q := fun h => huy (hsub Q hQ h)
  have huzQ : s(u, z) ∉ Q := fun h => huz (hsub Q hQ h)
  refine ⟨Q, hP1 Q hQ, hsub Q hQ, hvyQ, hvzQ, huyQ, huzQ, hsepQ, fun j hj => ?_⟩
  obtain ⟨Qs, rfl, hQ1, hQ2, hQL⟩ := hj
  have hL' : symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)} =
      (L \ Q) ∪ symmDiff Q {s(u, y), s(v, y), s(u, z), s(v, z)} := by
    ext e
    rw [mem_sw hvy hvz huy huz, Finset.mem_union, Finset.mem_sdiff,
      mem_sw hvyQ hvzQ huyQ huzQ]
    constructor
    · rintro (⟨h1, h2, h3⟩ | h | h)
      · by_cases hq : e ∈ Q
        · exact Or.inr (Or.inl ⟨hq, h2, h3⟩)
        · exact Or.inl ⟨h1, hq⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (⟨h1, hq⟩ | ⟨h1, h2, h3⟩ | h | h)
      · exact Or.inl ⟨h1, fun h => hq (by rw [h]; exact hvyQ),
          fun h => hq (by rw [h]; exact hvzQ)⟩
      · exact Or.inl ⟨hsub Q hQ h1, h2, h3⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [hL']
  -- a vertex on an edge of `Q` lies on no edge of another part
  have hoff : ∀ R ∈ Ps, R ≠ Q → ∀ g ∈ Q, ∀ f ∈ R, ∀ a ∈ g, a ∉ f := fun R hR hRQ =>
    vsep_of_pairwise hP2 hQ hR (Ne.symm hRQ)
  have huR : ∀ R ∈ Ps, R ≠ Q → ∀ f ∈ R, u ∉ f := by
    intro R hR hRQ f hf huf
    rcases hu with h | h
    · exact h f (hsub R hR hf) huf
    · have huvQ : s(u, v) ∈ Q := by
        by_contra h'
        exact hsepQ _ hvyQ _ (Finset.mem_sdiff.2 ⟨h, h'⟩) v (Sym2.mem_mk_left v y)
          (Sym2.mem_mk_right u v)
      exact hoff R hR hRQ _ huvQ f hf u (Sym2.mem_mk_left u v) huf
  refine ncomp_replace hP1 hP2 hPL hQ hQ1 hQ2 hQL fun R hR hRQ => ?_
  intro e he f hf a hae haf
  rw [mem_sw hvyQ hvzQ huyQ huzQ] at he
  rcases he with ⟨heQ, -, -⟩ | h | h
  · exact hoff R hR hRQ e heQ f hf a hae haf
  · rw [h, Sym2.mem_iff] at hae
    rcases hae with h' | h'
    · rw [h'] at haf
      exact huR R hR hRQ f hf haf
    · rw [h'] at haf
      exact hoff R hR hRQ _ hvyQ f hf y (Sym2.mem_mk_right v y) haf
  · rw [h, Sym2.mem_iff] at hae
    rcases hae with h' | h'
    · rw [h'] at haf
      exact huR R hR hRQ f hf haf
    · rw [h'] at haf
      exact hoff R hR hRQ _ hvzQ f hf z (Sym2.mem_mk_right v z) haf

/-- Asym 2.15 (i), leave form: if `uv ∈ L`, `L'` has as many non-trivial components as `L`. -/
theorem ncomp_switch_adj {L : Finset (Sym2 V)} {u v y z : V} (hvy : s(v, y) ∈ L)
    (hvz : s(v, z) ∈ L) (huy : s(u, y) ∉ L) (huz : s(u, z) ∉ L) (huv : u ≠ v) (hyu : y ≠ u)
    (hzu : z ≠ u) (huvL : s(u, v) ∈ L) {k : ℕ} (hk : NComp L k) :
    NComp (symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)}) k := by
  have hpos := (EF.NComp.pos hk) hvy
  obtain ⟨Q, hQ, -, hvyQ, hvzQ, huyQ, huzQ, hsepQ, hrep⟩ :=
    ncomp_switch_of hvy hvz huy huz (Or.inr huvL) hk
  have huvQ : s(u, v) ∈ Q := by
    by_contra h'
    exact hsepQ _ hvyQ _ (Finset.mem_sdiff.2 ⟨huvL, h'⟩) v (Sym2.mem_mk_left v y)
      (Sym2.mem_mk_right u v)
  have h := hrep 1 (ncomp_one (oneComp_sw_adj hQ hvyQ hvzQ huyQ huzQ huv hyu hzu huvQ))
  rwa [show 1 + (k - 1) = k by omega] at h

/-- "Not a cut-vertex of `L`" passes to the component of `L` holding `v`. -/
theorem NotCut.part {L Q : Finset (Sym2 V)} {v : V} (hnc : NotCut L v) (hQL : Q ⊆ L)
    (hsep : VSep Q (L \ Q)) : NotCut Q v := by
  intro K M hKM hs
  have hKQ : ∀ e ∈ K, e ∈ Q := fun e he => by
    rw [← hKM]
    exact Finset.mem_union_left _ he
  have hsh : ∀ e ∈ K, ∀ f ∈ M ∪ (L \ Q), ∀ a ∈ e, a ∈ f → a = v := by
    intro e he f hf a hae haf
    rcases Finset.mem_union.1 hf with h | h
    · exact hs e he f h a hae haf
    · exact absurd haf (hsep e (hKQ e he) f h a hae)
  rcases hnc K (M ∪ (L \ Q)) (by rw [← Finset.union_assoc, hKM,
      Finset.union_sdiff_of_subset hQL]) hsh with h | h
  · exact Or.inl h
  · exact Or.inr fun e he => h e (Finset.mem_union_left _ he)

/-- Asym 2.15 (ii), leave form: if `u` is isolated and `v` is not a cut-vertex of `L`, `L'` has as
many non-trivial components as `L`. -/
theorem ncomp_switch_notCut {L : Finset (Sym2 V)} {u v y z : V} (hvy : s(v, y) ∈ L)
    (hvz : s(v, z) ∈ L) (huy : s(u, y) ∉ L) (huz : s(u, z) ∉ L) (hu0 : ∀ e ∈ L, u ∉ e)
    (hnc : NotCut L v) {k : ℕ} (hk : NComp L k) :
    NComp (symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)}) k := by
  have hpos := (EF.NComp.pos hk) hvy
  obtain ⟨Q, hQ, hQL, hvyQ, hvzQ, huyQ, huzQ, hsepQ, hrep⟩ :=
    ncomp_switch_of hvy hvz huy huz (Or.inl hu0) hk
  have h := hrep 1 (ncomp_one (oneComp_sw_notCut hQ hvyQ hvzQ huyQ huzQ
    (hnc.part hQL hsepQ)))
  rwa [show 1 + (k - 1) = k by omega] at h

/-- Asym 2.15 (iii), leave form: if `u` is isolated, `L'` has as many non-trivial components as
`L`, or one more. -/
theorem ncomp_switch_iso {L : Finset (Sym2 V)} {u v y z : V} (hvy : s(v, y) ∈ L)
    (hvz : s(v, z) ∈ L) (huy : s(u, y) ∉ L) (huz : s(u, z) ∉ L) (hu0 : ∀ e ∈ L, u ∉ e)
    {k : ℕ} (hk : NComp L k) :
    NComp (symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)}) k ∨
      NComp (symmDiff L {s(u, y), s(v, y), s(u, z), s(v, z)}) (k + 1) := by
  have hpos := (EF.NComp.pos hk) hvy
  obtain ⟨Q, hQ, -, hvyQ, hvzQ, huyQ, huzQ, -, hrep⟩ :=
    ncomp_switch_of hvy hvz huy huz (Or.inl hu0) hk
  rcases ncomp_sw hQ hvyQ hvzQ huyQ huzQ with h | h
  · left
    have h' := hrep 1 h
    rwa [show 1 + (k - 1) = k by omega] at h'
  · right
    have h' := hrep 2 h
    rwa [show 2 + (k - 1) = k + 1 by omega] at h'

/-! ## No cut-vertex: the hypothesis of (ii) as Asym 3.1 uses it -/

theorem exists_pe_of_mem : ∀ (l : List V) (x : V), x ∈ l → 2 ≤ l.length → ∃ g ∈ pe l, x ∈ g
  | [], _, h, _ => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: t, x, hx, _ => by
    rcases List.mem_cons.1 hx with h | hx
    · rw [h]
      exact ⟨s(a, b), by simp, Sym2.mem_mk_left _ _⟩
    · cases t with
      | nil =>
        rw [List.mem_singleton] at hx
        rw [hx]
        exact ⟨s(a, b), by simp, Sym2.mem_mk_right _ _⟩
      | cons c t =>
        obtain ⟨g, hg, hxg⟩ := exists_pe_of_mem (b :: c :: t) x hx (by simp)
        exact ⟨g, by rw [pe_cons_cons]; exact List.mem_cons_of_mem _ hg, hxg⟩

/-- Asym 3.1, Case 3b: "the (only) non-trivial component of `L0` has no cut-vertex (it has `h`
vertices and contains an `h`-cycle)". If a cycle `c` inside `L` passes through every vertex of
`L`, no vertex is a cut-vertex of `L`. -/
theorem notCut_of_cycle {L : Finset (Sym2 V)} (hL : NoLoop L) {c : List V} (hc : IsCycleList c)
    (hcL : cyc c ⊆ L) (hall : ∀ e ∈ L, ∀ a ∈ e, a ∈ c) (v : V) : NotCut L v := by
  intro K M hKM hs
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨e, heK, hve⟩, ⟨f, hfM, hvf⟩⟩ := hcon
  have hKL : ∀ g ∈ K, g ∈ L := fun g hg => by
    rw [← hKM]
    exact Finset.mem_union_left _ hg
  have hML : ∀ g ∈ M, g ∈ L := fun g hg => by
    rw [← hKM]
    exact Finset.mem_union_right _ hg
  have hoth : ∀ g ∈ L, v ∈ g → ∃ a, a ≠ v ∧ a ∈ c ∧ a ∈ g := by
    intro g hg hvg
    refine ⟨Sym2.Mem.other hvg, fun h => hL g hg ?_, hall g hg _ (Sym2.other_mem hvg),
      Sym2.other_mem hvg⟩
    have h2 := Sym2.other_spec hvg
    rw [h] at h2
    rw [← h2]
    exact Sym2.mk_isDiag_iff.2 rfl
  obtain ⟨a, hav, hac, hae⟩ := hoth e (hKL e heK) hve
  obtain ⟨b, hbv, hbc, hbf⟩ := hoth f (hML f hfM) hvf
  have hvc : v ∈ c := hall e (hKL e heK) v hve
  obtain ⟨k, t, hrot⟩ := exists_rotate_eq_cons hvc
  have hc' : IsCycleList (v :: t) := by
    rw [← hrot]
    exact (isCycleList_rotate k).2 hc
  have hcyc : cyc (v :: t) = cyc c := by
    rw [← hrot]
    exact cyc_rotate c k
  have hmem : ∀ x ∈ c, x ≠ v → x ∈ t := fun x hx hxv => by
    have : x ∈ c.rotate k := List.mem_rotate.2 hx
    rw [hrot, List.mem_cons] at this
    exact this.resolve_left hxv
  obtain ⟨hnd, hlen⟩ := isCycleList_iff.1 hc'
  have hvt : v ∉ t := (List.nodup_cons.1 hnd).1
  obtain ⟨b0, r, rfl⟩ : ∃ b0 r, t = b0 :: r := by
    cases t with
    | nil => simp at hlen
    | cons b0 r => exact ⟨b0, r, rfl⟩
  have hpe : ∀ g ∈ pe (b0 :: r),
      g ∈ K.filter (fun g => v ∉ g) ∪ M.filter (fun g => v ∉ g) := by
    intro g hg
    have hgL : g ∈ L := hcL (by
      rw [← hcyc, mem_cyc, cycleEdges_cons_cons]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hg))
    have hvg : v ∉ g := fun h => hvt (mem_of_mem_pe hg h)
    rw [← hKM] at hgL
    rcases Finset.mem_union.1 hgL with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hvg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hvg⟩)
  have hsep' : ∀ g ∈ K.filter (fun g => v ∉ g), ∀ g' ∈ M.filter (fun g => v ∉ g),
      ∀ x ∈ g, x ∉ g' := by
    intro g hg g' hg' x hxg hxg'
    have := hs g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1 x hxg hxg'
    rw [this] at hxg
    exact (Finset.mem_filter.1 hg).2 hxg
  have h2 : 2 ≤ (b0 :: r).length := by
    simp only [List.length_cons] at hlen ⊢
    omega
  rcases pe_one_side hsep' _ hpe with h | h
  · obtain ⟨g, hg, hbg⟩ := exists_pe_of_mem _ b (hmem b hbc hbv) h2
    exact hbv (hs g (Finset.mem_filter.1 (h g hg)).1 f hfM b hbg hbf)
  · obtain ⟨g, hg, hag⟩ := exists_pe_of_mem _ a (hmem a hac hav) h2
    exact hav (hs e heK g (Finset.mem_filter.1 (h g hg)).1 a hae hag)

end A215Full

section A215Main

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.15** (`n` odd), in full. The switch of `asym_2_15` (origin `y` and terminus `z`
both neighbours of `v`), with the degree part, and the component counts:
(i) if `u` and `v` are adjacent in `L`, `L'` has as many non-trivial components as `L`;
(ii) if `deg_L(u) = 0` and `v` is not a cut-vertex of `L`, the same;
(iii) if `deg_L(u) = 0`, `L'` has as many non-trivial components as `L`, or one more. -/
theorem asym_2_15_full {P : List (List V)} (hP : IsPacking (completeEdges V) P) {u v : V}
    (hdeg : deg (leave (completeEdges V) P) u + 2 ≤ deg (leave (completeEdges V) P) v) :
    ∃ (P' : List (List V)) (y z : V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ u ∧ x ≠ v} P P' ∧
      y ≠ z ∧ y ≠ u ∧ z ≠ u ∧ y ≠ v ∧ z ≠ v ∧
      s(v, y) ∈ leave (completeEdges V) P ∧ s(v, z) ∈ leave (completeEdges V) P ∧
      s(u, y) ∉ leave (completeEdges V) P ∧ s(u, z) ∉ leave (completeEdges V) P ∧
      leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
        {s(u, y), s(v, y), s(u, z), s(v, z)} ∧
      deg (leave (completeEdges V) P') u = deg (leave (completeEdges V) P) u + 2 ∧
      deg (leave (completeEdges V) P') v + 2 = deg (leave (completeEdges V) P) v ∧
      (∀ x, x ≠ u → x ≠ v →
        deg (leave (completeEdges V) P') x = deg (leave (completeEdges V) P) x) ∧
      -- (i)
      (s(u, v) ∈ leave (completeEdges V) P → ∀ k, NComp (leave (completeEdges V) P) k →
        NComp (leave (completeEdges V) P') k) ∧
      -- (ii)
      (deg (leave (completeEdges V) P) u = 0 → NotCut (leave (completeEdges V) P) v →
        ∀ k, NComp (leave (completeEdges V) P) k → NComp (leave (completeEdges V) P') k) ∧
      -- (iii)
      (deg (leave (completeEdges V) P) u = 0 → ∀ k, NComp (leave (completeEdges V) P) k →
        NComp (leave (completeEdges V) P') k ∨ NComp (leave (completeEdges V) P') (k + 1)) := by
  have huv : u ≠ v := by
    rintro rfl
    omega
  obtain ⟨P', y, z, hP', hlen, heq, hyz, hyu, hzu, hyv, hzv, hvy, hvz, huy, huz, hL', hd1, hd2,
    hd3⟩ := asym_2_15 hP hdeg
  have hiso : deg (leave (completeEdges V) P) u = 0 → ∀ e ∈ leave (completeEdges V) P, u ∉ e :=
    fun h0 e he hue => by
      have := deg_pos_iff.2 ⟨e, he, hue⟩
      omega
  refine ⟨P', y, z, hP', hlen, heq, hyz, hyu, hzu, hyv, hzv, hvy, hvz, huy, huz, hL', hd1, hd2,
    hd3, fun huvL k hk => ?_, fun h0 hnc k hk => ?_, fun h0 k hk => ?_⟩
  · rw [hL']
    exact ncomp_switch_adj hvy hvz huy huz huv hyu hzu huvL hk
  · rw [hL']
    exact ncomp_switch_notCut hvy hvz huy huz (hiso h0) hnc hk
  · rw [hL']
    exact ncomp_switch_iso hvy hvz huy huz (hiso h0) hk

end A215Main

end EF

end Alspach
