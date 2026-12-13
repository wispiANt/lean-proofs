module

public import Alspach.AsymRing
public import Alspach.AsymEquit

@[expose] public section

/-!
# Asym Lemma 2.14 (one vertex of degree 4), `n` odd

Bryant-Horsley 2010, Lemma 2.14 (p. 1265): `e = m₁ + m₂`, `m₁, m₂ ≥ max(3, k + 1)`, and an
`(M)*`-packing of `K_n` has a leave `L` of size `e` with exactly one vertex of degree 4, every
other vertex of degree 0 or 2, exactly `k` non-trivial components, and (`k = 1` and the component
an odd 2-chain) ⇒ `m₁`, `m₂` both odd. Then there is an `(M, m₁, m₂)*`-decomposition of `K_n`.

V's `U`-local form (V Lemma 26, used by V §5): the leave lies in `U` (`LeaveIn U P`); the
decomposition is equivalent to `P` off `U` and its two new cycles lie in `U`. No `e ≤ n + 1`
hypothesis: the degree condition gives `e ≤ |U| + 1` (`card_le_U`), which is what 2.12 needs.

## Route (the paper's)
* `L` is a 2-chain `H` plus `k - 1` vertex-disjoint cycles (`classify_one_deg4_ncomp`).
* Case 1 (`H` not odd): put an even cycle of `H` first; Lemma 2.13 merges the cycles one by one
  (`merge_all`; the first cycle is never touched), leaving one `s`-chain, `2 ≤ s ≤ k + 1`.
  `s = 2`: Lemma 2.8 (first cycle even); `s ≥ 3`: Lemma 2.12 (`finish`).
* Case 2 (`H` odd). `k = 1`: Lemma 2.8 with the hypothesis. A cycle `C` of odd length: one 2.13
  step gives a 3-chain (then merge and 2.12) or a mixed 2-chain (swap it, then Case 1).
  `C` even: the `(u, w)`-switch of Lemma 2.15 (`u ∈ C`, `w` the degree-4 vertex, origin and
  terminus neighbours of `w`). Both neighbours on one cycle of `H` (`same_case`): that cycle moves
  to `u`; both on different cycles (`diff_case`): the two cycles join into one through `u`. In
  both cases `C` heads a 2-chain at `u`, so we finish as in Case 1 with `C` (even) first.

New leaves are identified by `RG.eq_of_sub_card`: the new leave lies in the new edge list, and both
have `e` elements.

Main results: `asym_2_14_local`, `asym_2_14`.
-/

namespace Alspach

namespace OD4

open Finset

section Shape

variable {V : Type*} [DecidableEq V]

/-- The leave is a chain `A` (junctions `xs`) plus vertex-disjoint cycles `B` avoiding it. -/
structure Shape (L : Finset (Sym2 V)) (A : List (List V)) (xs : List V) (B : List (List V)) :
    Prop where
  chain : IsChainSeq A xs
  hcyc : ∀ c ∈ B, IsCycleList c
  vd : VDisj B
  off : ∀ c ∈ B, ∀ a ∈ c, ∀ D ∈ A, a ∉ D
  eq : L = cycs A ∪ cycs B

theorem mem_of_mem_cycs {A : List (List V)} {e : Sym2 V} (he : e ∈ cycs A) {a : V} (ha : a ∈ e) :
    ∃ D ∈ A, a ∈ D := by
  obtain ⟨D, hD, heD⟩ := mem_cycs.1 he
  exact ⟨D, hD, mem_of_mem_cycleEdges heD ha⟩

theorem nodup_edgesOf_vdisj {B : List (List V)} (hc : ∀ c ∈ B, IsCycleList c) (hv : VDisj B) :
    (edgesOf B).Nodup :=
  nodup_edgesOf_of_meet hc (List.Pairwise.imp (fun h a ha _ _ had _ => absurd had (h a ha)) hv)

theorem card_shape {L : Finset (Sym2 V)} {A : List (List V)} {xs : List V} {B : List (List V)}
    (hS : Shape L A xs B) : L.card = (A.map List.length).sum + (B.map List.length).sum := by
  rw [hS.eq, Finset.card_union_of_disjoint, card_cycs hS.chain.nodup_edgesOf,
    card_cycs (nodup_edgesOf_vdisj hS.hcyc hS.vd)]
  rw [Finset.disjoint_left]
  intro e heA heB
  induction e using Sym2.ind with
  | h p q =>
  obtain ⟨D, hD, hpD⟩ := mem_of_mem_cycs heA (Sym2.mem_mk_left p q)
  obtain ⟨d, hd, hpd⟩ := mem_of_mem_cycs heB (Sym2.mem_mk_left p q)
  exact hS.off d hd p hpd D hD hpD

theorem nodup_of_count_le {N l : List V} (hN : N.Nodup) (h : ∀ b, l.count b ≤ N.count b) :
    l.Nodup :=
  List.nodup_iff_count_le_one.2 fun b => (h b).trans (List.nodup_iff_count_le_one.1 hN b)

/-- A 2-chain read the other way round. -/
theorem isChainSeq_swap2 {c d : List V} {x0 : V} (h : IsChainSeq [c, d] [x0]) :
    IsChainSeq [d, c] [x0] := by
  refine ⟨by simp, fun e he => h.isCycle e ?_, by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    tauto
  · intro i hi y
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have := h.meet 0 (by simp) y
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this ⊢
    rw [← this]
    exact and_comm
  · intro i j hj hij
    exfalso
    simp at hj
    omega
  · intro i hi
    exfalso
    simp at hi

theorem cycs_swap2 (c d : List V) : cycs [d, c] = cycs [c, d] := by
  simp only [cycs_cons, cycs_nil, Finset.union_empty]
  exact Finset.union_comm _ _

theorem shape_swap {L : Finset (Sym2 V)} {c d : List V} {x0 : V} {B : List (List V)}
    (hS : Shape L [c, d] [x0] B) : Shape L [d, c] [x0] B := by
  refine ⟨isChainSeq_swap2 hS.chain, hS.hcyc, hS.vd, ?_, by rw [cycs_swap2]; exact hS.eq⟩
  intro b hb a ha D hD
  exact hS.off b hb a ha D (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hD ⊢; tauto)

theorem len_head {A A1 : List (List V)} {c : List V} (h2 : 2 ≤ A.length)
    (h : A1.map List.length = A.map List.length ++ [c.length] ∨
      ∃ A0 As, A = A0 ++ [As] ∧
        A1.map List.length = A0.map List.length ++ [As.length + c.length]) :
    A.length ≤ A1.length ∧ A1.length ≤ A.length + 1 ∧
      (A1.map List.length).head? = (A.map List.length).head? := by
  rcases h with h | ⟨A0, As, rfl, h⟩
  · have hl := congrArg List.length h
    simp only [List.length_map, List.length_append, List.length_singleton] at hl
    obtain ⟨D, A', rfl⟩ : ∃ D A', A = D :: A' := by
      cases A with
      | nil => simp at h2
      | cons D A' => exact ⟨D, A', rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [h]
    simp
  · have hl := congrArg List.length h
    simp only [List.length_map, List.length_append, List.length_singleton] at hl h2
    obtain ⟨D, A', rfl⟩ : ∃ D A', A0 = D :: A' := by
      cases A0 with
      | nil => simp at h2
      | cons D A' => exact ⟨D, A', rfl⟩
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [h]
    simp

end Shape

section Merge

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem mem_U_of_cyc {U : Set V} {P : List (List V)} (hU : LeaveIn U P) {D : List V}
    (hD : IsCycleList D) (hsub : cyc D ⊆ leave (completeEdges V) P) : ∀ a ∈ D, a ∈ U :=
  Loc.mem_of_leaveIn hU hD fun e he => hsub (mem_cyc.2 he)

/-- One Lemma 2.13 step: the first cycle of `B` is merged into the chain. -/
theorem merge_step (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {A : List (List V)} {xs : List V} {c : List V} {B : List (List V)}
    (hS : Shape (leave (completeEdges V) P) A xs (c :: B)) :
    ∃ (P' A' : List (List V)) (xs' : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      Shape (leave (completeEdges V) P') A' xs' B ∧
      (A'.map List.length = A.map List.length ++ [c.length] ∨
        ∃ A0 As, A = A0 ++ [As] ∧
          A'.map List.length = A0.map List.length ++ [As.length + c.length]) := by
  have hc : IsCycleList c := hS.hcyc c (by simp)
  have hvd := List.pairwise_cons.1 hS.vd
  have hL : leave (completeEdges V) P = cycs A ∪ cyc c ∪ cycs B := by
    rw [hS.eq, cycs_cons, Finset.union_assoc]
  have hcA : ∀ a ∈ c, ∀ D ∈ A, a ∉ D := hS.off c (by simp)
  have hR : ∀ e ∈ cycs B, ∀ a ∈ e, a ∉ c ∧ ∀ D ∈ A, a ∉ D := by
    intro e he a ha
    obtain ⟨d, hd, had⟩ := mem_of_mem_cycs he ha
    exact ⟨fun hac => hvd.1 d hd a hac had, hS.off d (List.mem_cons_of_mem _ hd) a had⟩
  obtain ⟨A0, As, hAeq, P', A', x', u, y, hu, hy, hP', hl, hE, hA', hL', hV', hlen⟩ :=
    asym_2_13 hP hS.chain hc hL hcA hR
  have hcU : ∀ a ∈ c, a ∈ U := mem_U_of_cyc hU hc (by
    rw [hL]
    exact fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he))
  have hAU : ∀ D ∈ A, ∀ a ∈ D, a ∈ U := fun D hD => mem_U_of_cyc hU (hS.chain.isCycle D hD)
    (by rw [hS.eq]; exact fun e he => Finset.mem_union_left _ (cyc_subset_cycs hD he))
  have hyU : y ∈ U := hAU As (by rw [hAeq]; simp) y hy
  refine ⟨P', A', x', hP', hl, Loc.equivOff_of_switch (hcU u hu) hyU hE, ?_,
    ⟨hA', fun d hd => hS.hcyc d (List.mem_cons_of_mem _ hd), hvd.2, ?_, hL'⟩, ?_⟩
  · intro e he a ha
    rw [hL'] at he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨D, hD, haD⟩ := mem_of_mem_cycs h ha
      rcases hV' D hD a haD with h1 | ⟨D0, hD0, h2⟩
      · exact hcU a h1
      · exact hAU D0 hD0 a h2
    · exact hU e (by rw [hL]; exact Finset.mem_union_right _ h) a ha
  · intro d hd a had D hD haD
    rcases hV' D hD a haD with h1 | ⟨D0, hD0, h2⟩
    · exact hvd.1 d hd a h1 had
    · exact hS.off d (List.mem_cons_of_mem _ hd) a had D0 hD0 h2
  · rcases hlen with h | h
    · exact Or.inl h
    · exact Or.inr ⟨A0, As, hAeq, h⟩

/-- Lemma 2.13 repeatedly: all of `B` is merged; the first cycle of the chain is kept. -/
theorem merge_all (U : Set V) : ∀ (B : List (List V)) (P A : List (List V)) (xs : List V),
    IsPacking (completeEdges V) P → LeaveIn U P → Shape (leave (completeEdges V) P) A xs B →
    ∃ (P' A' : List (List V)) (xs' : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      IsChainSeq A' xs' ∧ leave (completeEdges V) P' = cycs A' ∧
      A.length ≤ A'.length ∧ A'.length ≤ A.length + B.length ∧
      (A'.map List.length).head? = (A.map List.length).head?
  | [], P, A, xs, hP, hU, hS =>
    ⟨P, A, xs, hP, rfl, EquivOn.refl, hU, hS.chain,
      by rw [hS.eq, cycs_nil, Finset.union_empty], le_rfl, by simp, rfl⟩
  | c :: B, P, A, xs, hP, hU, hS => by
    obtain ⟨P1, A1, x1, hP1, hl1, hE1, hU1, hS1, hlen⟩ := merge_step U hP hU hS
    obtain ⟨P2, A2, x2, hP2, hl2, hE2, hU2, hA2, hL2, g1, g2, g3⟩ := merge_all U B P1 A1 x1 hP1 hU1 hS1
    obtain ⟨k1, k2, k3⟩ := len_head hS.chain.two_le hlen
    refine ⟨P2, A2, x2, hP2, hl2.trans hl1, hE1.trans hE2, hU2, hA2, hL2, by omega,
      by simp only [List.length_cons, List.length_nil]; omega, g3.trans k3⟩

end Merge

section Finish

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The last step of 2.14: one `s`-chain left, `2 ≤ s ≤ m₁, m₂`. Lemma 2.8 or Lemma 2.12. -/
theorem finish (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {A : List (List V)} {xs : List V} (hA : IsChainSeq A xs)
    (hL : leave (completeEdges V) P = cycs A) {m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hs1 : A.length ≤ m₁) (hs2 : A.length ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂) (he : m₁ + m₂ ≤ U.card + 1)
    (hodd : ∀ p q, A.map List.length = [p, q] → p % 2 = 1 → q % 2 = 1 →
      m₁ % 2 = 1 ∧ m₂ % 2 = 1) :
    DecLoc (↑U : Set V) P m₁ m₂ := by
  have h2le := hA.two_le
  by_cases hA2 : A.length = 2
  · obtain ⟨c, d, rfl⟩ : ∃ c d, A = [c, d] := by
      rcases A with _ | ⟨c, _ | ⟨d, _ | ⟨e, A⟩⟩⟩
      · first | (simp at hA2; done) | (simp at hA2; omega)
      · first | (simp at hA2; done) | (simp at hA2; omega)
      · exact ⟨c, d, rfl⟩
      · first | (simp at hA2; done) | (simp at hA2; omega)
    have hC : IsChain (leave (completeEdges V) P) [c.length, d.length] := ⟨[c, d], xs, hA, rfl, hL⟩
    have hsum : m₁ + m₂ = c.length + d.length := by
      rw [← hcard, hL, card_cycs hA.nodup_edgesOf]
      simp
    exact asym_2_8_local (↑U) hP hU h1 h2 hsum (hodd _ _ rfl) hC
  · have h3 : 3 ≤ A.length := by omega
    have hH : IsSChain (leave (completeEdges V) P) A.length :=
      ⟨A.map List.length, by simp, A, xs, hA, rfl, hL⟩
    exact RG.asym_2_12_local U hP hU h3 hs1 hs2 hcard he hH

/-- From a chain-plus-cycles leave: merge (2.13), then `finish`. The first cycle is even, or the
chain already has at least three cycles. -/
theorem conclude (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {A : List (List V)} {xs : List V} {B : List (List V)}
    (hS : Shape (leave (completeEdges V) P) A xs B) {m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hs1 : A.length + B.length ≤ m₁) (hs2 : A.length + B.length ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂) (he : m₁ + m₂ ≤ U.card + 1)
    (hpar : (∀ a ∈ (A.map List.length).head?, a % 2 = 0) ∨ 3 ≤ A.length) :
    DecLoc (↑U : Set V) P m₁ m₂ := by
  obtain ⟨P', A', xs', hP', hl, hE, hU', hA', hL', g1, g2, g3⟩ := merge_all (↑U) B P A xs hP hU hS
  refine decLoc_step hl hE (finish U hP' hU' hA' hL' h1 h2 (by omega) (by omega)
    (by rw [RG.card_leave_eq hP hP' hl]; exact hcard) he ?_)
  intro p q hpq hp hq
  exfalso
  rcases hpar with hpar | hpar
  · rw [hpq] at g3
    have := hpar p (by rw [← g3]; simp)
    omega
  · have := congrArg List.length hpq
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    omega

/-- The degree condition bounds the leave: `e ≤ |U| + 1` (Asym 2.14, proof: "the conditions of
the lemma imply that `e ≤ n + 1`"). -/
theorem card_le_U (U : Finset V) {L : Finset (Sym2 V)} (hL : NoLoop L)
    (hU : ∀ e ∈ L, ∀ x ∈ e, x ∈ U) {w : V} (hw : deg L w = 4)
    (h02 : ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2) : L.card ≤ U.card + 1 := by
  have hs := sum_deg L hL
  have hoff : ∀ v ∉ U, deg L v = 0 := by
    intro v hv
    by_contra h
    obtain ⟨e, he, hve⟩ := deg_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact hv (hU e he v hve)
  have hwU : w ∈ U := by
    by_contra hwU
    have := hoff w hwU
    omega
  have h1 : ∑ v ∈ U, deg L v = ∑ v, deg L v :=
    Finset.sum_subset (Finset.subset_univ U) (fun v _ hv => hoff v hv)
  have h2 : ∑ v ∈ U, deg L v ≤ ∑ v ∈ U, (2 + if v = w then 2 else 0) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v = w
    · subst hv
      simp [hw]
    · rcases h02 v hv with h | h <;> simp [hv, h]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq', hwU,
    ite_true] at h2
  omega

end Finish

section Switch

variable {V : Type*} [DecidableEq V]

theorem mem_cyc_cons2 {w a : V} {r : List V} {e : Sym2 V} :
    e ∈ cyc (w :: a :: r) ↔ e = s(w, a) ∨ e ∈ pe (a :: (r ++ [w])) := by
  rw [CL.mem_cyc_cons, List.cons_append, pe_cons_cons, List.mem_cons]

/-- The edges of the joined cycle `u, a, …, w, …, b` (`diff_case`). -/
theorem mem_cyc_diff {u a w b : V} {Xr Yr : List V} {e : Sym2 V} :
    e ∈ cyc (u :: (a :: Xr ++ w :: (b :: Yr).reverse)) ↔
      e = s(u, a) ∨ e ∈ pe (a :: (Xr ++ [w])) ∨ e ∈ pe (b :: (Yr ++ [w])) ∨ e = s(b, u) := by
  have h1 : u :: (a :: Xr ++ w :: (b :: Yr).reverse) =
      u :: ((a :: Xr ++ w :: Yr.reverse) ++ [b]) := by simp
  have h2 : pe (u :: ((a :: Xr ++ w :: Yr.reverse) ++ [b])) =
      s(u, a) :: (pe (a :: (Xr ++ [w])) ++ pe (w :: (Yr.reverse ++ [b]))) := by
    rw [show u :: ((a :: Xr ++ w :: Yr.reverse) ++ [b]) =
        u :: a :: (Xr ++ w :: (Yr.reverse ++ [b])) by simp, pe_cons_cons,
      show a :: (Xr ++ w :: (Yr.reverse ++ [b])) = (a :: Xr) ++ w :: (Yr.reverse ++ [b]) by simp,
      pe_append]
    simp
  have h3 : w :: (Yr.reverse ++ [b]) = (b :: (Yr ++ [w])).reverse := by simp
  rw [h1, mem_cyc_snoc, h2, List.mem_cons, List.mem_append, h3, CL.mem_pe_rev]
  tauto

theorem mem4_1 {A B C D : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ A) : e ∈ A ∪ B ∪ C ∪ D := by
  simp [h]

theorem mem4_2 {A B C D : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ B) : e ∈ A ∪ B ∪ C ∪ D := by
  simp [h]

theorem quad_comm (p q r t : Sym2 V) :
    ({p, q, r, t} : Finset (Sym2 V)) = {r, t, p, q} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Switch

section Cases

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The new leave is `C` heading a 2-chain at `u` plus cycles `B1`. -/
theorem assemble {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hl : P'.map List.length = P.map List.length)
    {u : V} {c' Z : List V} {B1 : List (List V)}
    (hnd : (c' ++ u :: Z).Nodup) (hc' : 2 ≤ c'.length) (hZ : 2 ≤ Z.length)
    (hBc : ∀ d ∈ B1, IsCycleList d) (hvd : VDisj B1)
    (hoff : ∀ d ∈ B1, ∀ v ∈ d, v ∉ c' ++ u :: Z)
    (hsub : leave (completeEdges V) P' ⊆ cycs (chain2 c' u Z ++ B1))
    (hlen : c'.length + 1 + (Z.length + 1) + (B1.map List.length).sum ≤
      (leave (completeEdges V) P).card) :
    Shape (leave (completeEdges V) P') (chain2 c' u Z) [u] B1 := by
  refine ⟨isChainSeq_chain2 hnd hc' hZ, hBc, hvd, ?_, ?_⟩
  · intro d hd v hv D hD hvD
    apply hoff d hd v hv
    simp only [chain2, List.mem_cons, List.not_mem_nil, or_false] at hD
    simp only [List.mem_append, List.mem_cons]
    rcases hD with rfl | rfl
    · simp only [List.mem_append, List.mem_singleton] at hvD; tauto
    · simp only [List.mem_cons] at hvD; tauto
  · have hc := RG.card_leave_eq hP hP' hl
    obtain ⟨h, -⟩ := RG.eq_of_sub_card hsub (by
      rw [length_edgesOf]
      simp only [chain2, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil]
      omega)
    rw [h, ← cycs_append]
    try rfl

/-- Case 2b, both neighbours on one cycle `w, a, …, b` of `H`: that cycle moves to `u`. -/
theorem same_case {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hl : P'.map List.length = P.map List.length)
    {u w a b : V} {Xm Y c' : List V} {B' : List (List V)}
    (hnd : (w :: ((a :: (Xm ++ [b])) ++ Y)).Nodup) (hY : 2 ≤ Y.length)
    (hc : IsCycleList (u :: c'))
    (hcS : ∀ v ∈ u :: c', v ∉ w :: ((a :: (Xm ++ [b])) ++ Y))
    (hBc : ∀ d ∈ B', IsCycleList d) (hvd : VDisj ((u :: c') :: B'))
    (hBS : ∀ d ∈ B', ∀ v ∈ d, v ∉ w :: ((a :: (Xm ++ [b])) ++ Y))
    (hL : leave (completeEdges V) P =
      cyc (w :: a :: (Xm ++ [b])) ∪ cyc (w :: Y) ∪ cyc (u :: c') ∪ cycs B')
    (hcard : (leave (completeEdges V) P).card =
      (Xm.length + 3) + (Y.length + 1) + (c'.length + 1) + (B'.map List.length).sum)
    (hL' : leave (completeEdges V) P' =
      symmDiff (leave (completeEdges V) P) {s(u, a), s(w, a), s(u, b), s(w, b)}) :
    Shape (leave (completeEdges V) P') (chain2 c' u (a :: (Xm ++ [b]))) [u] ((w :: Y) :: B') := by
  have hvd' := List.pairwise_cons.1 hvd
  have hN : ((u :: c') ++ (w :: ((a :: (Xm ++ [b])) ++ Y))).Nodup :=
    List.nodup_append.2 ⟨hc.1, hnd, fun p hp q hq hpq => hcS p hp (by rw [hpq]; exact hq)⟩
  have hnd' := List.nodup_cons.1 hnd
  have hwY : IsCycleList (w :: Y) :=
    ⟨List.nodup_cons.2 ⟨fun h => hnd'.1 (List.mem_append_right _ h),
      (List.nodup_append.1 hnd'.2).2.1⟩, by simp only [List.length_cons, List.length_nil]; omega⟩
  have hc2 : 2 ≤ c'.length := by have := hc.2; simp only [List.length_cons, List.length_nil] at this; omega
  refine assemble hP hP' hl (nodup_of_count_le hN fun v => ?_) hc2
    (by simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil]; omega)
    (fun d hd => ?_) ?_ ?_ ?_ (by simp only [List.map_cons, List.sum_cons, List.length_cons,
      List.length_append, List.length_singleton, List.length_nil]; omega)
  · simp only [List.count_append, List.count_cons, List.count_nil]
    split_ifs <;> omega
  · rcases List.mem_cons.1 hd with rfl | hd
    · exact hwY
    · exact hBc d hd
  · refine List.pairwise_cons.2 ⟨fun d hd v hv hvd0 => hBS d hd v hvd0 (by
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)), hvd'.2⟩
  · intro d hd v hv hvc
    have hvc' : v ∈ u :: c' ∨ v ∈ a :: (Xm ++ [b]) := by
      simp only [List.mem_append, List.mem_cons] at hvc ⊢
      tauto
    rcases List.mem_cons.1 hd with rfl | hd
    · -- `v` on the cycle `w :: Y`
      have hvS : v ∈ w :: ((a :: (Xm ++ [b])) ++ Y) := by
        rcases List.mem_cons.1 hv with rfl | hv
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)
      rcases hvc' with h | h
      · exact hcS v h hvS
      · rw [List.nodup_cons, List.nodup_append] at hnd
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hnd.1 (List.mem_append_left _ h)
        · exact hnd.2.2.2 v h v hv rfl
    · rcases hvc' with h | h
      · exact hvd'.1 d hd v h hv
      · exact hBS d hd v hv (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  · rw [hL']
    apply RG.symmDiff_sub
    · intro e he n1 n2 n3 n4
      rw [hL] at he
      simp only [Finset.mem_union] at he
      rcases he with ((he | he) | he) | he
      · rw [mem_cyc_cons3] at he
        rcases he with rfl | he | rfl
        · exact absurd rfl n2
        · exact cyc_subset_cycs (c := u :: a :: (Xm ++ [b])) (by simp [chain2])
            (mem_cyc_cons3.2 (Or.inr (Or.inl he)))
        · exact absurd (Sym2.eq_swap) n4
      · exact cyc_subset_cycs (c := w :: Y) (by simp) he
      · exact cyc_subset_cycs (c := c' ++ [u]) (by simp [chain2]) (by rw [CL.cyc_snoc]; exact he)
      · rw [cycs_append]
        exact Finset.mem_union_right _ (by rw [cycs_cons]; exact Finset.mem_union_right _ he)
    · intro e hnot he
      rcases he with rfl | rfl | rfl | rfl
      · exact cyc_subset_cycs (c := u :: a :: (Xm ++ [b])) (by simp [chain2])
          (mem_cyc_cons3.2 (Or.inl rfl))
      · exact (hnot (by rw [hL]; exact mem4_1 (mem_cyc_cons3.2 (Or.inl rfl)))).elim
      · exact cyc_subset_cycs (c := u :: a :: (Xm ++ [b])) (by simp [chain2])
          (mem_cyc_cons3.2 (Or.inr (Or.inr Sym2.eq_swap)))
      · exact (hnot (by rw [hL]; exact mem4_1 (mem_cyc_cons3.2 (Or.inr (Or.inr Sym2.eq_swap))))).elim

/-- Case 2b, the neighbours on different cycles `w, a, …` and `w, b, …` of `H`: the two cycles
join into one cycle through `u`. -/
theorem diff_case {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hl : P'.map List.length = P.map List.length)
    {u w a b : V} {Xr Yr c' : List V} {B' : List (List V)}
    (hnd : (w :: ((a :: Xr) ++ (b :: Yr))).Nodup)
    (hc : IsCycleList (u :: c'))
    (hcS : ∀ v ∈ u :: c', v ∉ w :: ((a :: Xr) ++ (b :: Yr)))
    (hBc : ∀ d ∈ B', IsCycleList d) (hvd : VDisj ((u :: c') :: B'))
    (hBS : ∀ d ∈ B', ∀ v ∈ d, v ∉ w :: ((a :: Xr) ++ (b :: Yr)))
    (hL : leave (completeEdges V) P =
      cyc (w :: a :: Xr) ∪ cyc (w :: b :: Yr) ∪ cyc (u :: c') ∪ cycs B')
    (hcard : (leave (completeEdges V) P).card =
      (Xr.length + 2) + (Yr.length + 2) + (c'.length + 1) + (B'.map List.length).sum)
    (hL' : leave (completeEdges V) P' =
      symmDiff (leave (completeEdges V) P) {s(u, a), s(w, a), s(u, b), s(w, b)}) :
    Shape (leave (completeEdges V) P') (chain2 c' u (a :: Xr ++ w :: (b :: Yr).reverse)) [u]
      B' := by
  have hvd' := List.pairwise_cons.1 hvd
  have hN : ((u :: c') ++ (w :: ((a :: Xr) ++ (b :: Yr)))).Nodup :=
    List.nodup_append.2 ⟨hc.1, hnd, fun p hp q hq hpq => hcS p hp (by rw [hpq]; exact hq)⟩
  have hc2 : 2 ≤ c'.length := by have := hc.2; simp only [List.length_cons, List.length_nil] at this; omega
  have hZ : u :: (a :: Xr ++ w :: (b :: Yr).reverse) ∈
      chain2 c' u (a :: Xr ++ w :: (b :: Yr).reverse) ++ B' := by simp [chain2]
  refine assemble hP hP' hl (nodup_of_count_le hN fun v => ?_) hc2
    (by simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]; omega)
    hBc hvd'.2 ?_ ?_
    (by simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
        omega)
  · simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse]
    split_ifs <;> omega
  · intro d hd v hv hvc
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hvc
    rcases hvc with h | rfl | h
    · exact hvd'.1 d hd v (List.mem_cons_of_mem _ h) hv
    · exact hvd'.1 d hd v (by simp) hv
    · exact hBS d hd v hv (by simp only [List.mem_cons, List.mem_append]; tauto)
  · rw [hL']
    apply RG.symmDiff_sub
    · intro e he n1 n2 n3 n4
      rw [hL] at he
      simp only [Finset.mem_union] at he
      rcases he with ((he | he) | he) | he
      · rw [mem_cyc_cons2] at he
        rcases he with rfl | he
        · exact absurd rfl n2
        · exact cyc_subset_cycs hZ (mem_cyc_diff.2 (Or.inr (Or.inl he)))
      · rw [mem_cyc_cons2] at he
        rcases he with rfl | he
        · exact absurd rfl n4
        · exact cyc_subset_cycs hZ (mem_cyc_diff.2 (Or.inr (Or.inr (Or.inl he))))
      · exact cyc_subset_cycs (c := c' ++ [u]) (by simp [chain2]) (by rw [CL.cyc_snoc]; exact he)
      · rw [cycs_append]
        exact Finset.mem_union_right _ he
    · intro e hnot he
      rcases he with rfl | rfl | rfl | rfl
      · exact cyc_subset_cycs hZ (mem_cyc_diff.2 (Or.inl rfl))
      · exact (hnot (by rw [hL]; exact mem4_1 (mem_cyc_cons2.2 (Or.inl rfl)))).elim
      · exact cyc_subset_cycs hZ (mem_cyc_diff.2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact (hnot (by rw [hL]; exact mem4_2 (mem_cyc_cons2.2 (Or.inl rfl)))).elim

end Cases

section Nbr

variable {V : Type*} [DecidableEq V]

theorem side {x y : List V} {w v : V} {B : List (List V)} {L : Finset (Sym2 V)}
    (hL : L = cycs (chain2 x w y) ∪ cycs B) (hoff : ∀ c ∈ B, ∀ a ∈ c, a ∉ x ++ w :: y)
    (h : s(w, v) ∈ L) : s(w, v) ∈ cyc (w :: x) ∨ s(w, v) ∈ cyc (w :: y) := by
  rw [hL] at h
  rcases Finset.mem_union.1 h with h | h
  · rw [chain2, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, CL.cyc_snoc] at h
    exact Finset.mem_union.1 h
  · exfalso
    obtain ⟨d, hd, hwd⟩ := mem_of_mem_cycs h (Sym2.mem_mk_left w v)
    exact hoff d hd w hwd (by simp)

theorem snoc_of_cons {a b : V} {r r' : List V} (h : a :: r = r' ++ [b]) (hl : 1 ≤ r.length) :
    ∃ m, r = m ++ [b] := by
  cases r' with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rw [h.2] at hl
    simp at hl
  | cons a' m =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨m, h.2⟩

theorem same_form {w a b : V} {x : List V} (hnd : (w :: x).Nodup) (hx : 2 ≤ x.length)
    (ha : s(w, a) ∈ cyc (w :: x)) (hb : s(w, b) ∈ cyc (w :: x)) (hab : a ≠ b) :
    ∃ m, x = a :: (m ++ [b]) ∨ x = b :: (m ++ [a]) := by
  have hne : x ≠ [] := by rintro rfl; simp at hx
  rcases RG.nbr_split hnd hne (mem_cyc.1 ha) with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases RG.nbr_split hnd hne (mem_cyc.1 hb) with ⟨r', h⟩ | ⟨r', h⟩
  · simp only [List.cons.injEq] at h
    exact absurd h.1 hab
  · obtain ⟨m, rfl⟩ := snoc_of_cons h (by simp only [List.length_cons, List.length_nil] at hx; omega)
    exact ⟨m, Or.inl rfl⟩
  · have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hl hx
    obtain ⟨m, hm⟩ := snoc_of_cons h.symm (by omega)
    exact ⟨m, Or.inr (by rw [h, hm])⟩
  · have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact absurd this hab

theorem head_form {w v : V} {x : List V} (hnd : (w :: x).Nodup) (hx : x ≠ [])
    (h : s(w, v) ∈ cyc (w :: x)) :
    ∃ r, cyc (w :: v :: r) = cyc (w :: x) ∧ (v :: r).Perm x := by
  rcases RG.nbr_split hnd hx (mem_cyc.1 h) with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r, rfl, List.Perm.refl _⟩
  · refine ⟨r.reverse, ?_, ?_⟩
    · rw [show v :: r.reverse = (r ++ [v]).reverse by simp, CL.cyc_cons_reverse]
    · rw [show v :: r.reverse = (r ++ [v]).reverse by simp]
      exact List.reverse_perm _

end Nbr

section Main

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option maxHeartbeats 1000000 in
/-- **Asym Lemma 2.14, `U`-local** (V Lemma 26), `n` odd. `m₁, m₂ ≥ max(3, k + 1)`; the leave
`L` of `P` has `m₁ + m₂` edges, lies in `U`, has exactly one vertex `w` of degree 4 and every other
vertex of degree 0 or 2, exactly `k` non-trivial components, and if `k = 1` and `L` is an odd
2-chain then `m₁`, `m₂` are both odd. Then there is an `(M, m₁, m₂)*`-decomposition
`Q ++ [D₁, D₂]` with `D₁`, `D₂` in `U`, `Q` equivalent to `P` off `U`. -/
theorem asym_2_14_local (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {k m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hk1 : k + 1 ≤ m₁) (hk2 : k + 1 ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂) {w : V}
    (hw : deg (leave (completeEdges V) P) w = 4)
    (h02 : ∀ v, v ≠ w →
      deg (leave (completeEdges V) P) v = 0 ∨ deg (leave (completeEdges V) P) v = 2)
    (hk : NComp (leave (completeEdges V) P) k)
    (hodd : k = 1 → ∀ as, IsChain (leave (completeEdges V) P) as → ChainOdd as →
      m₁ % 2 = 1 ∧ m₂ % 2 = 1) :
    DecLoc (↑U : Set V) P m₁ m₂ := by
  obtain ⟨x, y, B, hnd, hch, hBc, hvd, hoff, hLe, hBk⟩ :=
    classify_one_deg4_ncomp (noLoop_leave P) hw h02 hk
  have hUf : ∀ e ∈ leave (completeEdges V) P, ∀ a ∈ e, a ∈ U :=
    fun e he a ha => Finset.mem_coe.1 (hU e he a ha)
  have he : m₁ + m₂ ≤ U.card + 1 := by rw [← hcard]; exact card_le_U U (noLoop_leave P) hUf hw h02
  have hoff' : ∀ c ∈ B, ∀ a ∈ c, ∀ D ∈ chain2 x w y, a ∉ D := by
    intro c hc a ha D hD haD
    apply hoff c hc a ha
    simp only [chain2, List.mem_cons, List.not_mem_nil, or_false] at hD
    simp only [List.mem_append, List.mem_cons]
    rcases hD with rfl | rfl
    · simp only [List.mem_append, List.mem_singleton] at haD; tauto
    · simp only [List.mem_cons] at haD; tauto
  have hS0 : Shape (leave (completeEdges V) P) (chain2 x w y) [w] B :=
    ⟨hch, hBc, hvd, hoff', hLe⟩
  have hcL := card_shape hS0
  simp only [chain2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hcL
  have hx2 : 2 ≤ x.length := by
    have := (hch.isCycle (x ++ [w]) (by simp [chain2])).2
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hy2 : 2 ≤ y.length := by
    have := (hch.isCycle (w :: y) (by simp [chain2])).2
    simp only [List.length_cons, List.length_nil] at this
    omega
  by_cases hp : (x.length + 1) % 2 = 0
  · -- Case 1, the first cycle `x ++ [w]` even
    exact conclude U hP hU hS0 h1 h2 (by simp [chain2]; omega) (by simp [chain2]; omega) hcard he
      (Or.inl (by simp [chain2]; omega))
  by_cases hq : (y.length + 1) % 2 = 0
  · -- Case 1, the second cycle `w :: y` even: read the chain the other way
    have hS := shape_swap (c := x ++ [w]) (d := w :: y) hS0
    exact conclude U hP hU hS h1 h2 (by simp; omega) (by simp; omega) hcard he
      (Or.inl (by simp; omega))
  -- Case 2: `H` is an odd 2-chain
  rcases B with _ | ⟨c, B'⟩
  · -- `k = 1`: Lemma 2.8 with the hypothesis
    simp only [List.length_nil] at hBk
    refine finish U hP hU hch (by rw [hLe, cycs_nil, Finset.union_empty]) h1 h2
      (by simp [chain2]; omega) (by simp [chain2]; omega) hcard he ?_
    intro p q hpq hp' hq'
    refine hodd (by omega) _ ⟨chain2 x w y, [w], hch, hpq, by
      rw [hLe, cycs_nil, Finset.union_empty]⟩ ?_
    simp [ChainOdd, hp', hq']
  simp only [List.length_cons, List.length_nil] at hBk
  have hc : IsCycleList c := hBc c (by simp)
  by_cases hcodd : c.length % 2 = 1
  · -- Case 2a: `C` odd, one 2.13 step
    obtain ⟨P1, A1, x1, hP1, hl1, hE1, hU1, hS1, hlen⟩ := merge_step (↑U) hP hU hS0
    have hcard1 : (leave (completeEdges V) P1).card = m₁ + m₂ := by
      rw [RG.card_leave_eq hP hP1 hl1]; exact hcard
    rcases hlen with h | ⟨A0, As, hA0, h⟩
    · -- a 3-chain
      have h3 : A1.length = 3 := by
        have := congrArg List.length h
        simp [chain2] at this
        omega
      exact decLoc_step hl1 hE1 (conclude U hP1 hU1 hS1 h1 h2 (by omega) (by omega) hcard1 he
        (Or.inr (by omega)))
    · -- a mixed 2-chain: swap it so that the even cycle comes first
      obtain ⟨rfl, hAs⟩ :=
        List.append_inj' (show [x ++ [w]] ++ [w :: y] = A0 ++ [As] from hA0) rfl
      obtain rfl := List.singleton_inj.1 hAs
      have hl2 : A1.length = 2 := by
        have := congrArg List.length h
        simp at this
        omega
      obtain ⟨d1, d2, rfl⟩ : ∃ d1 d2, A1 = [d1, d2] := by
        rcases A1 with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, A1⟩⟩⟩
        · first | (simp at hl2; done) | (simp at hl2; omega)
        · first | (simp at hl2; done) | (simp at hl2; omega)
        · exact ⟨d1, d2, rfl⟩
        · first | (simp at hl2; done) | (simp at hl2; omega)
      obtain ⟨x0, rfl⟩ : ∃ x0, x1 = [x0] := by
        have := hS1.chain.length_x
        rcases x1 with _ | ⟨x0, _ | ⟨x2, x1⟩⟩
        · first | (simp at this; done) | (simp at this; omega)
        · exact ⟨x0, rfl⟩
        · first | (simp at this; done) | (simp at this; omega)
      have hS2 := shape_swap hS1
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.length_cons, List.cons.injEq, List.length_nil] at h
      exact decLoc_step hl1 hE1 (conclude U hP1 hU1 hS2 h1 h2 (by simp; omega) (by simp; omega)
        hcard1 he (Or.inl (by simp [h.2.1]; omega)))
  · -- Case 2b: `C` even, the `(u, w)`-switch of Lemma 2.15
    obtain ⟨u, c', rfl⟩ : ∃ u c', c = u :: c' := by
      rcases c with _ | ⟨u, c'⟩
      · exact absurd hc.2 (by simp)
      · exact ⟨u, c', rfl⟩
    simp only [List.length_cons, List.length_nil] at hcodd
    have huH : ∀ v ∈ u :: c', v ∉ x ++ w :: y := hoff _ (by simp)
    have huw : u ≠ w := fun h => huH u (by simp) (by simp [h])
    have hdeg : deg (leave (completeEdges V) P) u + 2 ≤ deg (leave (completeEdges V) P) w := by
      rcases h02 u huw with h | h <;> omega
    obtain ⟨P', a, b, hP', hl, hE, hab, hau, hbu, haw, hbw, hwa, hwb, -, -, hL', -⟩ :=
      asym_2_15 hP hdeg
    -- membership in `U`
    have hcU : ∀ v ∈ u :: c', v ∈ (↑U : Set V) := mem_U_of_cyc hU hc (by
      rw [hLe, cycs_cons]
      exact fun e he => Finset.mem_union_right _ (Finset.mem_union_left _ he))
    have hwU : w ∈ (↑U : Set V) := hU _ hwa w (Sym2.mem_mk_left _ _)
    have haU : a ∈ (↑U : Set V) := hU _ hwa a (Sym2.mem_mk_right _ _)
    have hbU : b ∈ (↑U : Set V) := hU _ hwb b (Sym2.mem_mk_right _ _)
    have huU := hcU u (by simp)
    have hE' : EquivOff (↑U : Set V) P P' := Loc.equivOff_of_switch huU hwU hE
    have hU' : LeaveIn (↑U : Set V) P' := by
      rw [LeaveIn, hL']
      exact Loc.leaveIn_symmDiff hU (Loc.four_in huU hwU haU hbU)
    have hcard' : (leave (completeEdges V) P').card = m₁ + m₂ := by
      rw [RG.card_leave_eq hP hP' hl]; exact hcard
    -- the leave, cycle by cycle
    have hLc : leave (completeEdges V) P =
        cyc (w :: x) ∪ cyc (w :: y) ∪ cyc (u :: c') ∪ cycs B' := by
      rw [hLe, chain2, cycs_cons, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty,
        CL.cyc_snoc, Finset.union_assoc (cyc (w :: x) ∪ cyc (w :: y))]
    have hBc' : ∀ d ∈ B', IsCycleList d := fun d hd => hBc d (List.mem_cons_of_mem _ hd)
    have hBH : ∀ d ∈ B', ∀ v ∈ d, v ∉ x ++ w :: y := fun d hd => hoff d (List.mem_cons_of_mem _ hd)
    have hwx : (w :: x).Nodup := (List.nodup_cons.2 ⟨fun h => (List.nodup_append.1 hnd).2.2 w h w
      (by simp) rfl, (List.nodup_append.1 hnd).1⟩)
    have hwy : (w :: y).Nodup := (List.nodup_append.1 hnd).2.1
    have hsa := side hLe hoff hwa
    have hsb := side hLe hoff hwb
    -- the final step from the new shape
    have fin : ∀ (Z : List V) (B1 : List (List V)),
        Shape (leave (completeEdges V) P') (chain2 c' u Z) [u] B1 → B1.length ≤ B'.length + 1 →
        DecLoc (↑U : Set V) P m₁ m₂ := by
      intro Z B1 hS hB1
      exact decLoc_step hl hE' (conclude U hP' hU' hS h1 h2 (by simp [chain2]; omega)
        (by simp [chain2]; omega) hcard' he (Or.inl (by simp [chain2]; omega)))
    -- perm bookkeeping
    have hperm1 : ∀ X Y : List V, X.Perm x → Y.Perm y → (w :: (X ++ Y)).Perm (x ++ w :: y) :=
      fun X Y hX hY => ((hX.append hY).cons w).trans List.perm_middle.symm
    have hperm2 : ∀ X Y : List V, X.Perm y → Y.Perm x → (w :: (X ++ Y)).Perm (x ++ w :: y) :=
      fun X Y hX hY => ((List.perm_append_comm.trans (hY.append hX)).cons w).trans
        List.perm_middle.symm
    have hcS : ∀ S : List V, S.Perm (x ++ w :: y) → ∀ v ∈ u :: c', v ∉ S :=
      fun S hS v hv hvS => huH v hv (hS.mem_iff.1 hvS)
    have hBS : ∀ S : List V, S.Perm (x ++ w :: y) → ∀ d ∈ B', ∀ v ∈ d, v ∉ S :=
      fun S hS d hd v hv hvS => hBH d hd v hv (hS.mem_iff.1 hvS)
    have hndS : ∀ S : List V, S.Perm (x ++ w :: y) → S.Nodup := fun S hS => hS.nodup_iff.2 hnd
    have hcLc : (leave (completeEdges V) P).card =
        (x.length + 1) + (y.length + 1) + (c'.length + 1) + (B'.map List.length).sum := by
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hcL
      omega
    rcases hsa with ha | ha <;> rcases hsb with hb | hb
    · -- both on `w :: x`
      obtain ⟨m, hm | hm⟩ := same_form hwx hx2 ha hb hab
      · subst hm
        have hS := same_case hP hP' hl (hndS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          hy2 hc (hcS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _))) hBc' hvd
          (hBS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _))) hLc
          (by simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hcLc; omega) hL'
        exact fin _ _ hS (by simp)
      · subst hm
        have hS := same_case hP hP' hl (hndS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          hy2 hc (hcS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _))) hBc' hvd
          (hBS _ (hperm1 _ _ (List.Perm.refl _) (List.Perm.refl _))) hLc
          (by simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hcLc; omega) (by rw [hL', quad_comm])
        exact fin _ _ hS (by simp)
    · -- `a` on `w :: x`, `b` on `w :: y`
      obtain ⟨r1, hc1, hp1⟩ := head_form hwx (by rintro rfl; simp at hx2) ha
      obtain ⟨r2, hc2, hp2⟩ := head_form hwy (by rintro rfl; simp at hy2) hb
      have hS := diff_case hP hP' hl (hndS _ (hperm1 _ _ hp1 hp2)) hc
        (hcS _ (hperm1 _ _ hp1 hp2)) hBc' hvd (hBS _ (hperm1 _ _ hp1 hp2))
        (by rw [hc1, hc2]; exact hLc)
        (by have e1 := hp1.length_eq; have e2 := hp2.length_eq; simp only [List.length_cons, List.length_nil] at e1 e2; omega) hL'
      exact fin _ _ hS (by omega)
    · -- `a` on `w :: y`, `b` on `w :: x`
      obtain ⟨r1, hc1, hp1⟩ := head_form hwy (by rintro rfl; simp at hy2) ha
      obtain ⟨r2, hc2, hp2⟩ := head_form hwx (by rintro rfl; simp at hx2) hb
      have hS := diff_case hP hP' hl (hndS _ (hperm2 _ _ hp1 hp2)) hc
        (hcS _ (hperm2 _ _ hp1 hp2)) hBc' hvd (hBS _ (hperm2 _ _ hp1 hp2))
        (by rw [hc1, hc2, hLc, Finset.union_comm (cyc (w :: x))])
        (by have e1 := hp1.length_eq; have e2 := hp2.length_eq; simp only [List.length_cons, List.length_nil] at e1 e2; omega) hL'
      exact fin _ _ hS (by omega)
    · -- both on `w :: y`
      obtain ⟨m, hm | hm⟩ := same_form hwy hy2 ha hb hab
      · subst hm
        have hS := same_case hP hP' hl (hndS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          hx2 hc (hcS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _))) hBc' hvd
          (hBS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          (by rw [hLc, Finset.union_comm (cyc (w :: x))])
          (by simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hcLc; omega) hL'
        exact fin _ _ hS (by simp)
      · subst hm
        have hS := same_case hP hP' hl (hndS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          hx2 hc (hcS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _))) hBc' hvd
          (hBS _ (hperm2 _ _ (List.Perm.refl _) (List.Perm.refl _)))
          (by rw [hLc, Finset.union_comm (cyc (w :: x))])
          (by simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hcLc; omega) (by rw [hL', quad_comm])
        exact fin _ _ hS (by simp)

/-- **Asym Lemma 2.14** (`n` odd), as Asym states it: `e = m₁ + m₂`, `m₁, m₂ ≥ max(3, k + 1)`,
exactly one vertex of degree 4 and the others of degree 0 or 2, exactly `k` non-trivial
components, and `m₁`, `m₂` both odd if `k = 1` and the component is an odd 2-chain. Then there
is an `(M, m₁, m₂)*`-decomposition of `K_n`. The case `U = univ` of `asym_2_14_local`. -/
theorem asym_2_14 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {k m₁ m₂ : ℕ}
    (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂) (hk1 : k + 1 ≤ m₁) (hk2 : k + 1 ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂) {w : V}
    (hw : deg (leave (completeEdges V) P) w = 4)
    (h02 : ∀ v, v ≠ w →
      deg (leave (completeEdges V) P) v = 0 ∨ deg (leave (completeEdges V) P) v = 2)
    (hk : NComp (leave (completeEdges V) P) k)
    (hodd : k = 1 → ∀ as, IsChain (leave (completeEdges V) P) as → ChainOdd as →
      m₁ % 2 = 1 ∧ m₂ % 2 = 1) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ := by
  obtain ⟨Q, D₁, D₂, g1, g2, g3, g4, -⟩ := asym_2_14_local Finset.univ hP
    (fun _ _ _ _ => by simp) h1 h2 hk1 hk2 hcard hw h02 hk hodd
  exact ⟨Q, D₁, D₂, g1, g2, g3, g4⟩

end Main

end OD4

end Alspach
