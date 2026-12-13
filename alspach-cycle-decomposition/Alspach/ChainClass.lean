module

public import Alspach.Chain

@[expose] public section

/-!
# Leave classifications used by Asym 2.11 and 2.14

Source: Bryant-Horsley 2010.

* `classify_one_deg4` (Asym 2.14 proof, p. 1266, first sentence: "It follows that L has exactly
  one component H which is a 2-chain and that any other non-trivial component of L is a cycle"):
  a leave with exactly one vertex `w` of degree 4 and every other vertex of degree 0 or 2 is a
  2-chain `(x.., w) · (w, y..)` plus vertex-disjoint cycles `B` avoiding it.
* `classify_two_adj_deg4` (Asym 2.11 proof, Case (1), p. 1264: "Either H is a (1,a,b,c)-diamond
  for some integers a, b and c with a, b, c ≥ 2 or H is an (a,b,c)-chain for some integers a, b
  and c with a, b, c ≥ 3"): one non-trivial component, two adjacent vertices of degree 4, all
  others 0 or 2.
* `OneComp L`: "L has exactly one non-trivial component" (edges cannot be split into two
  nonempty vertex-disjoint parts). `NoLoop L`: no edge `s(a, a)` (true of every leave, which lies in
  `completeEdges V`; `noLoop_leave`).

Tools: `exists_cycle` (an even-degree edge set with an edge contains a cycle), `exists_cycle_through`,
`decomp_cycles'` (all degrees 0 or 2: vertex-disjoint cycles).
-/

namespace Alspach

open Finset

section Class

variable {V : Type*} [DecidableEq V]

/-- No loops. -/
def NoLoop (L : Finset (Sym2 V)) : Prop := ∀ e ∈ L, ¬ e.IsDiag

theorem noLoop_leave [Fintype V] (cs : List (List V)) : NoLoop (leave (completeEdges V) cs) :=
  fun e he => mem_completeEdges.1 (leave_subset he)

theorem NoLoop.sdiff {L : Finset (Sym2 V)} (h : NoLoop L) (K : Finset (Sym2 V)) : NoLoop (L \ K) :=
  fun e he => h e (Finset.mem_sdiff.1 he).1

/-- Asym: "`L` has exactly one non-trivial component". -/
def OneComp (L : Finset (Sym2 V)) : Prop :=
  L.Nonempty ∧ ∀ K M : Finset (Sym2 V), K ∪ M = L → (∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f) →
    K = ∅ ∨ M = ∅

/-- The cycles `A` are pairwise vertex-disjoint. -/
def VDisj (A : List (List V)) : Prop := A.Pairwise (fun c d => ∀ a ∈ c, a ∉ d)

/-! ## Small facts -/

theorem deg_mono {K L : Finset (Sym2 V)} (h : K ⊆ L) (v : V) : deg K v ≤ deg L v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem deg_sdiff {K L : Finset (Sym2 V)} (h : K ⊆ L) (v : V) :
    deg (L \ K) v + deg K v = deg L v := by
  conv_rhs => rw [← Finset.sdiff_union_of_subset h]
  rw [deg_union Finset.sdiff_disjoint]

theorem deg_pos_iff {L : Finset (Sym2 V)} {v : V} : 0 < deg L v ↔ ∃ e ∈ L, v ∈ e := by
  unfold deg
  rw [Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    rw [Finset.mem_filter] at he
    exact ⟨e, he.1, he.2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, Finset.mem_filter.2 ⟨he, hv⟩⟩

theorem cyc_nonempty {c : List V} (hc : IsCycleList c) : (cyc c).Nonempty := by
  rw [← Finset.card_pos, card_cyc hc]
  have := (isCycleList_iff.1 hc).2
  omega

theorem cyc_subset_cycs {A : List (List V)} {c : List V} (hc : c ∈ A) : cyc c ⊆ cycs A :=
  fun _ he => mem_cycs.2 ⟨c, hc, mem_cyc.1 he⟩

theorem cycs_append (A B : List (List V)) : cycs (A ++ B) = cycs A ∪ cycs B := by
  rw [cycs, edgesOf_append, List.toFinset_append]
  rfl

theorem two_le_deg_of_mem {L : Finset (Sym2 V)} {c : List V} (hc : IsCycleList c)
    (hsub : cyc c ⊆ L) {v : V} (hv : v ∈ c) : 2 ≤ deg L v := by
  have := deg_mono hsub v
  rwa [deg_cyc hc, if_pos hv] at this

theorem deg_sdiff_cyc {L : Finset (Sym2 V)} {c : List V} (hc : IsCycleList c) (hsub : cyc c ⊆ L)
    (v : V) : deg (L \ cyc c) v + (if v ∈ c then 2 else 0) = deg L v := by
  rw [← deg_cyc hc]
  exact deg_sdiff hsub v

theorem exists_mem_of_deg_pos {A : List (List V)} {z : V} (h : 0 < deg (cycs A) z) :
    ∃ c ∈ A, z ∈ c := by
  obtain ⟨e, he, hz⟩ := deg_pos_iff.1 h
  obtain ⟨c, hc, hec⟩ := mem_cycs.1 he
  exact ⟨c, hc, mem_of_mem_cycleEdges hec hz⟩

theorem pairwise_or {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (h.1 b hb')
    · exact Or.inr (h.1 a ha')
    · exact ih h.2 ha' hb'

theorem VDisj.not_mem {A : List (List V)} (h : VDisj A) {c d : List V} (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) {a : V} (hac : a ∈ c) : a ∉ d := by
  rcases pairwise_or h hc hd hcd with h1 | h1
  · exact h1 a hac
  · exact fun had => h1 a had hac

theorem nodup_uv {u v : V} {S : List V} :
    (u :: v :: S).Nodup ↔ u ≠ v ∧ u ∉ S ∧ v ∉ S ∧ S.Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or]
  tauto

theorem length_pe (l : List V) : (pe l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [pe_cons_cons, List.length_cons, ih]
      simp

/-- A set with exactly one non-trivial component equals any nonempty part of it that shares no
vertex with the rest. -/
theorem OneComp.eq_of_isolated {L K : Finset (Sym2 V)} (hc : OneComp L) (hK : K ⊆ L)
    (hKne : K.Nonempty) (hsep : ∀ e ∈ L \ K, ∀ f ∈ K, ∀ a ∈ e, a ∉ f) : K = L := by
  rcases hc.2 (L \ K) K (Finset.sdiff_union_of_subset hK) hsep with h | h
  · exact Finset.Subset.antisymm hK (Finset.sdiff_eq_empty_iff_subset.1 h)
  · exact absurd h hKne.ne_empty

/-! ## Finding cycles -/

theorem exists_other {L : Finset (Sym2 V)} (hL : NoLoop L) (hev : ∀ v, Even (deg L v)) {z y : V}
    (h : s(z, y) ∈ L) : ∃ t, t ≠ y ∧ t ≠ z ∧ s(z, t) ∈ L := by
  have h1 : 0 < deg L z := deg_pos_iff.2 ⟨_, h, Sym2.mem_mk_left z y⟩
  have h2 : 1 < deg L z := by
    obtain ⟨k, hk⟩ := hev z
    omega
  unfold deg at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  rw [Finset.mem_filter] at ha hb
  have : ∃ e ∈ L, z ∈ e ∧ e ≠ s(z, y) := by
    by_cases hay : a = s(z, y)
    · exact ⟨b, hb.1, hb.2, fun hb' => hab (hay.trans hb'.symm)⟩
    · exact ⟨a, ha.1, ha.2, hay⟩
  obtain ⟨e, heL, hze, hne⟩ := this
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.1 hze
  refine ⟨t, fun hty => hne (by rw [hty]), fun htz => hL _ heL ?_, heL⟩
  rw [htz]
  exact Sym2.mk_isDiag_iff.2 rfl

/-- Extending a path `z :: y :: p` until it closes up gives a cycle. -/
theorem exists_cycle_of_path [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L)
    (hev : ∀ v, Even (deg L v)) :
    ∀ (n : ℕ) (z y : V) (p : List V), Fintype.card V - p.length = n → (z :: y :: p).Nodup →
      (∀ e ∈ pe (z :: y :: p), e ∈ L) → ∃ c, IsCycleList c ∧ cyc c ⊆ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z y p hn hnd hpe
  obtain ⟨t, hty, htz, htL⟩ := exists_other hL hev (hpe s(z, y) (by simp))
  by_cases htp : t ∈ z :: y :: p
  · have htp' : t ∈ p := by
      rcases List.mem_cons.1 htp with h | h
      · exact absurd h htz
      rcases List.mem_cons.1 h with h | h
      · exact absurd h hty
      exact h
    obtain ⟨s, r, rfl⟩ := List.append_of_mem htp'
    refine ⟨z :: y :: (s ++ [t]), ?_, ?_⟩
    · refine isCycleList_iff.2 ⟨hnd.sublist ?_, ?_⟩
      · exact ((((List.nil_sublist r).cons₂ t).append_left s).cons₂ y).cons₂ z
      · simp only [List.length_cons, List.length_append, List.length_singleton]
        omega
    · intro e he
      rw [mem_cyc, cycleEdges_cons] at he
      have hsplit : z :: ((y :: (s ++ [t])) ++ [z]) = (z :: y :: s) ++ t :: [z] := by simp
      rw [hsplit, pe_append] at he
      have hfull : z :: y :: (s ++ t :: r) = (z :: y :: s) ++ t :: r := by simp
      rcases List.mem_append.1 he with he | he
      · apply hpe
        rw [hfull, pe_append]
        exact List.mem_append_left _ he
      · simp only [pe_cons_cons, pe_single, List.mem_singleton] at he
        subst he
        rw [Sym2.eq_swap]
        exact htL
  · have hnd' : (t :: z :: y :: p).Nodup := List.nodup_cons.2 ⟨htp, hnd⟩
    have hlen : (t :: z :: y :: p).length ≤ Fintype.card V := by
      rw [← card_toFinset_of_nodup hnd']
      exact Finset.card_le_univ _
    simp only [List.length_cons] at hlen
    refine ih (Fintype.card V - (y :: p).length) (by simp only [List.length_cons]; omega) t z
      (y :: p) rfl hnd' ?_
    intro e he
    rw [pe_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.eq_swap]
      exact htL
    · exact hpe e he

/-- An edge set with all degrees even and at least one edge contains a cycle. -/
theorem exists_cycle [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L)
    (hev : ∀ v, Even (deg L v)) (hne : L.Nonempty) : ∃ c, IsCycleList c ∧ cyc c ⊆ L := by
  obtain ⟨e, he⟩ := hne
  revert he
  induction e using Sym2.ind with
  | h a b =>
    intro he
    have hab : a ≠ b := fun h => hL _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    exact exists_cycle_of_path hL hev _ a b [] rfl (by simp [hab]) (by simpa using he)

theorem exists_cycle_through_aux [Fintype V] {w : V} : ∀ (n : ℕ) (L : Finset (Sym2 V)),
    L.card = n → NoLoop L → (∀ v, Even (deg L v)) → 0 < deg L w →
      ∃ c, IsCycleList c ∧ cyc c ⊆ L ∧ w ∈ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hev hw
  obtain ⟨c, hc, hsub⟩ := exists_cycle hL hev (by
    obtain ⟨e, he, _⟩ := deg_pos_iff.1 hw
    exact ⟨e, he⟩)
  by_cases hwc : w ∈ c
  · exact ⟨c, hc, hsub, hwc⟩
  · have hlt : (L \ cyc c).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hsub (cyc_nonempty hc))
    obtain ⟨d, hd, hdsub, hwd⟩ := ih _ hlt (L \ cyc c) rfl (hL.sdiff _)
      (fun v => by
        have h1 := deg_sdiff_cyc hc hsub v
        obtain ⟨k, hk⟩ := hev v
        split_ifs at h1
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k, by omega⟩)
      (by
        have h1 := deg_sdiff_cyc hc hsub w
        rw [if_neg hwc] at h1
        omega)
    exact ⟨d, hd, hdsub.trans Finset.sdiff_subset, hwd⟩

/-- All degrees even and `w` not isolated: some cycle of `L` passes through `w`. -/
theorem exists_cycle_through [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L)
    (hev : ∀ v, Even (deg L v)) {w : V} (hw : 0 < deg L w) :
    ∃ c, IsCycleList c ∧ cyc c ⊆ L ∧ w ∈ c :=
  exists_cycle_through_aux _ L rfl hL hev hw

theorem decomp_cycles [Fintype V] : ∀ (n : ℕ) (L : Finset (Sym2 V)), L.card = n → NoLoop L →
    (∀ v, deg L v = 0 ∨ deg L v = 2) →
    ∃ A : List (List V), (∀ c ∈ A, IsCycleList c) ∧ VDisj A ∧ L = cycs A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL h02
  by_cases hne : L.Nonempty
  · obtain ⟨c, hc, hsub⟩ := exists_cycle hL
      (fun v => by rcases h02 v with h | h <;> rw [h] <;> decide) hne
    have hlt : (L \ cyc c).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hsub (cyc_nonempty hc))
    obtain ⟨A, hA, hvd, hL'⟩ := ih _ hlt (L \ cyc c) rfl (hL.sdiff _)
      (fun v => by
        have h1 := deg_sdiff_cyc hc hsub v
        rcases h02 v with h | h <;> split_ifs at h1 <;> omega)
    refine ⟨c :: A, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact hA d hd
    · unfold VDisj at hvd ⊢
      refine List.pairwise_cons.2 ⟨?_, hvd⟩
      intro d hd a hac had
      have h1 := deg_sdiff_cyc hc hsub a
      rw [if_pos hac] at h1
      have h2 : 2 ≤ deg (L \ cyc c) a := by
        rw [hL']
        exact two_le_deg_of_mem (hA d hd) (cyc_subset_cycs hd) had
      have h3 := h02 a
      omega
    · rw [cycs_cons, ← hL', Finset.union_sdiff_of_subset hsub]
  · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    rfl

/-- All degrees 0 or 2: `L` is a union of vertex-disjoint cycles. -/
theorem decomp_cycles' [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L)
    (h02 : ∀ v, deg L v = 0 ∨ deg L v = 2) :
    ∃ A : List (List V), (∀ c ∈ A, IsCycleList c) ∧ VDisj A ∧ L = cycs A :=
  decomp_cycles _ L rfl hL h02

theorem vdisj_middle {pre post : List (List V)} {c : List V} (h : VDisj (pre ++ c :: post)) :
    VDisj (pre ++ post) ∧ ∀ d ∈ pre ++ post, ∀ a ∈ d, a ∉ c := by
  unfold VDisj at *
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨hpre, ⟨hc, hpost⟩, hx⟩ := h
  refine ⟨List.pairwise_append.2 ⟨hpre, hpost,
    fun a ha b hb => hx a ha b (List.mem_cons_of_mem _ hb)⟩, ?_⟩
  intro d hd a had hac
  rcases List.mem_append.1 hd with hd | hd
  · exact hx d hd c (by simp) a had hac
  · exact hc d hd a hac had

/-! ## One vertex of degree 4 (Asym 2.14) -/

/-- Asym 2.14, proof, first sentence (p. 1266): if exactly one vertex `w` of `L` has degree 4 and
every other vertex has degree 0 or 2, then `L` is a 2-chain `(x.., w) · (w, y..)` together with
vertex-disjoint cycles `B` that avoid it. (So the number of non-trivial components is
`B.length + 1`.) -/
theorem classify_one_deg4 [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L) {w : V}
    (hw : deg L w = 4) (h02 : ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2) :
    ∃ (x y : List V) (B : List (List V)), (x ++ w :: y).Nodup ∧
      IsChainSeq (chain2 x w y) [w] ∧ (∀ c ∈ B, IsCycleList c) ∧ VDisj B ∧
      (∀ c ∈ B, ∀ a ∈ c, a ∉ x ++ w :: y) ∧ L = cycs (chain2 x w y) ∪ cycs B := by
  have hev : ∀ v, Even (deg L v) := fun v => by
    by_cases hv : v = w
    · subst hv
      rw [hw]
      decide
    · rcases h02 v hv with h | h <;> rw [h] <;> decide
  obtain ⟨c1, hc1, hsub1, hw1⟩ := exists_cycle_through hL hev (by omega : 0 < deg L w)
  have hd1 := deg_sdiff_cyc hc1 hsub1
  have h02' : ∀ v, deg (L \ cyc c1) v = 0 ∨ deg (L \ cyc c1) v = 2 := fun v => by
    have h1 := hd1 v
    by_cases hv : v = w
    · subst hv
      rw [if_pos hw1] at h1
      omega
    · rcases h02 v hv with h | h <;> split_ifs at h1 <;> omega
  obtain ⟨A, hA, hvd, hLA⟩ := decomp_cycles' (hL.sdiff _) h02'
  have hoff : ∀ a ∈ c1, a ≠ w → ∀ d ∈ A, a ∉ d := by
    intro a ha haw d hd had
    have h1 := hd1 a
    rw [if_pos ha] at h1
    have h2 : 2 ≤ deg (L \ cyc c1) a := by
      rw [hLA]
      exact two_le_deg_of_mem (hA d hd) (cyc_subset_cycs hd) had
    rcases h02 a haw with h | h <;> omega
  obtain ⟨c2, hc2A, hw2⟩ : ∃ c ∈ A, w ∈ c := exists_mem_of_deg_pos (by
    rw [← hLA]
    have := hd1 w
    rw [if_pos hw1] at this
    omega)
  have hc2 := hA c2 hc2A
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc2A
  obtain ⟨hvdB, hBc2⟩ := vdisj_middle hvd
  obtain ⟨k1, t1, hk1⟩ := exists_rotate_eq_cons hw1
  obtain ⟨k2, t2, hk2⟩ := exists_rotate_eq_cons hw2
  have hc1' : IsCycleList (w :: t1) := hk1 ▸ (isCycleList_rotate k1).2 hc1
  have hc2' : IsCycleList (w :: t2) := hk2 ▸ (isCycleList_rotate k2).2 hc2
  have hm1 : ∀ z, z ∈ c1 ↔ z ∈ w :: t1 := fun z => by rw [← hk1, List.mem_rotate]
  have hm2 : ∀ z, z ∈ c2 ↔ z ∈ w :: t2 := fun z => by rw [← hk2, List.mem_rotate]
  obtain ⟨hn1, h31⟩ := isCycleList_iff.1 hc1'
  obtain ⟨hn2, h32⟩ := isCycleList_iff.1 hc2'
  simp only [List.length_cons] at h31 h32
  rw [List.nodup_cons] at hn1 hn2
  have ht1 : ∀ a ∈ t1, a ∈ c1 ∧ a ≠ w := fun a ha =>
    ⟨(hm1 a).2 (List.mem_cons_of_mem _ ha), fun h => hn1.1 (h ▸ ha)⟩
  have hnd : (t1 ++ w :: t2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn1.2, List.nodup_cons.2 hn2, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.1 hb with h | h
    · exact (ht1 a ha).2 h
    · exact hoff a (ht1 a ha).1 (ht1 a ha).2 c2 (by simp) ((hm2 a).2 (List.mem_cons_of_mem _ h))
  have e1 : cyc c1 = cyc (t1 ++ [w]) := by
    rw [← cyc_rotate c1 k1, hk1, ← cyc_rotate (w :: t1) 1, rotate_one_cons]
  have e2 : cyc c2 = cyc (w :: t2) := by rw [← cyc_rotate c2 k2, hk2]
  refine ⟨t1, t2, pre ++ post, hnd, isChainSeq_chain2 hnd (by omega) (by omega), ?_, hvdB, ?_, ?_⟩
  · intro d hd
    exact hA d (by rcases List.mem_append.1 hd with h | h <;> simp [h])
  · intro d hd a had hmem
    have hdA : d ∈ pre ++ c2 :: post := by rcases List.mem_append.1 hd with h | h <;> simp [h]
    have hac2 : a ∉ c2 := hBc2 d hd a had
    rcases List.mem_append.1 hmem with h | h
    · exact hoff a (ht1 a h).1 (ht1 a h).2 d hdA had
    · exact hac2 ((hm2 a).2 h)
  · have hL1 : L = cyc c1 ∪ (L \ cyc c1) := (Finset.union_sdiff_of_subset hsub1).symm
    rw [hL1, hLA, cycs_chain2, ← e1, ← e2, cycs_append, cycs_cons, cycs_append]
    ext e
    simp only [Finset.mem_union]
    tauto

/-! ## Two adjacent vertices of degree 4 (Asym 2.11, Case (1)) -/

/-- An `(a, b, c)`-chain from three cycles `c · d · e` meeting in `u` and `v`, with `uv` an edge. -/
theorem isChain_three {L : Finset (Sym2 V)} {c d e : List V} {u v : V}
    (hc : IsCycleList c) (hd : IsCycleList d) (he : IsCycleList e)
    (hcd : ∀ y, (y ∈ c ∧ y ∈ d) ↔ y = u) (hde : ∀ y, (y ∈ d ∧ y ∈ e) ↔ y = v)
    (hce : ∀ y ∈ c, y ∉ e) (huv : s(u, v) ∈ L) (hL : L = cyc c ∪ cyc d ∪ cyc e) :
    IsChain L [c.length, d.length, e.length] := by
  have hLc : L = cycs [c, d, e] := by
    rw [hL, cycs_cons, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, Finset.union_assoc]
  refine ⟨[c, d, e], [u, v], ⟨by simp, ?_, by simp, ?_, ?_, ?_⟩, by simp, hLc⟩
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> assumption
  · intro i hi y
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · simpa using hcd y
    · simpa using hde y
  · intro i j hj hij y hy
    have : i = 0 ∧ j = 2 := by simp at hj; omega
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy ⊢
    exact hce y hy
  · intro i hi
    have : i = 0 := by simp at hi; omega
    subst this
    rw [← hLc]
    simpa using huv

/-- A cycle through `u ≠ v` is two `u`-`v` paths with interiors `P`, `Q`. -/
theorem cycle_split {d : List V} (hd : IsCycleList d) {u v : V} (hu : u ∈ d) (hv : v ∈ d)
    (huv : u ≠ v) :
    ∃ P Q : List V, (u :: v :: (P ++ Q)).Nodup ∧ (∀ z, z ∈ d ↔ z = u ∨ z = v ∨ z ∈ P ∨ z ∈ Q) ∧
      (cycleEdges d).Perm (pe (u :: (P ++ [v])) ++ pe (u :: (Q ++ [v]))) := by
  obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hu
  have hvt : v ∈ t := by
    have : v ∈ d.rotate k := List.mem_rotate.2 hv
    rw [hk, List.mem_cons] at this
    exact this.resolve_left (Ne.symm huv)
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hvt
  have hnd : (u :: (s ++ v :: r)).Nodup := by
    rw [← hk]
    exact List.nodup_rotate.2 (isCycleList_iff.1 hd).1
  refine ⟨s, r.reverse, ?_, ?_, ?_⟩
  · have hp : (u :: (s ++ v :: r)).Perm (u :: v :: (s ++ r.reverse)) :=
      (List.perm_middle.trans ((List.Perm.append_left s (List.reverse_perm r).symm).cons v)).cons u
    exact hp.nodup_iff.1 hnd
  · intro z
    have : z ∈ d ↔ z ∈ u :: (s ++ v :: r) := by rw [← hk, List.mem_rotate]
    rw [this]
    simp only [List.mem_cons, List.mem_append, List.mem_reverse]
    tauto
  · refine (cycleEdges_rotate d k).symm.trans ?_
    rw [hk, cycleEdges_two]
    refine List.Perm.append_left _ ?_
    have : (u :: (r.reverse ++ [v])).reverse = v :: (r ++ [u]) := by simp
    rw [← this, pe_reverse]
    exact List.reverse_perm _

theorem uv_not_mem_pe {u v : V} {S : List V} (h : (u :: v :: S).Nodup) (hS : S ≠ []) :
    s(u, v) ∉ pe (u :: (S ++ [v])) := by
  obtain ⟨huv, huS, hvS, -⟩ := nodup_uv.1 h
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hS
  rw [List.cons_append, pe_cons_cons, List.mem_cons]
  rintro (h1 | h1)
  · rcases Sym2.eq_iff.1 h1 with ⟨_, h2⟩ | ⟨_, h3⟩
    · exact hvS (h2 ▸ List.mem_cons_self ..)
    · exact huv h3.symm
  · have := mem_of_mem_pe h1 (Sym2.mem_mk_left u v)
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at this
    rcases this with h2 | h2
    · exact huS h2
    · exact huv h2

theorem isDiamond_mk {u v : V} {X Y Z : List V} {E : List (Sym2 V)}
    (hX : (u :: v :: X).Nodup) (hYZ : (u :: v :: (Y ++ Z)).Nodup) (hcross : ∀ z ∈ X, z ∉ Y ++ Z)
    (hperm : E.Perm (diamondEdges u v [] X Y Z)) (hE : E.Nodup) :
    IsDiamond E.toFinset 1 (X.length + 1) (Y.length + 1) (Z.length + 1) := by
  obtain ⟨huv, huX, hvX, hXn⟩ := nodup_uv.1 hX
  obtain ⟨-, huYZ, hvYZ, hYZn⟩ := nodup_uv.1 hYZ
  have hnd : (u :: v :: ([] ++ X ++ Y ++ Z)).Nodup := by
    rw [List.nil_append, List.append_assoc]
    refine nodup_uv.2 ⟨huv, ?_, ?_, List.nodup_append.2 ⟨hXn, hYZn, ?_⟩⟩
    · rw [List.mem_append]
      tauto
    · rw [List.mem_append]
      tauto
    · intro a ha b hb hab
      subst hab
      exact hcross a ha hb
  exact ⟨u, v, [], X, Y, Z, rfl, rfl, rfl, rfl, hnd, hperm.nodup_iff.1 hE,
    List.toFinset_eq_of_perm _ _ hperm⟩

/-- Two cycles through `u ≠ v`, edge-disjoint, sharing only `u` and `v`, one containing the edge
`uv`: a `(1, a, b, c)`-diamond with `a, b, c ≥ 2`. -/
theorem isDiamond_of_theta {d1 d2 : List V} (hd1 : IsCycleList d1) (hd2 : IsCycleList d2)
    {u v : V} (huv : u ≠ v) (hu1 : u ∈ d1) (hv1 : v ∈ d1) (hu2 : u ∈ d2) (hv2 : v ∈ d2)
    (hmeet : ∀ z ∈ d1, z ∈ d2 → z = u ∨ z = v) (hdisj : ∀ e ∈ cycleEdges d1, e ∉ cycleEdges d2)
    (he : s(u, v) ∈ cycleEdges d1) :
    ∃ a b c, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ IsDiamond (cyc d1 ∪ cyc d2) 1 a b c := by
  obtain ⟨P1, Q1, hn1, hm1, hp1⟩ := cycle_split hd1 hu1 hv1 huv
  obtain ⟨P2, Q2, hn2, hm2, hp2⟩ := cycle_split hd2 hu2 hv2 huv
  have hE : (cycleEdges d1 ++ cycleEdges d2).Nodup :=
    List.nodup_append.2 ⟨nodup_cycleEdges hd1, nodup_cycleEdges hd2,
      fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hset : cyc d1 ∪ cyc d2 = (cycleEdges d1 ++ cycleEdges d2).toFinset := by
    rw [List.toFinset_append]
    rfl
  have hP2 : P2 ≠ [] := by
    rintro rfl
    apply hdisj _ he
    rw [hp2.mem_iff]
    simp
  have hQ2 : Q2 ≠ [] := by
    rintro rfl
    apply hdisj _ he
    rw [hp2.mem_iff]
    simp
  have hlen1 : P1.length + Q1.length + 2 = d1.length := by
    have := hp1.length_eq
    rw [length_cycleEdges, List.length_append, length_pe, length_pe] at this
    simp at this
    omega
  have h3 := (isCycleList_iff.1 hd1).2
  have hcross : ∀ z ∈ P1 ++ Q1, z ∉ P2 ++ Q2 := by
    intro z hz hz2
    have hz1 : z ∈ d1 := (hm1 z).2 (by rw [List.mem_append] at hz; tauto)
    have hz2' : z ∈ d2 := (hm2 z).2 (by rw [List.mem_append] at hz2; tauto)
    obtain ⟨-, huPQ, hvPQ, -⟩ := nodup_uv.1 hn1
    rcases hmeet z hz1 hz2' with rfl | rfl
    · exact huPQ hz
    · exact hvPQ hz
  have hYZlen : 2 ≤ P2.length + 1 ∧ 2 ≤ Q2.length + 1 := by
    constructor
    · cases P2 with
      | nil => exact absurd rfl hP2
      | cons _ _ => simp
    · cases Q2 with
      | nil => exact absurd rfl hQ2
      | cons _ _ => simp
  rw [hset]
  by_cases hP1 : P1 = []
  · subst hP1
    refine ⟨Q1.length + 1, P2.length + 1, Q2.length + 1, by simp at hlen1; omega, hYZlen.1,
      hYZlen.2, isDiamond_mk (by simpa using hn1) hn2 (fun z hz => hcross z (by simp [hz])) ?_ hE⟩
    refine (hp1.append hp2).trans ?_
    simp [diamondEdges, List.append_assoc]
  · have hQ1 : Q1 = [] := by
      by_contra hQ1
      rw [hp1.mem_iff, List.mem_append] at he
      obtain ⟨huv', huPQ, hvPQ, hPQ⟩ := nodup_uv.1 hn1
      rcases he with he | he
      · exact uv_not_mem_pe (nodup_uv.2 ⟨huv', fun h => huPQ (List.mem_append_left _ h),
          fun h => hvPQ (List.mem_append_left _ h), (List.nodup_append.1 hPQ).1⟩) hP1 he
      · exact uv_not_mem_pe (nodup_uv.2 ⟨huv', fun h => huPQ (List.mem_append_right _ h),
          fun h => hvPQ (List.mem_append_right _ h), (List.nodup_append.1 hPQ).2.1⟩) hQ1 he
    subst hQ1
    refine ⟨P1.length + 1, P2.length + 1, Q2.length + 1, by simp at hlen1; omega, hYZlen.1,
      hYZlen.2, isDiamond_mk (by simpa using hn1) hn2 (fun z hz => hcross z (by simp [hz])) ?_ hE⟩
    refine ((hp1.trans List.perm_append_comm).append hp2).trans ?_
    simp [diamondEdges, List.append_assoc]

/-- Asym 2.11, proof, Case (1) (p. 1264): if `L` has exactly one non-trivial component, two
adjacent vertices `u`, `v` of degree 4 and every other vertex of degree 0 or 2, then `L` is a
`(1, a, b, c)`-diamond with `a, b, c ≥ 2` or an `(a, b, c)`-chain with `a, b, c ≥ 3`. -/
theorem classify_two_adj_deg4 [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L) (hc : OneComp L)
    {u v : V} (huv : s(u, v) ∈ L) (hu : deg L u = 4) (hv : deg L v = 4)
    (h02 : ∀ z, z ≠ u → z ≠ v → deg L z = 0 ∨ deg L z = 2) :
    (∃ a b c, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ IsDiamond L 1 a b c) ∨
    (∃ a b c, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ IsChain L [a, b, c]) := by
  have hne : u ≠ v := fun h => hL _ huv (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hev : ∀ z, Even (deg L z) := fun z => by
    by_cases hzu : z = u
    · subst hzu
      rw [hu]
      decide
    by_cases hzv : z = v
    · subst hzv
      rw [hv]
      decide
    rcases h02 z hzu hzv with h | h <;> rw [h] <;> decide
  obtain ⟨c1, hc1, hsub1, hu1⟩ := exists_cycle_through hL hev (by omega : 0 < deg L u)
  have hd1 := deg_sdiff_cyc hc1 hsub1
  have hL1 : L = cyc c1 ∪ (L \ cyc c1) := (Finset.union_sdiff_of_subset hsub1).symm
  have hc1ne : (cyc c1).Nonempty := cyc_nonempty hc1
  have h31 := (isCycleList_iff.1 hc1).2
  by_cases hv1 : v ∈ c1
  · -- the cycle through `u` also passes through `v`
    have h02' : ∀ z, deg (L \ cyc c1) z = 0 ∨ deg (L \ cyc c1) z = 2 := fun z => by
      have h1 := hd1 z
      by_cases hzu : z = u
      · subst hzu
        rw [if_pos hu1] at h1
        omega
      by_cases hzv : z = v
      · subst hzv
        rw [if_pos hv1] at h1
        omega
      rcases h02 z hzu hzv with h | h <;> split_ifs at h1 <;> omega
    obtain ⟨A, hA, hvd, hLA⟩ := decomp_cycles' (hL.sdiff _) h02'
    have hoff : ∀ a ∈ c1, a ≠ u → a ≠ v → ∀ d ∈ A, a ∉ d := by
      intro a ha hau hav d hd had
      have h1 := hd1 a
      rw [if_pos ha] at h1
      have h2 : 2 ≤ deg (L \ cyc c1) a := by
        rw [hLA]
        exact two_le_deg_of_mem (hA d hd) (cyc_subset_cycs hd) had
      rcases h02 a hau hav with h | h <;> omega
    obtain ⟨c2, hc2A, hu2⟩ : ∃ c ∈ A, u ∈ c := exists_mem_of_deg_pos (by
      rw [← hLA]
      have := hd1 u
      rw [if_pos hu1] at this
      omega)
    obtain ⟨c3, hc3A, hv3⟩ : ∃ c ∈ A, v ∈ c := exists_mem_of_deg_pos (by
      rw [← hLA]
      have := hd1 v
      rw [if_pos hv1] at this
      omega)
    have hall : ∀ d ∈ A, u ∈ d ∨ v ∈ d := by
      intro d hdA
      by_contra hcon
      rw [not_or] at hcon
      have hdL : cyc d ⊆ L := fun e he => by
        rw [hL1, hLA]
        exact Finset.mem_union_right _ (cyc_subset_cycs hdA he)
      have heq := hc.eq_of_isolated hdL (cyc_nonempty (hA d hdA)) (by
        intro e he f hf a hae haf
        have had : a ∈ d := mem_of_mem_cycleEdges (mem_cyc.1 hf) haf
        obtain ⟨heL, hed⟩ := Finset.mem_sdiff.1 he
        rw [hL1, Finset.mem_union, hLA, mem_cycs] at heL
        rcases heL with he1 | ⟨g, hg, heg⟩
        · have hac1 := mem_of_mem_cycleEdges (mem_cyc.1 he1) hae
          exact hoff a hac1 (fun h => hcon.1 (h ▸ had)) (fun h => hcon.2 (h ▸ had)) d hdA had
        · have hag := mem_of_mem_cycleEdges heg hae
          have hgd : g ≠ d := by
            rintro rfl
            exact hed (mem_cyc.2 heg)
          exact VDisj.not_mem hvd hg hdA hgd hag had)
      obtain ⟨e, he⟩ := hc1ne
      have h1 : e ∈ cyc d := heq ▸ hsub1 he
      have h2 : e ∈ L \ cyc c1 := by
        rw [hLA]
        exact cyc_subset_cycs hdA h1
      exact (Finset.mem_sdiff.1 h2).2 he
    have hA2 : ∀ d ∈ A, u ∈ d → d = c2 := fun d hd hud => by
      by_contra h
      exact VDisj.not_mem hvd hd hc2A h hud hu2
    have hA3 : ∀ d ∈ A, v ∈ d → d = c3 := fun d hd hvd' => by
      by_contra h
      exact VDisj.not_mem hvd hd hc3A h hvd' hv3
    have hLA' : L \ cyc c1 = cyc c2 ∪ cyc c3 := by
      rw [hLA]
      ext e
      rw [mem_cycs, Finset.mem_union, mem_cyc, mem_cyc]
      constructor
      · rintro ⟨d, hd, hed⟩
        rcases hall d hd with h | h
        · left
          rw [← hA2 d hd h]
          exact hed
        · right
          rw [← hA3 d hd h]
          exact hed
      · rintro (h | h)
        · exact ⟨c2, hc2A, h⟩
        · exact ⟨c3, hc3A, h⟩
    by_cases h23 : c2 = c3
    · subst h23
      left
      have hmeet : ∀ z ∈ c1, z ∈ c2 → z = u ∨ z = v := fun z hz hz2 => by
        by_contra h
        rw [not_or] at h
        exact hoff z hz h.1 h.2 c2 hc2A hz2
      have hdisj : ∀ e ∈ cycleEdges c1, e ∉ cycleEdges c2 := fun e he he2 => by
        have : e ∈ L \ cyc c1 := by
          rw [hLA']
          exact Finset.mem_union_left _ (mem_cyc.2 he2)
        exact (Finset.mem_sdiff.1 this).2 (mem_cyc.2 he)
      have hLeq : L = cyc c1 ∪ cyc c2 := by rw [hL1, hLA', Finset.union_self]
      rw [hLeq]
      by_cases he1 : s(u, v) ∈ cycleEdges c1
      · exact isDiamond_of_theta hc1 (hA c2 hc2A) hne hu1 hv1 hu2 hv3 hmeet hdisj he1
      · have he2 : s(u, v) ∈ cycleEdges c2 := by
          have := huv
          rw [hLeq, Finset.mem_union, mem_cyc, mem_cyc] at this
          tauto
        rw [Finset.union_comm]
        exact isDiamond_of_theta (hA c2 hc2A) hc1 hne hu2 hv3 hu1 hv1
          (fun z hz hz1 => hmeet z hz1 hz) (fun e he he1' => hdisj e he1' he) he2
    · right
      have hu3 : u ∉ c3 := fun h => h23 (hA2 c3 hc3A h).symm
      have hv2 : v ∉ c2 := fun h => h23 (hA3 c2 hc2A h)
      refine ⟨c2.length, c1.length, c3.length, (isCycleList_iff.1 (hA c2 hc2A)).2, h31,
        (isCycleList_iff.1 (hA c3 hc3A)).2, ?_⟩
      refine isChain_three (hA c2 hc2A) hc1 (hA c3 hc3A) ?_ ?_ ?_ huv ?_
      · intro y
        constructor
        · rintro ⟨h2, h1⟩
          by_contra hyu
          by_cases hyv : y = v
          · subst hyv
            exact hv2 h2
          · exact hoff y h1 hyu hyv c2 hc2A h2
        · rintro rfl
          exact ⟨hu2, hu1⟩
      · intro y
        constructor
        · rintro ⟨h1, h3⟩
          by_contra hyv
          by_cases hyu : y = u
          · subst hyu
            exact hu3 h3
          · exact hoff y h1 hyu hyv c3 hc3A h3
        · rintro rfl
          exact ⟨hv1, hv3⟩
      · intro y hy2 hy3
        exact VDisj.not_mem hvd hc2A hc3A h23 hy2 hy3
      · rw [hL1, hLA']
        ext e
        simp only [Finset.mem_union]
        tauto
  · -- `v` is not on the cycle through `u`
    have huv' : s(u, v) ∈ L \ cyc c1 := Finset.mem_sdiff.2 ⟨huv, fun h =>
      hv1 (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_right u v))⟩
    have hdv : deg (L \ cyc c1) v = 4 := by
      have := hd1 v
      rw [if_neg hv1] at this
      omega
    have h02' : ∀ z, z ≠ v → deg (L \ cyc c1) z = 0 ∨ deg (L \ cyc c1) z = 2 := fun z hzv => by
      have h1 := hd1 z
      by_cases hzu : z = u
      · subst hzu
        rw [if_pos hu1] at h1
        omega
      rcases h02 z hzu hzv with h | h <;> split_ifs at h1 <;> omega
    obtain ⟨t1, t2, B, hnd, hch, hB, hBvd, hBoff, hLB⟩ := classify_one_deg4 (hL.sdiff _) hdv h02'
    obtain ⟨ht1n, ht2n, hvt1, hvt2, ht12⟩ := nodup_mid hnd
    have hP := hch.isCycle (t1 ++ [v]) (by simp [chain2])
    have hQ := hch.isCycle (v :: t2) (by simp [chain2])
    have hPQ : ∀ y, (y ∈ t1 ++ [v] ∧ y ∈ v :: t2) ↔ y = v := fun y => by
      simpa [chain2] using hch.meet 0 (by simp [chain2]) y
    have hPsub : cyc (t1 ++ [v]) ⊆ L \ cyc c1 := by
      rw [hLB, cycs_chain2]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hQsub : cyc (v :: t2) ⊆ L \ cyc c1 := by
      rw [hLB, cycs_chain2]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have hoff : ∀ a ∈ c1, a ≠ u → deg (L \ cyc c1) a = 0 := fun a ha hau => by
      have h1 := hd1 a
      rw [if_pos ha] at h1
      have hav : a ≠ v := fun h => hv1 (h ▸ ha)
      rcases h02 a hau hav with h | h <;> omega
    have hu_ch : u ∈ t1 ∨ u ∈ t2 := by
      have h0 : s(u, v) ∈ cycs (chain2 t1 v t2) ∪ cycs B := hLB ▸ huv'
      rw [Finset.mem_union, cycs_chain2, Finset.mem_union, mem_cyc, mem_cyc] at h0
      rcases h0 with (h | h) | h
      · have := mem_of_mem_cycleEdges h (Sym2.mem_mk_left u v)
        rw [List.mem_append, List.mem_singleton] at this
        rcases this with h' | h'
        · exact Or.inl h'
        · exact absurd h' hne
      · have := mem_of_mem_cycleEdges h (Sym2.mem_mk_left u v)
        rcases List.mem_cons.1 this with h' | h'
        · exact absurd h' hne
        · exact Or.inr h'
      · obtain ⟨d, hd, hed⟩ := mem_cycs.1 h
        exact absurd (by simp) (hBoff d hd v (mem_of_mem_cycleEdges hed (Sym2.mem_mk_right u v)))
    have hu_mem : u ∈ t1 ++ v :: t2 := by
      rcases hu_ch with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hBe : cycs B = ∅ := by
      by_contra hne'
      obtain ⟨e0, he0⟩ := Finset.nonempty_of_ne_empty hne'
      obtain ⟨d, hd, _⟩ := mem_cycs.1 he0
      have hdL' : cyc d ⊆ L \ cyc c1 := by
        rw [hLB]
        exact (cyc_subset_cycs hd).trans Finset.subset_union_right
      have hdL : cyc d ⊆ L := hdL'.trans Finset.sdiff_subset
      have heq := hc.eq_of_isolated hdL (cyc_nonempty (hB d hd)) (by
        intro e he f hf a hae haf
        have had : a ∈ d := mem_of_mem_cycleEdges (mem_cyc.1 hf) haf
        have haoff := hBoff d hd a had
        obtain ⟨heL, hed⟩ := Finset.mem_sdiff.1 he
        rw [hL1, Finset.mem_union, hLB, Finset.mem_union, cycs_chain2, Finset.mem_union,
          mem_cyc, mem_cyc, mem_cyc] at heL
        rcases heL with he1 | (he2 | he3) | he4
        · have hac1 := mem_of_mem_cycleEdges he1 hae
          by_cases hau : a = u
          · subst hau
            exact haoff hu_mem
          · have h2 := two_le_deg_of_mem (hB d hd) hdL' had
            have h3 := hoff a hac1 hau
            omega
        · have := mem_of_mem_cycleEdges he2 hae
          rw [List.mem_append, List.mem_singleton] at this
          rcases this with h' | h'
          · exact haoff (List.mem_append_left _ h')
          · exact haoff (h' ▸ List.mem_append_right _ (List.mem_cons_self ..))
        · exact haoff (List.mem_append_right _ (mem_of_mem_cycleEdges he3 hae))
        · obtain ⟨g, hg, heg⟩ := mem_cycs.1 he4
          have hgd : g ≠ d := by
            rintro rfl
            exact hed (mem_cyc.2 heg)
          exact VDisj.not_mem hBvd hg hd hgd (mem_of_mem_cycleEdges heg hae) had)
      obtain ⟨e, he⟩ := hc1ne
      have h1 : e ∈ L \ cyc c1 := hdL' (heq ▸ hsub1 he)
      exact (Finset.mem_sdiff.1 h1).2 he
    have hLeq : L = cyc c1 ∪ cyc (t1 ++ [v]) ∪ cyc (v :: t2) := by
      rw [hL1, hLB, hBe, Finset.union_empty, cycs_chain2, Finset.union_assoc]
    -- vertices of `c1` other than `u` are on neither chain cycle
    have hc1P : ∀ y ∈ c1, y ≠ u → y ∉ t1 ++ [v] := fun y hy hyu hyP => by
      have h2 := two_le_deg_of_mem hP hPsub hyP
      have h3 := hoff y hy hyu
      omega
    have hc1Q : ∀ y ∈ c1, y ≠ u → y ∉ v :: t2 := fun y hy hyu hyQ => by
      have h2 := two_le_deg_of_mem hQ hQsub hyQ
      have h3 := hoff y hy hyu
      omega
    right
    rcases hu_ch with hut1 | hut2
    · have huP : u ∈ t1 ++ [v] := List.mem_append_left _ hut1
      have huQ : u ∉ v :: t2 := fun h => by
        rcases List.mem_cons.1 h with h' | h'
        · exact hne h'
        · exact ht12 u hut1 h'
      refine ⟨c1.length, (t1 ++ [v]).length, (v :: t2).length, h31,
        (isCycleList_iff.1 hP).2, (isCycleList_iff.1 hQ).2, ?_⟩
      refine isChain_three hc1 hP hQ ?_ hPQ ?_ huv hLeq
      · intro y
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hyu
          exact hc1P y h1 hyu h2
        · rintro rfl
          exact ⟨hu1, huP⟩
      · intro y hy hyQ
        by_cases hyu : y = u
        · subst hyu
          exact huQ hyQ
        · exact hc1Q y hy hyu hyQ
    · have huQ : u ∈ v :: t2 := List.mem_cons_of_mem _ hut2
      have huP : u ∉ t1 ++ [v] := fun h => by
        rw [List.mem_append, List.mem_singleton] at h
        rcases h with h' | h'
        · exact ht12 u h' hut2
        · exact hne h'
      refine ⟨c1.length, (v :: t2).length, (t1 ++ [v]).length, h31,
        (isCycleList_iff.1 hQ).2, (isCycleList_iff.1 hP).2, ?_⟩
      refine isChain_three hc1 hQ hP ?_ (fun y => by rw [and_comm]; exact hPQ y) ?_ huv ?_
      · intro y
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hyu
          exact hc1Q y h1 hyu h2
        · rintro rfl
          exact ⟨hu1, huQ⟩
      · intro y hy hyP
        by_cases hyu : y = u
        · subst hyu
          exact huP hyP
        · exact hc1P y hy hyu hyP
      · rw [hLeq, Finset.union_assoc, Finset.union_assoc, Finset.union_comm (cyc (t1 ++ [v]))]

end Class

end Alspach
