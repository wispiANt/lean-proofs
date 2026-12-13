module

public import Alspach.ThomasonSub
public import Alspach.LongL33

@[expose] public section

/-!
# Bryant–Horsley 2009 ("Long"), Lemma 3.4 and Lemma 1.2, `n` odd

Source: D. Bryant and D. Horsley, *Decompositions of complete graphs into long cycles* (Long),
Bull. London Math. Soc. 41(5) (2009), 927–934, doi:10.1112/blms/bdp069;
Lemmas 3.4 and 1.2 (Lemma 3.4 and the proof of Lemma 1.2 are on page 932).

**Long Lemma 3.4.** If the leave `L` of an `(M)*`-packing is `A₁ ∪ A₂` (edge-disjoint cycles,
`a₁ < a₂`) and `L` has at least two vertices of degree 4, then some `(M)*`-packing has a leave of
the same degree sequence that decomposes into an `(a₁+1)`-cycle and an `(a₂−1)`-cycle.

Proof (Long):
1. `L` has a second decomposition `{B₁, B₂} ≠ {A₁, A₂}` into two cycles (Thomason, Long's
   Theorem 3.1). Here: `second_dec`, a bridge from cycle lists to the edge-set form of
   `Thomason.sub_second_decomposition` and back. The way back extracts a cycle list
   from an edge set that is a cycle (`extract`: a longest path closes up).
2. With `b₁ ≤ b₂`, `b₁ < a₂`; apply Lemma 3.3 (`long_lemma_3_3`) `a₂ − b₁ − 1` times
   (`iter`); the last pair `{B₁, B₂}` then has lengths `a₂ − 1, a₁ + 1`.
"Same degree sequence" is the statement `LongLemma34` (LongSwitch.lean) asks for: the number of
shared vertices is unchanged (the permutations `σ` of Lemma 3.3 are composed).

**Long Lemma 1.2** is then `longLemma12_of_longLemma34` (LongSwitch.lean).
-/

namespace Alspach

section LongL34

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace L34

open Finset

/-! ## Endpoints of an edge of `K_V` as a multigraph edge -/

theorem ex_st (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e :=
  Sym2.ind (f := fun e => ∃ p : V × V, s(p.1, p.2) = e) (fun a b => ⟨(a, b), rfl⟩) e

noncomputable def pE (e : Sym2 V) : V × V := Classical.choose (ex_st e)

noncomputable def sE (e : Sym2 V) : V := (pE e).1

noncomputable def tE (e : Sym2 V) : V := (pE e).2

theorem st_eq (e : Sym2 V) : s(sE e, tE e) = e := Classical.choose_spec (ex_st e)

theorem mem_st (e : Sym2 V) (v : V) : v ∈ e ↔ sE e = v ∨ tE e = v := by
  have h := st_eq e
  constructor
  · intro hv
    rw [← h, Sym2.mem_iff] at hv
    rcases hv with hv | hv
    · exact Or.inl hv.symm
    · exact Or.inr hv.symm
  · rintro (hv | hv)
    · rw [← h, ← hv]; exact Sym2.mem_mk_left _ _
    · rw [← h, ← hv]; exact Sym2.mem_mk_right _ _

theorem st_ne {e : Sym2 V} (he : ¬ e.IsDiag) : sE e ≠ tE e := by
  intro h
  apply he
  rw [← st_eq e, h]
  exact Sym2.mk_isDiag_iff.2 rfl

theorem adj_iff {H : Finset (Sym2 V)} {a b : V} :
    Thomason.Adj sE tE H a b ↔ s(a, b) ∈ H := by
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← st_eq e, h1, h2] at he; exact he
    · rw [← st_eq e, h1, h2, Sym2.eq_swap] at he; exact he
  · intro h
    refine ⟨s(a, b), h, ?_⟩
    rcases Sym2.eq_iff.1 (st_eq s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

theorem rtg_adj {H : Finset (Sym2 V)} {x y : V}
    (h : Relation.ReflTransGen (Thomason.Adj sE tE H) x y) :
    Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (adj_iff.1 hbc)

/-- Thomason's degree is the number of edges at `v`, for a loopless edge set. -/
theorem tdeg_eq {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (v : V) :
    Thomason.deg sE tE H v = (H.filter (fun e => v ∈ e)).card := by
  rw [Finset.card_filter]
  unfold Thomason.deg
  refine Finset.sum_congr rfl fun e he => ?_
  have hne := st_ne (hH e he)
  unfold Thomason.inc
  by_cases h1 : sE e = v
  · have h2 : ¬ tE e = v := fun h2 => hne (h1.trans h2.symm)
    rw [if_pos h1, if_neg h2, if_pos ((mem_st e v).2 (Or.inl h1))]
  · by_cases h2 : tE e = v
    · rw [if_neg h1, if_pos h2, if_pos ((mem_st e v).2 (Or.inr h2))]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => ((mem_st e v).1 h).elim h1 h2)]

/-- A cycle has two edges at each of its vertices and none elsewhere. -/
theorem filter_cyc {X : List V} (hX : IsCycleList X) (v : V) :
    ((cycleEdges X).toFinset.filter (fun e => v ∈ e)).card = if v ∈ X then 2 else 0 := by
  split_ifs with hv
  · obtain ⟨y, z, hyz, h⟩ := L33.nbrs hX hv
    have : (cycleEdges X).toFinset.filter (fun e => v ∈ e) = {s(v, y), s(v, z)} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hve⟩
        obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hve
        rcases (h b).1 he with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(h y).2 (Or.inl rfl), Sym2.mem_mk_left _ _⟩
        · exact ⟨(h z).2 (Or.inr rfl), Sym2.mem_mk_left _ _⟩
    rw [this, Finset.card_pair_eq_two_iff]
    intro h'
    exact hyz (Sym2.congr_right.1 h')
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hve
    exact hv (mem_of_mem_cycleEdges (List.mem_toFinset.1 he) hve)

/-- A cycle list gives a cycle in Thomason's edge-set sense. -/
theorem cyc_of_list {Vs : Finset V} {X : List V} (hX : IsCycleList X) :
    Thomason.Cyc Vs sE tE (cycleEdges X).toFinset := by
  have hnd : ∀ e ∈ (cycleEdges X).toFinset, ¬ e.IsDiag :=
    fun e he => not_isDiag_of_mem_cycleEdges hX (List.mem_toFinset.1 he)
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := X) (by have := hX.2; omega)
  refine ⟨?_, fun v _ => ?_, fun x _ y _ hx hy => ?_⟩
  · obtain ⟨y, z, _, hn⟩ := L33.nbrs hX ha
    exact ⟨s(a, y), List.mem_toFinset.2 ((hn y).2 (Or.inl rfl))⟩
  · rw [tdeg_eq hnd, filter_cyc hX v]
    split_ifs <;> simp
  · rw [tdeg_eq hnd, filter_cyc hX] at hx
    rw [tdeg_eq hnd, filter_cyc hX] at hy
    have hxX : x ∈ X := by
      by_contra h; rw [if_neg h] at hx; exact absurd hx (lt_irrefl 0)
    have hyX : y ∈ X := by
      by_contra h; rw [if_neg h] at hy; exact absurd hy (lt_irrefl 0)
    refine L33.cycle_closed (fun b => Relation.ReflTransGen (Thomason.Adj sE tE _) x b) hxX
      Relation.ReflTransGen.refl ?_ y hyX
    intro a b hab hxa
    exact hxa.tail (adj_iff.2 (List.mem_toFinset.2 hab))

/-! ## Extracting a cycle list from an edge set that is a cycle -/

/-- `p` is a path whose edges lie in `H`. -/
abbrev IsPath (H : Finset (Sym2 V)) (p : List V) : Prop := p.Nodup ∧ ∀ e ∈ pe p, e ∈ H

/-- A path that cannot be extended at its head `h'`. -/
theorem max_path (H : Finset (Sym2 V)) : ∀ (n : ℕ) (h : V) (r : List V),
    Fintype.card V ≤ r.length + n → IsPath H (h :: r) → r ≠ [] →
    ∃ h' r', IsPath H (h' :: r') ∧ r' ≠ [] ∧ ∀ y, s(h', y) ∈ H → y ∈ h' :: r' := by
  intro n
  induction n with
  | zero =>
    intro h r hn hp _
    have := hp.1.length_le_card
    simp only [List.length_cons] at this
    omega
  | succ n ih =>
    intro h r hn hp hr
    by_cases hx : ∃ y, s(h, y) ∈ H ∧ y ∉ h :: r
    · obtain ⟨y, hy, hyn⟩ := hx
      refine ih y (h :: r) (by simp only [List.length_cons]; omega)
        ⟨List.nodup_cons.2 ⟨hyn, hp.1⟩, ?_⟩ (by simp)
      intro e he
      rw [pe_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rw [Sym2.eq_swap]; exact hy
      · exact hp.2 e he
    · push_neg at hx
      exact ⟨h, r, hp, hr, hx⟩

/-- A maximal path in a graph of maximum degree 2 closes into a cycle through its head. -/
theorem close_path {H : Finset (Sym2 V)} (hnd : ∀ e ∈ H, ¬ e.IsDiag)
    (hdeg : ∀ v, (H.filter (fun e => v ∈ e)).card = 0 ∨ (H.filter (fun e => v ∈ e)).card = 2)
    {h : V} {r : List V} (hp : IsPath H (h :: r)) (hr : r ≠ [])
    (hmax : ∀ y, s(h, y) ∈ H → y ∈ h :: r) :
    ∃ B, IsCycleList B ∧ h ∈ B ∧ ∀ e ∈ cycleEdges B, e ∈ H := by
  obtain ⟨x1, r1, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hx1 : s(h, x1) ∈ H := hp.2 _ (by rw [pe_cons_cons]; exact List.mem_cons_self)
  have hcard : (H.filter (fun e => h ∈ e)).card = 2 := by
    rcases hdeg h with h0 | h2
    · exfalso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 hx1 (Sym2.mem_mk_left _ _)
    · exact h2
  obtain ⟨e2, he2, hne2⟩ :=
    Finset.exists_mem_ne (s := H.filter (fun e => h ∈ e)) (by omega) s(h, x1)
  obtain ⟨he2H, hhe2⟩ := Finset.mem_filter.1 he2
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hhe2
  have hyx1 : y ≠ x1 := fun h' => hne2 (by rw [h'])
  have hyh : y ≠ h := fun h' => hnd _ he2H (Sym2.mk_isDiag_iff.2 h'.symm)
  have hy : y ∈ r1 := by
    rcases List.mem_cons.1 (hmax y he2H) with h' | h'
    · exact absurd h' hyh
    · rcases List.mem_cons.1 h' with h'' | h''
      · exact absurd h'' hyx1
      · exact h''
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
  have hN := hp.1
  have hN1 := List.nodup_cons.1 hN
  have hN2 : ((x1 :: l1) ++ y :: l2).Nodup := hN1.2
  have hdj := List.disjoint_of_nodup_append hN2
  cases l2 with
  | cons c l2' =>
    exfalso
    have hcl : c ∉ x1 :: l1 := fun h' => hdj h' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hhc : h ≠ c := by
      intro h'
      apply hN1.1
      rw [h']
      simp
    have hql := lastOr_mem_tail y h x1 l1
    obtain ⟨q, hq⟩ : ∃ q, lastOr y (h :: x1 :: l1) = q := ⟨_, rfl⟩
    rw [hq] at hql
    have hhq : h ≠ q := by
      intro h'
      apply hN1.1
      have : h ∈ x1 :: l1 := by rw [h']; exact hql
      exact List.mem_append_left _ this
    have hqc : q ≠ c := fun h' => hcl (h' ▸ hql)
    have hpe : ∀ e, e ∈ pe ((h :: x1 :: l1) ++ [y]) ∨ e ∈ pe (y :: c :: l2') → e ∈ H := by
      intro e he
      apply hp.2
      show e ∈ pe ((h :: x1 :: l1) ++ y :: c :: l2')
      rw [pe_append, List.mem_append]
      exact he
    have ea : s(q, y) ∈ H := hpe _ (Or.inl (by
      rw [pe_snoc, List.mem_append, hq]
      exact Or.inr (List.mem_singleton_self _)))
    have eb : s(y, c) ∈ H := hpe _ (Or.inr (by rw [pe_cons_cons]; exact List.mem_cons_self))
    have hsub : ({s(y, q), s(y, c), s(y, h)} : Finset (Sym2 V)) ⊆
        H.filter (fun e => y ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter]
      rcases he with rfl | rfl | rfl
      · exact ⟨by rw [Sym2.eq_swap]; exact ea, Sym2.mem_mk_left _ _⟩
      · exact ⟨eb, Sym2.mem_mk_left _ _⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact he2H, Sym2.mem_mk_left _ _⟩
    have h3 : ({s(y, q), s(y, c), s(y, h)} : Finset (Sym2 V)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, fun h' => hqc (Sym2.congr_right.1 h'),
        fun h' => hhq.symm (Sym2.congr_right.1 h'), fun h' => hhc.symm (Sym2.congr_right.1 h'), rfl⟩
    have := Finset.card_le_card hsub
    rcases hdeg y with h0 | h2 <;> omega
  | nil =>
    refine ⟨h :: x1 :: (l1 ++ [y]), ⟨hN, ?_⟩, List.mem_cons_self, ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_singleton]; omega
    have hl : lastOr h (h :: x1 :: (l1 ++ [y])) = y := lastOr_cons_append_single h x1 l1 y
    intro e he
    rw [cycleEdges_cons] at he
    have he' : e ∈ pe (h :: x1 :: (l1 ++ [y])) ++ [s(lastOr h (h :: x1 :: (l1 ++ [y])), h)] := by
      rw [← pe_snoc]; exact he
    rw [List.mem_append, hl, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact hp.2 e he'
    · rw [Sym2.eq_swap]; exact he2H

/-- A cycle inside a connected edge set of maximum degree 2 is all of it. -/
theorem cover {H : Finset (Sym2 V)}
    (hdeg : ∀ v, (H.filter (fun e => v ∈ e)).card = 0 ∨ (H.filter (fun e => v ∈ e)).card = 2)
    (hcon : ∀ x y, (∃ e ∈ H, x ∈ e) → (∃ e ∈ H, y ∈ e) →
      Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y)
    {B : List V} (hB : IsCycleList B) {h : V} (hh : h ∈ B) (hBH : ∀ e ∈ cycleEdges B, e ∈ H) :
    (cycleEdges B).toFinset = H := by
  have loc : ∀ v ∈ B, ∀ e ∈ H, v ∈ e → e ∈ cycleEdges B := by
    intro v hv e he hve
    have hsub : (cycleEdges B).toFinset.filter (fun e => v ∈ e) ⊆ H.filter (fun e => v ∈ e) := by
      intro x hx
      rw [Finset.mem_filter, List.mem_toFinset] at hx
      exact Finset.mem_filter.2 ⟨hBH x hx.1, hx.2⟩
    have hc := filter_cyc hB v
    rw [if_pos hv] at hc
    have heq := Finset.eq_of_subset_of_card_le hsub (by rcases hdeg v with h0 | h2 <;> omega)
    have : e ∈ (cycleEdges B).toFinset.filter (fun e => v ∈ e) := by
      rw [heq]; exact Finset.mem_filter.2 ⟨he, hve⟩
    exact List.mem_toFinset.1 (Finset.mem_filter.1 this).1
  have reach : ∀ x, Relation.ReflTransGen (fun a b => s(a, b) ∈ H) h x → x ∈ B := by
    intro x hx
    induction hx with
    | refl => exact hh
    | tail _ hbc ih =>
      exact mem_of_mem_cycleEdges (loc _ ih _ hbc (Sym2.mem_mk_left _ _)) (Sym2.mem_mk_right _ _)
  have hh' : ∃ e ∈ H, h ∈ e := by
    obtain ⟨y, z, _, hn⟩ := L33.nbrs hB hh
    exact ⟨s(h, y), hBH _ ((hn y).2 (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
  ext e
  rw [List.mem_toFinset]
  constructor
  · exact hBH e
  · intro he
    have hx : sE e ∈ e := (mem_st e _).2 (Or.inl rfl)
    exact loc _ (reach _ (hcon h _ hh' ⟨e, he, hx⟩)) e he hx

theorem extract {H : Finset (Sym2 V)} (hne : H.Nonempty) (hnd : ∀ e ∈ H, ¬ e.IsDiag)
    (hdeg : ∀ v, (H.filter (fun e => v ∈ e)).card = 0 ∨ (H.filter (fun e => v ∈ e)).card = 2)
    (hcon : ∀ x y, (∃ e ∈ H, x ∈ e) → (∃ e ∈ H, y ∈ e) →
      Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y) :
    ∃ B, IsCycleList B ∧ (cycleEdges B).toFinset = H := by
  obtain ⟨e0, he0⟩ := hne
  have hab := st_ne (hnd e0 he0)
  have hp0 : IsPath H [sE e0, tE e0] := by
    refine ⟨List.nodup_cons.2 ⟨fun h => hab (List.mem_singleton.1 h), List.nodup_singleton _⟩, ?_⟩
    intro e he
    rw [pe_cons_cons, pe_single, List.mem_singleton] at he
    rw [he, st_eq]; exact he0
  obtain ⟨h, r, hp, hr, hmax⟩ := max_path H (Fintype.card V) (sE e0) [tE e0]
    (by simp only [List.length_singleton]; omega) hp0 (by simp)
  obtain ⟨B, hB, hhB, hBH⟩ := close_path hnd hdeg hp hr hmax
  exact ⟨B, hB, cover hdeg hcon hB hhB hBH⟩

/-- The way back: a Thomason cycle inside a loopless edge set is the edge set of a cycle list. -/
theorem extract_cyc {Vs : Finset V} {L H : Finset (Sym2 V)} (hWF : Thomason.WF Vs L sE tE)
    (hLnd : ∀ e ∈ L, ¬ e.IsDiag) (hHL : H ⊆ L) (hc : Thomason.Cyc Vs sE tE H) :
    ∃ B, IsCycleList B ∧ (cycleEdges B).toFinset = H := by
  obtain ⟨hne, hdeg, hcon⟩ := hc
  have hnd : ∀ e ∈ H, ¬ e.IsDiag := fun e he => hLnd e (hHL he)
  have hinV : ∀ v, ∀ e ∈ H, v ∈ e → v ∈ Vs := by
    intro v e he hv
    rcases (mem_st e v).1 hv with h | h
    · rw [← h]; exact (hWF e (hHL he)).1
    · rw [← h]; exact (hWF e (hHL he)).2
  refine extract hne hnd ?_ ?_
  · intro v
    by_cases hv : v ∈ Vs
    · rw [← tdeg_eq hnd]; exact hdeg v hv
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve
      exact hv (hinV v e he hve)
  · rintro x y ⟨e, he, hxe⟩ ⟨f, hf, hyf⟩
    have hx0 : 0 < Thomason.deg sE tE H x := by
      rw [tdeg_eq hnd]; exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩⟩
    have hy0 : 0 < Thomason.deg sE tE H y := by
      rw [tdeg_eq hnd]; exact Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hyf⟩⟩
    exact rtg_adj (hcon x (hinV x e he hxe) y (hinV y f hf hyf) hx0 hy0)

/-! ## The second decomposition of the leave (Long, proof of Lemma 3.4, first paragraph) -/

/-- `Finset.mem_sdiff` for any decidability instance (Thomason's files use the classical one). -/
theorem mem_sdiff_any {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @SDiff.sdiff (Finset α) (@Finset.instSDiff α inst) s t ↔ a ∈ s ∧ a ∉ t := by
  letI := inst; exact Finset.mem_sdiff

/-- `{A₁, A₂}` and `{B₁, B₂}` are different decompositions (as unordered pairs of edge sets). -/
abbrev Dist (A₁ A₂ B₁ B₂ : List V) : Prop :=
  ¬ (((cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset ∧
        (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset) ∨
      ((cycleEdges A₁).toFinset = (cycleEdges B₂).toFinset ∧
        (cycleEdges A₂).toFinset = (cycleEdges B₁).toFinset))

theorem isDecomp_of_split {L H : Finset (Sym2 V)} {B₁ B₂ : List V} (hB1 : IsCycleList B₁)
    (hB2 : IsCycleList B₂) (hE1 : ∀ e, e ∈ cycleEdges B₁ ↔ e ∈ H)
    (hE2 : ∀ e, e ∈ cycleEdges B₂ ↔ e ∈ L ∧ e ∉ H) (hHL : H ⊆ L) :
    IsDecomp L [B₁, B₂] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hB1
    · exact hB2
  · rw [edgesOf_pair]
    refine List.Nodup.append (nodup_cycleEdges hB1) (nodup_cycleEdges hB2) ?_
    intro e h1 h2
    exact ((hE2 e).1 h2).2 ((hE1 e).1 h1)
  · intro e he
    rw [edgesOf_pair, List.mem_append] at he
    rcases he with he | he
    · exact hHL ((hE1 e).1 he)
    · exact ((hE2 e).1 he).1
  · intro e he
    rw [edgesOf_pair, List.mem_append]
    by_cases h : e ∈ H
    · exact Or.inl ((hE1 e).2 h)
    · exact Or.inr ((hE2 e).2 ⟨he, h⟩)

/-- **Long, Lemma 3.4, first step** (Theorem 3.1 through `sub_second_decomposition`): a leave
`A₁ ∪ A₂` with at least two shared vertices has a second decomposition into two cycles. -/
theorem second_dec {L : Finset (Sym2 V)} {A₁ A₂ : List V} (hA : IsDecomp L [A₁, A₂])
    (hk : 2 ≤ (A₁.toFinset ∩ A₂.toFinset).card) :
    ∃ B₁ B₂ : List V, IsDecomp L [B₁, B₂] ∧ Dist A₁ A₂ B₁ B₂ := by
  have hX1 := L33.d2_cycX hA
  have hX2 := L33.d2_cycY hA
  have hL : ∀ e, e ∈ L ↔ e ∈ cycleEdges A₁ ∨ e ∈ cycleEdges A₂ := L33.d2_iff hA
  have hdisj : ∀ e, e ∈ cycleEdges A₁ → e ∈ cycleEdges A₂ → False :=
    fun e h1 h2 => L33.d2_disj hA h1 h2
  have hLnd : ∀ e ∈ L, ¬ e.IsDiag := by
    intro e he
    rcases (hL e).1 he with h | h
    · exact not_isDiag_of_mem_cycleEdges hX1 h
    · exact not_isDiag_of_mem_cycleEdges hX2 h
  have hE1L : (cycleEdges A₁).toFinset ⊆ L := fun e he => (hL e).2 (Or.inl (List.mem_toFinset.1 he))
  have hWF : Thomason.WF (A₁.toFinset ∪ A₂.toFinset) L sE tE := by
    intro e he
    have hv : ∀ v, v ∈ e → v ∈ A₁.toFinset ∪ A₂.toFinset := by
      intro v hv
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      rcases (hL e).1 he with h | h
      · exact Or.inl (mem_of_mem_cycleEdges h hv)
      · exact Or.inr (mem_of_mem_cycleEdges h hv)
    exact ⟨hv _ ((mem_st e _).2 (Or.inl rfl)), hv _ ((mem_st e _).2 (Or.inr rfl))⟩
  have hloop : ∀ e ∈ L, sE e ≠ tE e := fun e he => st_ne (hLnd e he)
  have hdegL : ∀ v, Thomason.deg sE tE L v =
      (if v ∈ A₁ then 2 else 0) + (if v ∈ A₂ then 2 else 0) := by
    intro v
    rw [tdeg_eq hLnd, ← filter_cyc hX1 v, ← filter_cyc hX2 v, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset, hL]
      tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
      exact hdisj e h1.1 h2.1
  have h24 : ∀ v ∈ A₁.toFinset ∪ A₂.toFinset,
      Thomason.deg sE tE L v = 2 ∨ Thomason.deg sE tE L v = 4 := by
    intro v hv
    rw [hdegL]
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hv
    rcases hv with hv | hv
    · rw [if_pos hv]
      by_cases h2 : v ∈ A₂
      · rw [if_pos h2]; right; rfl
      · rw [if_neg h2]; left; rfl
    · rw [if_pos hv]
      by_cases h1 : v ∈ A₁
      · rw [if_pos h1]; right; rfl
      · rw [if_neg h1]; left; rfl
  have hsd : ∀ e, e ∈ L ∧ e ∉ (cycleEdges A₁).toFinset ↔ e ∈ (cycleEdges A₂).toFinset := by
    intro e
    rw [List.mem_toFinset, List.mem_toFinset, hL]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, fun h' => hdisj e h' h⟩
  have hDec : Thomason.Dec (A₁.toFinset ∪ A₂.toFinset) L sE tE (cycleEdges A₁).toFinset := by
    refine ⟨hE1L, cyc_of_list hX1, ?_⟩
    convert (cyc_of_list (Vs := A₁.toFinset ∪ A₂.toFinset) hX2) using 1
    ext e
    rw [mem_sdiff_any]
    exact hsd e
  obtain ⟨H1, hH1, hne1, hne2⟩ := Thomason.sub_second_decomposition hWF hloop h24 (by
    refine le_trans hk (Finset.card_le_card ?_)
    intro v hv
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hv
    rw [Finset.mem_filter, hdegL, if_pos hv.1, if_pos hv.2]
    exact ⟨Finset.mem_union_left _ (List.mem_toFinset.2 hv.1), rfl⟩) hDec
  obtain ⟨hsub1, hc1, hc2⟩ := hH1
  obtain ⟨B₁, hB1, hE1⟩ := extract_cyc hWF hLnd hsub1 hc1
  obtain ⟨B₂, hB2, hE2⟩ := extract_cyc hWF hLnd (fun e he => (mem_sdiff_any.1 he).1) hc2
  have hdec : IsDecomp L [B₁, B₂] := by
    refine isDecomp_of_split hB1 hB2 (H := H1) (fun e => ?_) (fun e => ?_) hsub1
    · rw [← List.mem_toFinset, hE1]
    · rw [← List.mem_toFinset, hE2, mem_sdiff_any]
  refine ⟨B₁, B₂, hdec, ?_⟩
  rintro (⟨h1, -⟩ | ⟨-, h2⟩)
  · exact hne1 (by rw [← hE1, ← h1])
  · apply hne2
    rw [← hE1, ← h2]
    ext e
    rw [mem_sdiff_any]
    exact (hsd e).symm

/-! ## Iterating Lemma 3.3 (Long, proof of Lemma 3.4, second paragraph) -/

/-- The shared vertices of a leave that is two edge-disjoint cycles do not depend on the
decomposition (they are its vertices of degree 4). -/
theorem shared_iff {L : Finset (Sym2 V)} {X₁ X₂ Y₁ Y₂ : List V} (hX : IsDecomp L [X₁, X₂])
    (hY : IsDecomp L [Y₁, Y₂]) (a : V) : (a ∈ X₁ ∧ a ∈ X₂) ↔ (a ∈ Y₁ ∧ a ∈ Y₂) := by
  have key : ∀ {X₁ X₂ Y₁ Y₂ : List V}, IsDecomp L [X₁, X₂] → IsDecomp L [Y₁, Y₂] →
      a ∈ X₁ → a ∈ X₂ → a ∈ Y₁ ∧ a ∈ Y₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY h1 h2
    constructor
    · by_contra h3; exact L33.four_edges hX hY h1 h2 h3
    · by_contra h3; exact L33.four_edges hX (L33.d2_comm hY) h1 h2 h3
  exact ⟨fun ⟨h1, h2⟩ => key hX hY h1 h2, fun ⟨h1, h2⟩ => key hY hX h1 h2⟩

/-- Apply Lemma 3.3 `k + 1` times, where `b₁ + 1 + k = a₂`. -/
theorem iter {a₁ a₂ : ℕ} {Sh : V → Prop} : ∀ (k : ℕ) (P : List (List V)) (A₁ A₂ B₁ B₂ : List V),
    IsPacking (completeEdges V) P →
    IsDecomp (leave (completeEdges V) P) [A₁, A₂] →
    IsDecomp (leave (completeEdges V) P) [B₁, B₂] →
    A₁.length = a₁ → A₂.length = a₂ → B₁.length + 1 + k = a₂ →
    B₁.length + B₂.length = a₁ + a₂ → Dist A₁ A₂ B₁ B₂ →
    (∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁ ∧ a ∈ A₂ ↔ Sh (σ a))) →
    ∃ (P' : List (List V)) (D₁ D₂ : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
      D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
      ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a)) := by
  intro k
  induction k with
  | zero =>
    intro P A₁ A₂ B₁ B₂ hP hA hB _ _ hb hs _ hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    refine ⟨P, B₂, B₁, hP, rfl, L33.d2_comm hB, by omega, by omega, σ, fun a => ?_⟩
    rw [← hσ a, shared_iff hA hB a]
    exact and_comm
  | succ k ih =>
    intro P A₁ A₂ B₁ B₂ hP hA hB h1 h2 hb hs hne hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    obtain ⟨P', hP', hlen, hout⟩ := long_lemma_3_3 hP hA hB (by omega) hne
    rcases hout with ⟨D₁, D₂, hD, hd1, hd2, τ, hτ⟩ |
        ⟨A₁', A₂', B₁', B₂', hA', hB', ha1, ha2, hb1, hb2, hne', τ, hτ⟩
    · refine ⟨P', D₁, D₂, hP', hlen, hD, by omega, by omega, τ.trans σ, fun a => ?_⟩
      rw [Equiv.trans_apply, hτ a, hσ (τ a)]
    · obtain ⟨P'', D₁, D₂, hP'', hlen', rest⟩ :=
        ih P' A₁' A₂' B₁' B₂' hP' hA' hB' (by omega) (by omega) (by omega) (by omega) hne'
          ⟨τ.trans σ, fun a => by rw [Equiv.trans_apply, hτ a, hσ (τ a)]⟩
      exact ⟨P'', D₁, D₂, hP'', hlen'.trans hlen, rest⟩

end L34

open L34 in
/-- **Long, Lemma 3.4** (page 932), `n` odd, as the Prop `LongLemma34` of LongSwitch.lean. -/
theorem long_lemma_3_4 : LongLemma34 V := by
  intro P A₁ A₂ hP hA hlt hk
  obtain ⟨B₁, B₂, hB, hne⟩ := second_dec hA hk
  have hsA := hA.sum_length
  have hsB := hB.sum_length
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsA hsB
  obtain ⟨C₁, C₂, hC, hneC, hle, hsC⟩ : ∃ C₁ C₂ : List V,
      IsDecomp (leave (completeEdges V) P) [C₁, C₂] ∧ Dist A₁ A₂ C₁ C₂ ∧
        C₁.length ≤ C₂.length ∧ C₁.length + C₂.length = A₁.length + A₂.length := by
    by_cases h : B₁.length ≤ B₂.length
    · exact ⟨B₁, B₂, hB, hne, h, by omega⟩
    · exact ⟨B₂, B₁, L33.d2_comm hB, fun hc => hne hc.symm, by omega, by omega⟩
  obtain ⟨P', D₁, D₂, hP', hlen, hD, h1, h2, σ, hσ⟩ :=
    iter (a₁ := A₁.length) (a₂ := A₂.length) (Sh := fun x => x ∈ A₁ ∧ x ∈ A₂)
      (A₂.length - C₁.length - 1) P A₁ A₂ C₁ C₂ hP hA hC rfl rfl (by omega) (by omega) hneC
      ⟨Equiv.refl V, fun _ => Iff.rfl⟩
  refine ⟨P', D₁, D₂, hP', hlen, hD, h1, h2, ?_⟩
  have hmap : A₁.toFinset ∩ A₂.toFinset = (D₁.toFinset ∩ D₂.toFinset).map σ.toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, Finset.mem_inter, Finset.mem_inter, List.mem_toFinset,
      List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, hσ]
    simp
  rw [hmap, Finset.card_map]

/-- **Long, Lemma 1.2** (page 928), `n` odd: from Lemma 3.4 by repetition
(`longLemma12_of_longLemma34`, LongSwitch.lean). -/
theorem long_lemma_1_2 : LongLemma12 V := longLemma12_of_longLemma34 long_lemma_3_4

end LongL34

end Alspach
