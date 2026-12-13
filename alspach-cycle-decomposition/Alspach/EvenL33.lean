module

public import Alspach.EvenL32
public import Alspach.LongL33

@[expose] public section

/-!
# Long Lemma 3.3, `n` even (packings `{F} ∪ P` with a 1-factor `F`)

The odd proof (`LongL33.lean`) carried over. The packing-free helpers of namespace `L33`
(neighbours, `four_edges`, `subst_cycle`, `swap_card`, `InS`, ...) are reused as they are.
Here `Out33E`, `case1_iiE`, `case1E`, `case2E`, `walkE` and the lemma are the odd ones with
`IsEvenPacking F P` and `evenLeave F P`, calling `even_long_lemma_3_2_card`. The leave-size
comparison (`evenLeave_card_eq`) uses `|F'| = |F|`, which the even Lemma 3.2 returns.
-/

namespace Alspach

section EvenL33

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace E33

open L33

/-- Two even packings with 1-factors of the same size and the same cycle lengths have leaves
of the same size. -/
theorem evenLeave_card_eq {F F' : Finset (Sym2 V)} {P P' : List (List V)}
    (hP : IsEvenPacking F P) (hP' : IsEvenPacking F' P') (hc : F'.card = F.card)
    (h : P'.map List.length = P.map List.length) :
    (evenLeave F' P').card = (evenLeave F P).card := by
  have hsub : ∀ {G : Finset (Sym2 V)}, IsOneFactor G →
      (completeEdges V \ G).card + G.card = (completeEdges V).card := by
    intro G hG
    have h1 := Finset.card_sdiff_add_card_inter (completeEdges V) G
    rwa [Finset.inter_eq_right.2 (fun e he => mem_completeEdges.2 (hG.1 e he))] at h1
  have h1 := hP.packing.sum_add_card_leave
  have h2 := hP'.packing.sum_add_card_leave
  have h3 := hsub hP.oneFactor
  have h4 := hsub hP'.oneFactor
  rw [h] at h2
  unfold evenLeave
  omega

/-! ## The conclusion of Lemma 3.3 -/

/-- Long Lemma 3.3's conclusion for a packing `P` with leave lengths `a₁ a₂ b₁ b₂`; `Sh` is the
set of shared (degree-4) vertices of `A₁, A₂`. -/
def Out33E (F : Finset (Sym2 V)) (P : List (List V)) (a₁ a₂ b₁ b₂ : ℕ) (Sh : V → Prop) : Prop :=
  ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧ P'.map List.length = P.map List.length ∧
    ((∃ D₁ D₂ : List V, IsDecomp (evenLeave F' P') [D₁, D₂] ∧
        D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a))) ∨
      (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (evenLeave F' P') [A₁', A₂'] ∧
        IsDecomp (evenLeave F' P') [B₁', B₂'] ∧
        A₁'.length = a₁ ∧ A₂'.length = a₂ ∧ B₁'.length = b₁ + 1 ∧ B₂'.length + 1 = b₂ ∧
        ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
            ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ Sh (σ a))))

theorem Out33E.lift {F F' : Finset (Sym2 V)} {P P' : List (List V)} {a₁ a₂ b₁ b₂ : ℕ} {Sh Sh' : V → Prop}
    (τ : Equiv.Perm V) (h : Out33E F' P' a₁ a₂ b₁ b₂ Sh')
    (hlen : P'.map List.length = P.map List.length) (hSh : ∀ a, Sh' a ↔ Sh (τ a)) :
    Out33E F P a₁ a₂ b₁ b₂ Sh := by
  obtain ⟨G, Q, hQ, hQl, h⟩ := h
  refine ⟨G, Q, hQ, hQl.trans hlen, ?_⟩
  rcases h with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ |
      ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ, hσ⟩
  · exact Or.inl ⟨D₁, D₂, hD, h1, h2, σ.trans τ, fun a => (hσ a).trans (hSh _)⟩
  · exact Or.inr ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ.trans τ,
      fun a => (hσ a).trans (hSh _)⟩

/-! ## Case 1 -/

/-- Case 1, outcome (ii) of Lemma 3.2, with `y` the neighbour of `d` on both `A₁` and `B₁`. -/
theorem case1_iiE {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP' : IsEvenPacking F' P')
    (hcard : F'.card = F.card) (hlen : P'.map List.length = P.map List.length) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (evenLeave F P) [A₁, A₂])
    (hB : IsDecomp (evenLeave F P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d e y z : V}
    (hc : c ∉ B₁) (hcA₁ : c ∉ A₁) (hcA₂ : c ∈ A₂) (hdA₁ : d ∈ A₁) (hdA₂ : d ∈ A₂)
    (hdcB₂ : s(d, c) ∈ cycleEdges B₂) (hdeB : s(d, e) ∈ cycleEdges B₁)
    (hnA₂ : ∀ t, s(d, t) ∈ cycleEdges A₂ ↔ t = c ∨ t = e)
    (hnA₁ : ∀ t, s(d, t) ∈ cycleEdges A₁ ↔ t = y ∨ t = z) (hyz : y ≠ z)
    (hdyB : s(d, y) ∈ cycleEdges B₁)
    (hcyL : s(c, y) ∉ evenLeave F P) (hczL : s(c, z) ∉ evenLeave F P)
    (hcyz : s(c, y) ≠ s(c, z))
    (hL' : evenLeave F' P' =
      (evenLeave F P \ {s(d, y), s(d, z)}) ∪ {s(c, y), s(c, z)}) :
    Out33E F P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hB₂c := d2_cycY hB
  have hy : s(d, y) ∈ cycleEdges A₁ := (hnA₁ y).2 (Or.inl rfl)
  have hz : s(d, z) ∈ cycleEdges A₁ := (hnA₁ z).2 (Or.inr rfl)
  have hLmem : ∀ e', e' ∈ evenLeave F' P' ↔
      (e' ∈ evenLeave F P ∧ e' ≠ s(d, y) ∧ e' ≠ s(d, z)) ∨
        e' = s(c, y) ∨ e' = s(c, z) := fun e' => by
    rw [hL']
    exact mem_formula
  -- `A₁' = A₁` with `d` replaced by `c`
  obtain ⟨A₁', R₁, hA₁'c, hA₁'l, hA₁'m, hR₁, hR₁'⟩ := subst_cycle hA₁c hdA₁ hcA₁ hy hz hyz
  have hAd : IsDecomp (evenLeave F' P') [A₁', A₂] := by
    refine isDecomp_swap (R := R₁ ++ cycleEdges A₂) hA ?_ ?_ ?_ hcyL hczL hcyz hLmem
    · rw [edgesOf_pair]
      exact hR₁.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hA₁'c
      · exact hA₂c
    · rw [edgesOf_pair]
      exact hR₁'.append_right _
  -- `B₂ = c, d, z, ...`; `B₂' = c, z, ...`
  have hcdB₂ : s(c, d) ∈ cycleEdges B₂ := by
    rw [Sym2.eq_swap]
    exact hdcB₂
  obtain ⟨x, r, hP2, hE2⟩ := exists_form2 hB₂c hcdB₂
  have hnd2 : (c :: d :: x :: r).Nodup := hP2.nodup_iff.2 hB₂c.1
  have hEB2x : cycleEdges (c :: d :: x :: r) = s(d, c) :: s(d, x) :: pe (x :: (r ++ [c])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons, Sym2.eq_swap (a := d) (b := c)]
  have hdxB₂ : s(d, x) ∈ cycleEdges B₂ :=
    hE2.subset (by rw [hEB2x]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hxc : x ≠ c := by
    intro h
    apply (List.nodup_cons.1 hnd2).1
    rw [h]
    simp
  have hxz : x = z := by
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inr hdxB₂)) with h | h
    · rcases (hnA₁ x).1 h with h' | h'
      · rw [h'] at hdxB₂
        exact absurd hdxB₂ (fun h'' => d2_disj hB hdyB h'')
      · exact h'
    · rcases (hnA₂ x).1 h with h' | h'
      · exact absurd h' hxc
      · rw [h'] at hdxB₂
        exact absurd hdxB₂ (fun h'' => d2_disj hB hdeB h'')
  subst x
  have hr : r ≠ [] := by
    rintro rfl
    apply hczL
    refine (d2_iff hB _).2 (Or.inr (hE2.subset ?_))
    simp only [cycleEdges_cons, List.cons_append, List.nil_append, pe_cons_cons, pe_single]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 Sym2.eq_swap))
  have hB₂'c : IsCycleList (c :: z :: r) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨hc1, hnd1⟩ := List.nodup_cons.1 hnd2
      exact List.nodup_cons.2 ⟨fun h => hc1 (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hnd1).2⟩
    · obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      simp
  have hEB2' : cycleEdges (c :: z :: r) = s(c, z) :: pe (z :: (r ++ [c])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  -- `B₁ = d, y, ...`; `B₁' = d, c, y, ...`
  obtain ⟨x₁, r₁, hP1, hE1⟩ := exists_form2 hB₁c hdyB
  have hnd1 : (d :: y :: x₁ :: r₁).Nodup := hP1.nodup_iff.2 hB₁c.1
  have hcB : c ∉ d :: y :: x₁ :: r₁ := fun h => hc (hP1.subset h)
  have hB₁'c : IsCycleList (d :: c :: y :: x₁ :: r₁) :=
    ⟨(List.Perm.swap c d _).nodup_iff.2 (List.nodup_cons.2 ⟨hcB, hnd1⟩), by simp⟩
  have hEB1 : cycleEdges (d :: y :: x₁ :: r₁) = s(d, y) :: pe (y :: x₁ :: (r₁ ++ [d])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  have hEB1' : cycleEdges (d :: c :: y :: x₁ :: r₁) =
      s(d, c) :: s(c, y) :: pe (y :: x₁ :: (r₁ ++ [d])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  have hBd : IsDecomp (evenLeave F' P') [d :: c :: y :: x₁ :: r₁, c :: z :: r] := by
    refine isDecomp_swap
      (R := s(d, c) :: (pe (y :: x₁ :: (r₁ ++ [d])) ++ pe (z :: (r ++ [c])))) hB ?_ ?_ ?_
      hcyL hczL hcyz hLmem
    · rw [edgesOf_pair]
      refine (hE1.symm.append hE2.symm).trans ?_
      rw [hEB1, hEB2x]
      exact perm_aux1 _ _ _ _ _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hB₁'c
      · exact hB₂'c
    · rw [edgesOf_pair, hEB1', hEB2']
      exact perm_aux2 _ _ _ _ _
  refine ⟨F', P', hP', hlen, Or.inr ⟨A₁', A₂, d :: c :: y :: x₁ :: r₁, c :: z :: r, hAd, hBd, hA₁'l,
    rfl, ?_, ?_, ?_, Equiv.swap c d, fun a => and_congr (hA₁'m a) (mem_swap_iff hcA₂ hdA₂ a)⟩⟩
  · rw [← hP1.length_eq]
    simp
  · rw [← hP2.length_eq]
    simp
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · have hm : s(d, c) ∈ (cycleEdges (d :: c :: y :: x₁ :: r₁)).toFinset :=
        List.mem_toFinset.2 (by rw [hEB1']; exact List.mem_cons_self)
      rw [← h1, List.mem_toFinset] at hm
      have h5 := (hA₁'m d).1 (mem_of_mem_cycleEdges hm (Sym2.mem_mk_left d c))
      rw [Equiv.swap_apply_right] at h5
      exact hcA₁ h5
    · have h3 := congrArg Finset.card h2
      rw [List.toFinset_card_of_nodup (nodup_cycleEdges hA₂c),
        List.toFinset_card_of_nodup (nodup_cycleEdges hB₁'c), length_cycleEdges,
        length_cycleEdges] at h3
      have h4 := hP1.length_eq
      simp only [List.length_cons] at h3 h4
      omega

/-- **Case 1** (Long, page 931): an edge `cd` of `A₂` with `c ∉ B₁` and `d ∈ S`. -/
theorem case1E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (evenLeave F P) [A₁, A₂])
    (hB : IsDecomp (evenLeave F P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d : V} (hcd : s(c, d) ∈ cycleEdges A₂) (hc : c ∉ B₁)
    (hd : InS A₂ B₁ d) :
    Out33E F P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  obtain ⟨e, hdeA, hdeB⟩ := hd
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hcA₂ : c ∈ A₂ := mem_of_mem_cycleEdges hcd (Sym2.mem_mk_left c d)
  have hdA₂ : d ∈ A₂ := mem_of_mem_cycleEdges hcd (Sym2.mem_mk_right c d)
  have hcA₁ : c ∉ A₁ := fun h => four_edges hA hB h hcA₂ hc
  have hdcA : s(d, c) ∈ cycleEdges A₂ := by
    rw [Sym2.eq_swap]
    exact hcd
  have hdcB : s(d, c) ∉ cycleEdges B₁ := fun h =>
    hc (mem_of_mem_cycleEdges h (Sym2.mem_mk_right d c))
  have hdcB₂ : s(d, c) ∈ cycleEdges B₂ :=
    ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr hdcA))).resolve_left hdcB
  have hdB₁ : d ∈ B₁ := mem_of_mem_cycleEdges hdeB (Sym2.mem_mk_left d e)
  have hdB₂ : d ∈ B₂ := mem_of_mem_cycleEdges hdcB₂ (Sym2.mem_mk_left d c)
  have hdA₁ : d ∈ A₁ := by
    by_contra h
    exact four_edges hB hA hdB₁ hdB₂ h
  have hec : e ≠ c := by
    rintro rfl
    exact hdcB hdeB
  have hnA₂ := nbrs_eq hA₂c hdcA hdeA (Ne.symm hec)
  obtain ⟨y, z, hyz, hy, hz, F', P', hP', hcard, hlen, hout⟩ := even_long_lemma_3_2_card hP hA hcd hcA₁ hdA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact ⟨F', P', hP', hlen, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hnA₁ := nbrs_eq hA₁c hy hz hyz
  have hcd' : c ≠ d := fun h => hcA₁ (h ▸ hdA₁)
  have hyd : y ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzd : z ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hcyL, hczL, hcyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hcd' hyd) (sym2_ne hcd' hyd) (sym2_ne hcd' hzd) (sym2_ne hcd' hzd)
    (by rw [← hL']; exact evenLeave_card_eq hP hP' hcard hlen)
  -- the other `B₁`-neighbour `g` of `d` is an `A₁`-neighbour
  obtain ⟨g, hge, hnB₁⟩ := other_nbr hB₁c hdeB
  have hgB : s(d, g) ∈ cycleEdges B₁ := (hnB₁ g).2 (Or.inr rfl)
  have hgA : s(d, g) ∈ cycleEdges A₁ := by
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inl hgB)) with h | h
    · exact h
    · exfalso
      rcases (hnA₂ g).1 h with h' | h'
      · rw [h'] at hgB
        exact hdcB hgB
      · exact hge h'
  rcases (hnA₁ g).1 hgA with h | h
  · rw [h] at hgB
    exact case1_iiE hP' hcard hlen hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂ hnA₁ hyz hgB
      hcyL hczL hcyz hL'
  · rw [h] at hgB
    refine case1_iiE hP' hcard hlen hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂
      (fun t => (hnA₁ t).trans or_comm) hyz.symm hgB hczL hcyL hcyz.symm ?_
    rw [hL', Finset.pair_comm (s(d, y)), Finset.pair_comm (s(c, y))]

/-! ## Case 2: one step of the walk -/

/-- **Case 2, one step** (Long, page 931): an edge `vw` of `A₂` with `v ∉ B₁`, `w ∈ B₁`, `w ∉ S`.
Lemma 3.2 at `(v, w)` either finishes (outcome (i)), or replaces `w` by `v` in `A₁` and in `B₁`
(`A₁†`, `B₁†`), keeping `A₂`, `B₂` and which `A₂`-edges lie in `B₁`. -/
theorem case2E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (evenLeave F P) [A₁, A₂])
    (hB : IsDecomp (evenLeave F P) [B₁, B₂]) {v w : V}
    (hvw : s(v, w) ∈ cycleEdges A₂) (hv : v ∉ B₁) (hw : w ∈ B₁) (hwS : ¬ InS A₂ B₁ w) :
    Out33E F P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) ∨
    ∃ (F₁ : Finset (Sym2 V)) (P₁ : List (List V)) (A₁' B₁' : List V), IsEvenPacking F₁ P₁ ∧
      P₁.map List.length = P.map List.length ∧
      IsDecomp (evenLeave F₁ P₁) [A₁', A₂] ∧
      IsDecomp (evenLeave F₁ P₁) [B₁', B₂] ∧
      A₁'.length = A₁.length ∧ B₁'.length = B₁.length ∧ w ∉ B₁' ∧
      (∀ e ∈ cycleEdges A₂, e ∈ cycleEdges B₁' ↔ e ∈ cycleEdges B₁) ∧
      ∀ a, (a ∈ A₁' ∧ a ∈ A₂ ↔ Equiv.swap v w a ∈ A₁ ∧ Equiv.swap v w a ∈ A₂) := by
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hvA₂ : v ∈ A₂ := mem_of_mem_cycleEdges hvw (Sym2.mem_mk_left v w)
  have hwA₂ : w ∈ A₂ := mem_of_mem_cycleEdges hvw (Sym2.mem_mk_right v w)
  have hvA₁ : v ∉ A₁ := fun h => four_edges hA hB h hvA₂ hv
  have hvwB : s(v, w) ∉ cycleEdges B₁ := fun h =>
    hv (mem_of_mem_cycleEdges h (Sym2.mem_mk_left v w))
  have hvwB₂ : s(v, w) ∈ cycleEdges B₂ :=
    ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr hvw))).resolve_left hvwB
  have hwB₂ : w ∈ B₂ := mem_of_mem_cycleEdges hvwB₂ (Sym2.mem_mk_right v w)
  have hwA₁ : w ∈ A₁ := by
    by_contra h
    exact four_edges hB hA hw hwB₂ h
  obtain ⟨y, z, hyz, hy, hz, F', P', hP', hcard, hlen, hout⟩ := even_long_lemma_3_2_card hP hA hvw hvA₁ hwA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact Or.inl ⟨F', P', hP', hlen, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hvw' : v ≠ w := fun h => hvA₁ (h ▸ hwA₁)
  have hyw : y ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzw : z ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hvyL, hvzL, hvyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hvw' hyw) (sym2_ne hvw' hyw) (sym2_ne hvw' hzw) (sym2_ne hvw' hzw)
    (by rw [← hL']; exact evenLeave_card_eq hP hP' hcard hlen)
  -- the `B₁`-edges at `w` are its `A₁`-edges
  have hsub : ∀ t, s(w, t) ∈ cycleEdges B₁ → s(w, t) ∈ cycleEdges A₁ := by
    intro t ht
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inl ht)) with h | h
    · exact h
    · exact absurd ⟨t, h, ht⟩ hwS
  have hyB := edge_in hB₁c hA₁c hw hsub hy
  have hzB := edge_in hB₁c hA₁c hw hsub hz
  obtain ⟨A₁', R₁, hA₁'c, hA₁'l, hA₁'m, hR₁, hR₁'⟩ := subst_cycle hA₁c hwA₁ hvA₁ hy hz hyz
  obtain ⟨B₁', R₂, hB₁'c, hB₁'l, hB₁'m, hR₂, hR₂'⟩ := subst_cycle hB₁c hw hv hyB hzB hyz
  have hLmem : ∀ e', e' ∈ evenLeave F' P' ↔
      (e' ∈ evenLeave F P ∧ e' ≠ s(w, y) ∧ e' ≠ s(w, z)) ∨
        e' = s(v, y) ∨ e' = s(v, z) := fun e' => by
    rw [hL']
    exact mem_formula
  refine Or.inr ⟨F', P', A₁', B₁', hP', hlen, ?_, ?_, hA₁'l, hB₁'l, ?_, ?_,
    fun a => and_congr (hA₁'m a) (mem_swap_iff hvA₂ hwA₂ a)⟩
  · refine isDecomp_swap (R := R₁ ++ cycleEdges A₂) hA ?_ ?_ ?_ hvyL hvzL hvyz hLmem
    · rw [edgesOf_pair]
      exact hR₁.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hA₁'c
      · exact hA₂c
    · rw [edgesOf_pair]
      exact hR₁'.append_right _
  · refine isDecomp_swap (R := R₂ ++ cycleEdges B₂) hB ?_ ?_ ?_ hvyL hvzL hvyz hLmem
    · rw [edgesOf_pair]
      exact hR₂.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hB₁'c
      · exact d2_cycY hB
    · rw [edgesOf_pair]
      exact hR₂'.append_right _
  · intro h
    have h5 := (hB₁'m w).1 h
    rw [Equiv.swap_apply_right] at h5
    exact hv h5
  · intro e he
    have heL : e ∈ evenLeave F P := (d2_iff hA _).2 (Or.inr he)
    have h1 : e ≠ s(w, y) := fun h => d2_disj hA (by rw [h]; exact hy) he
    have h2 : e ≠ s(w, z) := fun h => d2_disj hA (by rw [h]; exact hz) he
    have h3 : e ≠ s(v, y) := fun h => hvyL (h ▸ heL)
    have h4 : e ≠ s(v, z) := fun h => hvzL (h ▸ heL)
    rw [hR₂'.mem_iff, hR₂.mem_iff]
    simp only [List.mem_cons, h1, h2, h3, h4, false_or]

/-! ## The walk along `A₂` -/

/-- Walk along the path `v, M, d` of `A₂`, from `v ∉ B₁` to `d ∈ S`. -/
theorem walkE {A₂ : List V} {d : V} (M : List V) :
    ∀ (F : Finset (Sym2 V)) (P : List (List V)) (A₁ B₁ B₂ : List V) (v : V),
      IsEvenPacking F P → IsDecomp (evenLeave F P) [A₁, A₂] →
      IsDecomp (evenLeave F P) [B₁, B₂] → B₁.length + 1 < A₂.length → v ∉ B₁ →
      (∀ e ∈ pe (v :: (M ++ [d])), e ∈ cycleEdges A₂) → InS A₂ B₁ d →
      Out33E F P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  induction M with
  | nil =>
    intro F P A₁ B₁ B₂ v hP hA hB hlt hv hpath hd
    exact case1E hP hA hB hlt (hpath _ (by simp)) hv hd
  | cons w M ih =>
    intro F P A₁ B₁ B₂ v hP hA hB hlt hv hpath hd
    have hvw : s(v, w) ∈ cycleEdges A₂ := hpath _ (by simp)
    have hpath' : ∀ e ∈ pe (w :: (M ++ [d])), e ∈ cycleEdges A₂ := fun e he =>
      hpath e (by rw [List.cons_append, pe_cons_cons]; exact List.mem_cons_of_mem _ he)
    by_cases hS : InS A₂ B₁ w
    · exact case1E hP hA hB hlt hvw hv hS
    by_cases hw : w ∈ B₁
    · rcases case2E hP hA hB hvw hv hw hS with h |
          ⟨F₁, P₁, A₁', B₁', hP₁, hlen, hA', hB', hl1, hl2, hwB, hinv, hsh⟩
      · exact h
      · have hd' : InS A₂ B₁' d := by
          obtain ⟨f, hf1, hf2⟩ := hd
          exact ⟨f, hf1, (hinv _ hf1).2 hf2⟩
        have h := ih F₁ P₁ A₁' B₁' B₂ w hP₁ hA' hB' (by rw [hl2]; exact hlt) hwB hpath' hd'
        rw [hl1, hl2] at h
        exact h.lift (Equiv.swap v w) hlen hsh
    · exact ih F P A₁ B₁ B₂ w hP hA hB hlt hw hpath' hd

end E33

open L33 E33 in
/-- **Long Lemma 3.3** (Bryant–Horsley 2009, page 930), `n` even (packings `{F} ∪ P`, `F` a 1-factor).
`{F} ∪ P` is an `(M)*`-packing of `K_V` whose leave `L` has two distinct decompositions `{A₁, A₂}`
and `{B₁, B₂}` (as unordered pairs of edge sets) with `b₁ < a₂`. Then some even packing `{F'} ∪ P'`
(same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, an `(a₁+1)`-cycle and an `(a₂−1)`-cycle whose shared (degree-4) vertices are
the image of those of `A₁, A₂` under a permutation `σ` (same degree sequence); or
(ii) two distinct decompositions `{A₁', A₂'}` (lengths `a₁, a₂`, shared vertices the `σ`-image
of those of `A₁, A₂`: same degree sequence) and `{B₁', B₂'}` (lengths `b₁+1, b₂−1`). -/
theorem even_long_lemma_3_3_aux {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P)
    {A₁ A₂ B₁ B₂ : List V} (hA : IsDecomp (evenLeave F P) [A₁, A₂])
    (hB : IsDecomp (evenLeave F P) [B₁, B₂]) (hlt : B₁.length < A₂.length)
    (hne : ¬ (((cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset) ∨
            ((cycleEdges A₁).toFinset = (cycleEdges B₂).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₁).toFinset))) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧
      ((∃ D₁ D₂ : List V, IsDecomp (evenLeave F' P') [D₁, D₂] ∧
          D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ A₁ ∧ σ a ∈ A₂)) ∨
        (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (evenLeave F' P') [A₁', A₂'] ∧
          IsDecomp (evenLeave F' P') [B₁', B₂'] ∧
          A₁'.length = A₁.length ∧ A₂'.length = A₂.length ∧
          B₁'.length = B₁.length + 1 ∧ B₂'.length + 1 = B₂.length ∧
          ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
              ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ σ a ∈ A₁ ∧ σ a ∈ A₂))) := by
  show Out33E F P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂)
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hB₂c := d2_cycY hB
  have hsum : A₁.length + A₂.length = B₁.length + B₂.length := by
    have h1 := hA.sum_length
    have h2 := hB.sum_length
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
    omega
  -- Long's edge case `b₁ + 1 = a₂`: `{B₂, B₁}` is already outcome (i)
  by_cases heq : B₁.length + 1 = A₂.length
  · refine ⟨F, P, hP, rfl, Or.inl ⟨B₂, B₁, d2_comm hB, by omega, by omega, Equiv.refl V,
      fun a => ?_⟩⟩
    show a ∈ B₂ ∧ a ∈ B₁ ↔ a ∈ A₁ ∧ a ∈ A₂
    constructor
    · rintro ⟨h2, h1⟩
      exact ⟨Classical.byContradiction fun h => four_edges hB hA h1 h2 h,
        Classical.byContradiction fun h => four_edges hB (d2_comm hA) h1 h2 h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Classical.byContradiction fun h => four_edges hA (d2_comm hB) h1 h2 h,
        Classical.byContradiction fun h => four_edges hA hB h1 h2 h⟩
  have hlt' : B₁.length + 1 < A₂.length := by omega
  -- a vertex `v₀ ∈ A₂ \ B₁` (`b₁ < a₂`)
  obtain ⟨v₀, hv₀A, hv₀B⟩ : ∃ v₀ ∈ A₂, v₀ ∉ B₁ := by
    by_contra h
    push_neg at h
    have hs : A₂.toFinset ⊆ B₁.toFinset := fun x hx =>
      List.mem_toFinset.2 (h x (List.mem_toFinset.1 hx))
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hA₂c.1, List.toFinset_card_of_nodup hB₁c.1] at hc
    omega
  -- `S` is non-empty: otherwise `A₂ = B₂` and `A₁ = B₁`
  obtain ⟨d, f, hdfA, hdfB⟩ : ∃ d f, s(d, f) ∈ cycleEdges A₂ ∧ s(d, f) ∈ cycleEdges B₁ := by
    by_contra hno
    push_neg at hno
    have hAB : ∀ a b, s(a, b) ∈ cycleEdges A₂ → s(a, b) ∈ cycleEdges B₂ := fun a b h =>
      ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr h))).resolve_left (hno a b h)
    have hv₀B₂ : v₀ ∈ B₂ := by
      obtain ⟨y, z, -, hn⟩ := nbrs hA₂c hv₀A
      exact mem_of_mem_cycleEdges (hAB _ _ ((hn y).2 (Or.inl rfl))) (Sym2.mem_mk_left v₀ y)
    have hcl : ∀ x ∈ B₂, x ∈ A₂ := cycle_closed (fun x => x ∈ A₂) hv₀B₂ hv₀A
      (fun a b hab ha => mem_of_mem_cycleEdges
        (edge_in hA₂c hB₂c ha (fun t ht => hAB a t ht) hab) (Sym2.mem_mk_right a b))
    have hBA : ∀ a b, s(a, b) ∈ cycleEdges B₂ → s(a, b) ∈ cycleEdges A₂ := fun a b hab =>
      edge_in hA₂c hB₂c (hcl a (mem_of_mem_cycleEdges hab (Sym2.mem_mk_left a b)))
        (fun t ht => hAB a t ht) hab
    have h2 : (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact Sym2.ind (f := fun e => (e ∈ cycleEdges A₂ ↔ e ∈ cycleEdges B₂))
        (fun a b => ⟨hAB a b, hBA a b⟩) e
    have h1 : (cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset := by
      ext e
      simp only [List.mem_toFinset]
      have hA2B2 : e ∈ cycleEdges A₂ ↔ e ∈ cycleEdges B₂ := by
        rw [← List.mem_toFinset, h2, List.mem_toFinset]
      constructor
      · intro he
        rcases (d2_iff hB e).1 ((d2_iff hA e).2 (Or.inl he)) with h | h
        · exact h
        · exact absurd (hA2B2.2 h) (fun h' => d2_disj hA he h')
      · intro he
        rcases (d2_iff hA e).1 ((d2_iff hB e).2 (Or.inl he)) with h | h
        · exact h
        · exact absurd (hA2B2.1 h) (fun h' => d2_disj hB he h')
    exact hne (Or.inl ⟨h1, h2⟩)
  have hdA : d ∈ A₂ := mem_of_mem_cycleEdges hdfA (Sym2.mem_mk_left d f)
  have hdB : d ∈ B₁ := mem_of_mem_cycleEdges hdfB (Sym2.mem_mk_left d f)
  -- read `A₂` from `v₀`: `v₀, M, d, N`
  obtain ⟨k, T, hk⟩ := exists_rotate_cons hv₀A
  have hPA : (v₀ :: T).Perm A₂ := hk ▸ List.rotate_perm A₂ k
  have hEA : (cycleEdges (v₀ :: T)).Perm (cycleEdges A₂) := hk ▸ cycleEdges_rotate A₂ k
  have hdT : d ∈ T := by
    rcases List.mem_cons.1 (hPA.symm.subset hdA) with h | h
    · rw [h] at hdB
      exact absurd hdB hv₀B
    · exact h
  obtain ⟨M, N, rfl⟩ := List.append_of_mem hdT
  have hA' : IsDecomp (evenLeave F P) [A₁, v₀ :: (M ++ d :: N)] := by
    refine hA.of_perm ?_ ?_
    · rw [edgesOf_pair, edgesOf_pair]
      exact (List.Perm.refl _).append hEA
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hA₁c
      · exact ⟨hPA.nodup_iff.2 hA₂c.1, hPA.length_eq ▸ hA₂c.2⟩
  have hpath : ∀ e ∈ pe (v₀ :: (M ++ [d])), e ∈ cycleEdges (v₀ :: (M ++ d :: N)) := by
    intro e he
    rw [cycleEdges_cons, show v₀ :: (M ++ d :: N ++ [v₀]) = (v₀ :: M) ++ d :: (N ++ [v₀]) by simp,
      pe_append]
    exact List.mem_append_left _ he
  have hd : InS (v₀ :: (M ++ d :: N)) B₁ d := ⟨f, hEA.symm.subset hdfA, hdfB⟩
  have hlt'' : B₁.length + 1 < (v₀ :: (M ++ d :: N)).length := by
    rw [hPA.length_eq]
    exact hlt'
  have h := walkE M F P A₁ B₁ B₂ v₀ hP hA' hB hlt'' hv₀B hpath hd
  rw [hPA.length_eq] at h
  exact h.lift (Equiv.refl V) rfl (fun a => and_congr Iff.rfl hPA.mem_iff)

end EvenL33

end Alspach
