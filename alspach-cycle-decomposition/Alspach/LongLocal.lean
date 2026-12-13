module

public import Alspach.LongL34

@[expose] public section

/-!
# Long Lemmas 3.4 and 1.2, local versions (V's VMOD path), `n` odd

V (Bryant–Horsley–Pettersson 2014, §5.1) strengthens Lemmas 26 and 27: with the hypothesis `deg_L(x) = 0` for all `x ∈ V \ U`,
the final decomposition is *equivalent to the initial packing on `V \ U`*, "as the proofs ... require
switching only on vertices of positive degree in the leave". Asym 2.11 case 1b rebalances with
Long Lemma 1.2, so V needs Lemma 1.2 (and 3.4) with that equivalence; the plain statements
(`long_lemma_3_4`, `long_lemma_1_2`) only keep the cycle lengths (a `K₁₁` example shows the gap).

Here the proofs of Long 3.2, 3.3, 3.4 and 1.2 are repeated with two facts carried through:
* `LeaveIn U P`: every leave edge has both ends in `U` (`deg_L(x) = 0` off `U`);
* `EquivOff U P P'` (`EquivOn Uᶜ`, V §5.1, `Lists.lean`).
The only step that changes the packing is the `(v, w)`-switch inside Lemma 3.2 (`exists_switch`),
which is equivalent on `V \ {v, w}`; `v, w` are leave vertices, so in `U` (`equivOff_of_switch`).
The new leave is the old one `∆` four edges at `v, w, y, t` with `y, t` leave neighbours of `v` or
`w` (`InZ`), so it stays in `U` (`leaveIn_symmDiff`, `four_in`, `inZ_mem`). Lemma 3.3 composes
these (`EquivOn.trans`), Thomason's second decomposition does not touch the packing, and the
iterations of 3.4 and 1.2 compose again. The proof text is that of LongSwitch, LongL33 and LongL34 with these
two facts threaded through; the original modules are imported unchanged.
-/

namespace Alspach

section LongLocal

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every edge of the leave of `P` has both ends in `U`: V's `deg_L(x) = 0` for `x ∈ V \ U`. -/
def LeaveIn (U : Set V) (P : List (List V)) : Prop :=
  ∀ e ∈ leave (completeEdges V) P, ∀ x ∈ e, x ∈ U

namespace Loc

open L33 L34

variable {U : Set V}

/-! ## The switch step stays inside `U` -/

theorem equivOff_of_switch {α β : V} {P P' : List (List V)} (ha : α ∈ U) (hb : β ∈ U)
    (h : EquivOn {x | x ≠ α ∧ x ≠ β} P P') : EquivOff U P P' :=
  h.mono fun x hx => show x ≠ α ∧ x ≠ β from
    ⟨fun h' => (hx : x ∉ U) (h' ▸ ha), fun h' => (hx : x ∉ U) (h' ▸ hb)⟩

theorem inZ_mem {P : List (List V)} (hU : LeaveIn U P) {α β u : V}
    (h : InZ (leave (completeEdges V) P) α β u) : u ∈ U := by
  rcases h.2.2 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hU _ h1 u (Sym2.mem_mk_right _ _)
  · exact hU _ h1 u (Sym2.mem_mk_right _ _)

theorem four_in {α β u t : V} (ha : α ∈ U) (hb : β ∈ U) (hu : u ∈ U) (ht : t ∈ U) :
    ∀ e ∈ ({s(α, u), s(β, u), s(α, t), s(β, t)} : Finset (Sym2 V)), ∀ x ∈ e, x ∈ U := by
  intro e he x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption

theorem leaveIn_symmDiff {L S : Finset (Sym2 V)} (hL : ∀ e ∈ L, ∀ x ∈ e, x ∈ U)
    (hS : ∀ e ∈ S, ∀ x ∈ e, x ∈ U) : ∀ e ∈ symmDiff L S, ∀ x ∈ e, x ∈ U := by
  intro e he
  rcases Finset.mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
  · exact hL e h
  · exact hS e h

/-! ## `LeaveIn` and the vertices of a two-cycle leave -/

theorem leaveIn_of_decomp {P : List (List V)} {C₁ C₂ : List V}
    (hL : IsDecomp (leave (completeEdges V) P) [C₁, C₂]) (h1 : ∀ x ∈ C₁, x ∈ U)
    (h2 : ∀ x ∈ C₂, x ∈ U) : LeaveIn U P := by
  intro e he x hx
  have := hL.cover e he
  rw [edgesOf_pair, List.mem_append] at this
  rcases this with h | h
  · exact h1 x (mem_of_mem_cycleEdges h hx)
  · exact h2 x (mem_of_mem_cycleEdges h hx)

theorem mem_of_leaveIn {P : List (List V)} {D : List V} (hU : LeaveIn U P) (hD : IsCycleList D)
    (hDL : ∀ e ∈ cycleEdges D, e ∈ leave (completeEdges V) P) : ∀ x ∈ D, x ∈ U := by
  intro x hx
  obtain ⟨y, m, z, -, hE⟩ := exists_form1 hD hx
  exact hU _ (hDL _ (hE.subset (by rw [ce_cc]; exact List.mem_cons_self))) x
    (Sym2.mem_mk_left _ _)

theorem verts_of_leaveIn {P : List (List V)} {D₁ D₂ : List V} (hU : LeaveIn U P)
    (hL : IsDecomp (leave (completeEdges V) P) [D₁, D₂]) :
    (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) :=
  ⟨mem_of_leaveIn hU (hL.isCycle _ (by simp)) fun e he =>
      hL.subset e (by rw [edgesOf_pair]; exact List.mem_append_left _ he),
    mem_of_leaveIn hU (hL.isCycle _ (by simp)) fun e he =>
      hL.subset e (by rw [edgesOf_pair]; exact List.mem_append_right _ he)⟩

/-! ## Cycles inside `U` do not count for `EquivOff U` -/

theorem meeting_compl_eq_nil {R : List (List V)} (h : ∀ c ∈ R, ∀ x ∈ c, x ∈ U) :
    meeting Uᶜ R = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  obtain ⟨hcR, x, hx, hxU⟩ := mem_meeting.1 hc
  exact (hxU : x ∉ U) (h c hcR x hx)

theorem equivOff_append {Q Q' R R' : List (List V)} (h : EquivOff U Q Q')
    (hR : ∀ c ∈ R, ∀ x ∈ c, x ∈ U) (hR' : ∀ c ∈ R', ∀ x ∈ c, x ∈ U) :
    EquivOff U (Q ++ R) (Q' ++ R') := by
  obtain ⟨A, A', h1, h2, hF⟩ := h
  refine ⟨A, A', ?_, ?_, hF⟩
  · rw [meeting_append, meeting_compl_eq_nil hR, List.append_nil]; exact h1
  · rw [meeting_append, meeting_compl_eq_nil hR', List.append_nil]; exact h2

/-! ## Lemma 3.2, tracked (text of `long_lemma_3_2_core`, LongSwitch.lean) -/

set_option maxHeartbeats 1000000 in
/-- **Long Lemma 3.2** (page 930) with the cycles read from `w` and `v`:
`C₁ = w :: y :: p` (so `z = lastOr w (y :: p)`), `C₂ = v :: w :: x :: r`
(so `u = lastOr v (x :: r)`), and `y ≠ u` (Long: "we may assume `y ≠ u`"). -/
theorem long_lemma_3_2_core_loc {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {v w x y : V} {p r : List V}
    (hL : IsDecomp (leave (completeEdges V) P) [w :: y :: p, v :: w :: x :: r])
    (hp : p ≠ []) (hv0 : v ∉ w :: y :: p) (hyu : y ≠ lastOr v (x :: r)) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
          D₁.length = (w :: y :: p).length + 1 ∧ D₂.length + 1 = (v :: w :: x :: r).length ∧
          ∃ σ : Equiv.Perm V, ∀ a,
            (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ w :: y :: p ∧ σ a ∈ v :: w :: x :: r)) ∨
        leave (completeEdges V) P' =
          (leave (completeEdges V) P \ {s(w, y), s(w, lastOr w (y :: p))}) ∪
            {s(v, y), s(v, lastOr w (y :: p))}) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, lastOr w (y :: p) = z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, lastOr v (x :: r) = u := ⟨_, rfl⟩
  rw [hz]
  rw [hu] at hyu
  set L := leave (completeEdges V) P with hLdef
  have hC1 : IsCycleList (w :: y :: p) := hL.isCycle _ (by simp)
  have hC2 : IsCycleList (v :: w :: x :: r) := hL.isCycle _ (by simp)
  have hnd1 := hC1.1
  have hnd2 := hC2.1
  have hv := hv0
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd1 hnd2 hv
  obtain ⟨⟨hwy, hwp⟩, hyp, -⟩ := hnd1
  obtain ⟨⟨hvw, hvx, hvr⟩, ⟨hwx, hwr⟩, -, -⟩ := hnd2
  obtain ⟨-, hvy, hvp⟩ := hv
  have hvxr : v ∉ x :: r := by simp [hvx, hvr]
  have hwxr : w ∉ x :: r := by simp [hwx, hwr]
  have hwyp : w ∉ y :: p := by simp [hwy, hwp]
  have hzp : z ∈ p := by
    obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hp
    rw [← hz]; exact lastOr_mem_tail w y a p'
  have hux : u ∈ x :: r := by rw [← hu]; exact lastOr_mem v x r
  have hzw : z ≠ w := fun h => hwp (h ▸ hzp)
  have hzy : z ≠ y := fun h => hyp (h ▸ hzp)
  have huv : u ≠ v := fun h => hvxr (h ▸ hux)
  have huw : u ≠ w := fun h => hwxr (h ▸ hux)
  have hyv : y ≠ v := fun h => hvy h.symm
  have hyw : y ≠ w := fun h => hwy h.symm
  -- the edges of the two cycles
  have hE1 : cycleEdges (w :: y :: p) = s(w, y) :: (pe (y :: p) ++ [s(z, w)]) := by
    rw [ce_cc, hz]
  have hE2 : cycleEdges (v :: w :: x :: r) =
      s(v, w) :: s(w, x) :: (pe (x :: r) ++ [s(u, v)]) := by
    rw [ce_cc, pe_cons_cons, ← hu]
    all_goals rfl
  have hmem : ∀ e, e ∈ L ↔ e ∈ cycleEdges (w :: y :: p) ∨ e ∈ cycleEdges (v :: w :: x :: r) := by
    intro e
    constructor
    · intro he
      have := hL.cover e he
      rwa [edgesOf_pair, List.mem_append] at this
    · intro he
      apply hL.subset
      rwa [edgesOf_pair, List.mem_append]
  -- neighbours of `v` and `w` in the leave
  have hNv : ∀ t, s(v, t) ∈ L ↔ t = w ∨ t = u := by
    intro t
    rw [hmem, hE2]
    constructor
    · rintro (h | h)
      · exact absurd (mem_of_mem_cycleEdges h (Sym2.mem_mk_left v t)) hv0
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · exact Or.inl (Sym2.congr_right.1 h)
        · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hvw
          · exact absurd h1 hvx
        · exact absurd h (not_mem_pe hvxr)
        · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1.symm huv
          · exact Or.inr h2
    · rintro (h | h) <;> subst h <;> right
      · simp
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
  have hNw : ∀ t, s(w, t) ∈ L ↔ t = y ∨ t = z ∨ t = v ∨ t = x := by
    intro t
    rw [hmem, hE1, hE2]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h | h) | (h | h | h | h))
      · exact Or.inl (Sym2.congr_right.1 h)
      · exact absurd h (not_mem_pe hwyp)
      · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hzw
        · exact Or.inr (Or.inl h2)
      · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hvw
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Sym2.congr_right.1 h)))
      · exact absurd h (not_mem_pe hwxr)
      · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm huw
        · exact absurd h1.symm hvw
    · rintro (h | h | h | h) <;> subst h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hvyL : s(v, y) ∉ L := fun h => by
    rcases (hNv y).1 h with h | h
    · exact hyw h
    · exact hyu h
  have hwyL : s(w, y) ∈ L := (hNw y).2 (Or.inl rfl)
  -- the switch at `(v, w)` with origin `y`
  have hZy : InZ L v w y := ⟨hyv, hyw, Or.inr ⟨hwyL, hvyL⟩⟩
  obtain ⟨hpair, hsw⟩ := exists_switch hvw hP
  obtain ⟨⟨htv, htw, htx⟩, hty, -⟩ := hpair y hZy
  obtain ⟨P', hP', hF, hEq0, hL'⟩ := hsw y hZy
  -- the switch vertices `v`, `w` and the new leave edges lie in `U`
  have hvU : v ∈ U := hU _ ((hNv w).2 (Or.inl rfl)) v (Sym2.mem_mk_left _ _)
  have hwU : w ∈ U := hU _ ((hNv w).2 (Or.inl rfl)) w (Sym2.mem_mk_right _ _)
  have hEq : EquivOff U P P' := equivOff_of_switch hvU hwU hEq0
  have hLU : LeaveIn U P' := by
    intro e he
    rw [hL'] at he
    exact leaveIn_symmDiff hU (four_in hvU hwU (inZ_mem hU hZy) (inZ_mem hU (hpair y hZy).1)) e he
  have hlen := map_length_of_forall₂ hF
  set t := pairZ v w P y with ht
  -- shared facts for the two cases that decompose the new leave
  have hEd1 : cycleEdges (v :: y :: (p ++ [w])) =
      s(v, y) :: ((pe (y :: p) ++ [s(z, w)]) ++ [s(v, w)]) := by
    rw [ce_cc, lastOr_cons_append_single]
    have h1 := pe_snoc y p w
    rw [List.cons_append] at h1
    rw [h1, hz, Sym2.eq_swap (a := w)]
  have hD1c : IsCycleList (v :: y :: (p ++ [w])) := by
    refine ⟨?_, by simp⟩
    have hperm : (v :: ((y :: p) ++ [w])).Perm (v :: w :: y :: p) :=
      List.Perm.cons v (List.perm_append_singleton w (y :: p))
    exact hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hv0, hC1.1⟩)
  rcases htx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- terminus `u`: `L' = L - wy - vu + vy + wu`
    have htu : t = u := ((hNv t).1 h1).resolve_left htw
    rw [htu] at h1 h2 hL'
    have hux' : u ≠ x := fun h => h2 ((hNw u).2 (Or.inr (Or.inr (Or.inr h))))
    have hr : r ≠ [] := by
      rintro rfl
      exact hux' (hu.symm.trans rfl)
    have hD2 : cycleEdges (w :: x :: r) = s(w, x) :: (pe (x :: r) ++ [s(w, u)]) := by
      rw [ce_cc, lastOr_cons_irrel w v, hu, Sym2.eq_swap (a := u)]
    refine ⟨P', hP', hlen, hEq, hLU, Or.inl ⟨v :: y :: (p ++ [w]), w :: x :: r, ?_, by simp, by simp, ?_⟩⟩
    · refine isDecomp_swap (a := s(w, y)) (b := s(v, u)) (c := s(v, y)) (d := s(w, u))
        (R := (pe (y :: p) ++ [s(z, w)]) ++ s(v, w) :: s(w, x) :: pe (x :: r)) hL ?_ ?_ ?_
        hvyL h2 ?_ ?_
      · rw [edgesOf_pair, hE1, hE2, Sym2.eq_swap (a := u), List.cons_append]
        refine List.Perm.cons _ ?_
        rw [show (pe (y :: p) ++ [s(z, w)]) ++ s(v, w) :: s(w, x) :: (pe (x :: r) ++ [s(v, u)]) =
          ((pe (y :: p) ++ [s(z, w)]) ++ s(v, w) :: s(w, x) :: pe (x :: r)) ++ [s(v, u)] by simp]
        exact List.perm_append_singleton _ _
      · intro X hX
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl
        · exact hD1c
        · refine ⟨(List.nodup_cons.1 hC2.1).2, ?_⟩
          obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr
          simp
      · rw [edgesOf_pair, hEd1, hD2, List.cons_append]
        refine List.Perm.cons _ ?_
        rw [show ((pe (y :: p) ++ [s(z, w)]) ++ [s(v, w)]) ++
            s(w, x) :: (pe (x :: r) ++ [s(w, u)]) =
          ((pe (y :: p) ++ [s(z, w)]) ++ s(v, w) :: s(w, x) :: pe (x :: r)) ++ [s(w, u)] by simp]
        exact List.perm_append_singleton _ _
      · intro h
        rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact hvw h3
        · exact huv h3.symm
      · intro e
        rw [hL']
        exact mem_symmDiff_swap (by intro e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hwyL h1 hvyL h2 e
    · refine ⟨Equiv.refl V, fun a => ?_⟩
      simp only [Equiv.refl_apply]
      have hvD2 : v ∉ w :: x :: r := by simp [hvw, hvx, hvr]
      constructor
      · rintro ⟨ha1, ha2⟩
        have hav : a ≠ v := fun h => hvD2 (h ▸ ha2)
        exact ⟨(mem_d1_iff hav).1 ha1, List.mem_cons_of_mem _ ha2⟩
      · rintro ⟨ha1, ha2⟩
        have hav : a ≠ v := fun h => hv0 (h ▸ ha1)
        exact ⟨(mem_d1_iff hav).2 ha1, (List.mem_cons.1 ha2).resolve_left hav⟩
  · -- terminus in `{y, z, v, x} \ {y, v, u}`
    have htu : t ≠ u := fun h => h2 ((hNv t).2 (Or.inr h))
    rcases (hNw t).1 h1 with h | h | h | h
    · exact absurd h hty
    · -- terminus `z`: outcome (ii)
      rw [h] at h1 h2 hL' htu
      refine ⟨P', hP', hlen, hEq, hLU, Or.inr ?_⟩
      rw [hL']
      ext e
      rw [mem_symmDiff_swap (a := s(w, y)) (b := s(w, z)) (c := s(v, y)) (d := s(v, z))
        (by intro e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hwyL h1 hvyL h2 e]
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or, ne_eq]
    · exact absurd h htv
    · -- terminus `x`: `L' = L - wy - wx + vy + vx`
      rw [h] at h1 h2 hL' htu hty
      have hr : r ≠ [] := by
        rintro rfl
        exact htu (hu.symm.trans rfl).symm
      have hD2 : cycleEdges (v :: x :: r) = s(v, x) :: (pe (x :: r) ++ [s(u, v)]) := by
        rw [ce_cc, hu]
      refine ⟨P', hP', hlen, hEq, hLU, Or.inl ⟨v :: y :: (p ++ [w]), v :: x :: r, ?_, by simp, by simp, ?_⟩⟩
      · refine isDecomp_swap (a := s(w, y)) (b := s(w, x)) (c := s(v, y)) (d := s(v, x))
          (R := ((pe (y :: p) ++ [s(z, w)]) ++ [s(v, w)]) ++ (pe (x :: r) ++ [s(u, v)])) hL ?_ ?_ ?_
          hvyL h2 ?_ ?_
        · rw [edgesOf_pair, hE1, hE2, List.cons_append]
          refine List.Perm.cons _ ?_
          rw [show (pe (y :: p) ++ [s(z, w)]) ++ s(v, w) :: s(w, x) :: (pe (x :: r) ++ [s(u, v)]) =
            ((pe (y :: p) ++ [s(z, w)]) ++ [s(v, w)]) ++ s(w, x) :: (pe (x :: r) ++ [s(u, v)])
            by simp]
          exact List.perm_middle
        · intro X hX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl
          · exact hD1c
          · refine ⟨List.nodup_cons.2 ⟨hvxr, (List.nodup_cons.1 (List.nodup_cons.1 hC2.1).2).2⟩, ?_⟩
            obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr
            simp
        · rw [edgesOf_pair, hEd1, hD2, List.cons_append]
          refine List.Perm.cons _ ?_
          exact List.perm_middle
        · intro h3
          exact hty (Sym2.congr_right.1 h3).symm
        · intro e
          rw [hL']
          exact mem_symmDiff_swap
            (by intro e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            hwyL h1 hvyL h2 e
      · refine ⟨Equiv.swap v w, fun a => ?_⟩
        have hwD2 : w ∉ v :: x :: r := by simp [Ne.symm hvw, hwx, hwr]
        by_cases hav : a = v
        · rw [hav, Equiv.swap_apply_left]
          simp
        · by_cases haw : a = w
          · rw [haw, Equiv.swap_apply_right]
            constructor
            · rintro ⟨_, h3⟩; exact absurd h3 hwD2
            · rintro ⟨h3, _⟩; exact absurd h3 hv0
          · rw [Equiv.swap_apply_of_ne_of_ne hav haw, mem_d1_iff hav]
            simp only [List.mem_cons, hav, haw, false_or]


/-- **Long Lemma 3.2** (Bryant–Horsley 2009, page 930), odd-order specialization of Long Lemma 3.2.
`P` is an `(M)*`-packing of `K_V` (cycles only) whose leave `L` decomposes into the cycles `C₁`,
`C₂`; `vw ∈ E(C₂)`, `v ∉ V(C₁)`, `w ∈ V(C₁)`; `y ≠ z` are the two neighbours of `w` in `C₁`.
Then some `(M)*`-packing `P'` (same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, a `(c₁+1)`-cycle and a `(c₂−1)`-cycle whose shared vertices are the image of
those of `C₁`, `C₂` under a permutation `σ` (so the degree sequence is kept), or
(ii) `E(L') = (E(L) \ {wy, wz}) ∪ {vy, vz}`. -/
theorem long_lemma_3_2_loc {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {C₁ C₂ : List V} (hL : IsDecomp (leave (completeEdges V) P) [C₁, C₂])
    {v w : V} (hvw : s(v, w) ∈ cycleEdges C₂) (hv : v ∉ C₁) (hw : w ∈ C₁) :
    ∃ y z : V, y ≠ z ∧ s(w, y) ∈ cycleEdges C₁ ∧ s(w, z) ∈ cycleEdges C₁ ∧
      ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
        P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
        ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
            D₁.length = C₁.length + 1 ∧ D₂.length + 1 = C₂.length ∧
            ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ C₁ ∧ σ a ∈ C₂)) ∨
          leave (completeEdges V) P' =
            (leave (completeEdges V) P \ {s(w, y), s(w, z)}) ∪ {s(v, y), s(v, z)}) := by
  have hC1 : IsCycleList C₁ := hL.isCycle _ (by simp)
  have hC2 : IsCycleList C₂ := hL.isCycle _ (by simp)
  obtain ⟨y, m, z, hP1, hE1⟩ := exists_form1 hC1 hw
  obtain ⟨x, r, hP2, hE2⟩ := exists_form2 hC2 hvw
  have key : ∀ (y' : V) (p' : List V), (w :: y' :: p').Perm C₁ →
      (cycleEdges (w :: y' :: p')).Perm (cycleEdges C₁) → p' ≠ [] →
      y' ≠ lastOr v (x :: r) →
      ∃ y z : V, y ≠ z ∧ s(w, y) ∈ cycleEdges C₁ ∧ s(w, z) ∈ cycleEdges C₁ ∧
        ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
          P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
          ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
              D₁.length = C₁.length + 1 ∧ D₂.length + 1 = C₂.length ∧
              ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ C₁ ∧ σ a ∈ C₂)) ∨
            leave (completeEdges V) P' =
              (leave (completeEdges V) P \ {s(w, y), s(w, z)}) ∪ {s(v, y), s(v, z)}) := by
    intro y' p' hP1' hE1' hp' hyu
    have hL2 : IsDecomp (leave (completeEdges V) P) [w :: y' :: p', v :: w :: x :: r] := by
      refine hL.of_perm ?_ ?_
      · rw [edgesOf_pair, edgesOf_pair]; exact hE1'.append hE2
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨hP1'.nodup_iff.2 hC1.1, hP1'.length_eq ▸ hC1.2⟩
        · exact ⟨hP2.nodup_iff.2 hC2.1, hP2.length_eq ▸ hC2.2⟩
    have hv' : v ∉ w :: y' :: p' := fun h => hv (hP1'.subset h)
    obtain ⟨P', hP', hlen, hEq, hLU, hout⟩ := long_lemma_3_2_core_loc hU hP hL2 hp' hv' hyu
    have hz1 : lastOr w (y' :: p') ∈ p' := by
      obtain ⟨a, p'', rfl⟩ := List.exists_cons_of_ne_nil hp'
      exact lastOr_mem_tail w y' a p''
    have hnd := hP1'.nodup_iff.2 hC1.1
    refine ⟨y', lastOr w (y' :: p'), ?_, ?_, ?_, P', hP', hlen, hEq, hLU, ?_⟩
    · intro h
      rw [← h] at hz1
      exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 hz1
    · exact hE1'.subset (by rw [ce_cc]; exact List.mem_cons_self)
    · exact hE1'.subset (by
        rw [ce_cc]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 Sym2.eq_swap)))
    · rcases hout with ⟨D₁, D₂, hD, hl1, hl2, σ, hσ⟩ | h
      · refine Or.inl ⟨D₁, D₂, hD, by rw [hl1, hP1'.length_eq], by rw [hl2, hP2.length_eq], σ,
          fun a => ?_⟩
        rw [hσ a, hP1'.mem_iff, hP2.mem_iff]
      · exact Or.inr h
  by_cases hyu : y = lastOr v (x :: r)
  · have hzy : z ≠ y := by
      intro h
      have hnd := hP1.nodup_iff.2 hC1.1
      rw [h] at hnd
      exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by simp)
    have hrev : (y :: (m ++ [z])).reverse = z :: (m.reverse ++ [y]) := by simp
    have hP1r : (w :: z :: (m.reverse ++ [y])).Perm C₁ := by
      rw [← hrev]; exact (List.Perm.cons w (List.reverse_perm _)).trans hP1
    have hE1r : (cycleEdges (w :: z :: (m.reverse ++ [y]))).Perm (cycleEdges C₁) := by
      rw [← hrev]; exact (cycleEdges_cons_reverse w _).trans hE1
    exact key z (m.reverse ++ [y]) hP1r hE1r (by simp) (by rw [← hyu]; exact hzy)
  · exact key y (m ++ [z]) hP1 hE1 (by simp) hyu

/-! ## Lemma 3.3, tracked (text of LongL33.lean) -/

/-- Long Lemma 3.3's conclusion for a packing `P` with leave lengths `a₁ a₂ b₁ b₂`; `Sh` is the
set of shared (degree-4) vertices of `A₁, A₂`. -/
def Out33L (U : Set V) (P : List (List V)) (a₁ a₂ b₁ b₂ : ℕ) (Sh : V → Prop) : Prop :=
  ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧ P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
    ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
        D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a))) ∨
      (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (leave (completeEdges V) P') [A₁', A₂'] ∧
        IsDecomp (leave (completeEdges V) P') [B₁', B₂'] ∧
        A₁'.length = a₁ ∧ A₂'.length = a₂ ∧ B₁'.length = b₁ + 1 ∧ B₂'.length + 1 = b₂ ∧
        ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
            ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ Sh (σ a))))

theorem Out33L.lift {P P' : List (List V)} {a₁ a₂ b₁ b₂ : ℕ} {Sh Sh' : V → Prop}
    (τ : Equiv.Perm V) (h : Out33L U P' a₁ a₂ b₁ b₂ Sh')
    (hlen : P'.map List.length = P.map List.length) (hEq : EquivOff U P P') (hSh : ∀ a, Sh' a ↔ Sh (τ a)) :
    Out33L U P a₁ a₂ b₁ b₂ Sh := by
  obtain ⟨Q, hQ, hQl, hQe, hQU, h⟩ := h
  refine ⟨Q, hQ, hQl.trans hlen, hEq.trans hQe, hQU, ?_⟩
  rcases h with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ |
      ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ, hσ⟩
  · exact Or.inl ⟨D₁, D₂, hD, h1, h2, σ.trans τ, fun a => (hσ a).trans (hSh _)⟩
  · exact Or.inr ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ.trans τ,
      fun a => (hσ a).trans (hSh _)⟩


/-! ## Case 1 -/

/-- Case 1, outcome (ii) of Lemma 3.2, with `y` the neighbour of `d` on both `A₁` and `B₁`. -/
theorem case1_ii_loc {P P' : List (List V)} (hP' : IsPacking (completeEdges V) P')
    (hlen : P'.map List.length = P.map List.length) (hEq : EquivOff U P P') (hLU : LeaveIn U P') {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d e y z : V}
    (hc : c ∉ B₁) (hcA₁ : c ∉ A₁) (hcA₂ : c ∈ A₂) (hdA₁ : d ∈ A₁) (hdA₂ : d ∈ A₂)
    (hdcB₂ : s(d, c) ∈ cycleEdges B₂) (hdeB : s(d, e) ∈ cycleEdges B₁)
    (hnA₂ : ∀ t, s(d, t) ∈ cycleEdges A₂ ↔ t = c ∨ t = e)
    (hnA₁ : ∀ t, s(d, t) ∈ cycleEdges A₁ ↔ t = y ∨ t = z) (hyz : y ≠ z)
    (hdyB : s(d, y) ∈ cycleEdges B₁)
    (hcyL : s(c, y) ∉ leave (completeEdges V) P) (hczL : s(c, z) ∉ leave (completeEdges V) P)
    (hcyz : s(c, y) ≠ s(c, z))
    (hL' : leave (completeEdges V) P' =
      (leave (completeEdges V) P \ {s(d, y), s(d, z)}) ∪ {s(c, y), s(c, z)}) :
    Out33L U P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hB₂c := d2_cycY hB
  have hy : s(d, y) ∈ cycleEdges A₁ := (hnA₁ y).2 (Or.inl rfl)
  have hz : s(d, z) ∈ cycleEdges A₁ := (hnA₁ z).2 (Or.inr rfl)
  have hLmem : ∀ e', e' ∈ leave (completeEdges V) P' ↔
      (e' ∈ leave (completeEdges V) P ∧ e' ≠ s(d, y) ∧ e' ≠ s(d, z)) ∨
        e' = s(c, y) ∨ e' = s(c, z) := fun e' => by
    rw [hL']
    exact mem_formula
  -- `A₁' = A₁` with `d` replaced by `c`
  obtain ⟨A₁', R₁, hA₁'c, hA₁'l, hA₁'m, hR₁, hR₁'⟩ := subst_cycle hA₁c hdA₁ hcA₁ hy hz hyz
  have hAd : IsDecomp (leave (completeEdges V) P') [A₁', A₂] := by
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
  have hBd : IsDecomp (leave (completeEdges V) P') [d :: c :: y :: x₁ :: r₁, c :: z :: r] := by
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
  refine ⟨P', hP', hlen, hEq, hLU, Or.inr ⟨A₁', A₂, d :: c :: y :: x₁ :: r₁, c :: z :: r, hAd, hBd, hA₁'l,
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
theorem case1_loc {P : List (List V)} (hU : LeaveIn U P) (hP : IsPacking (completeEdges V) P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d : V} (hcd : s(c, d) ∈ cycleEdges A₂) (hc : c ∉ B₁)
    (hd : InS A₂ B₁ d) :
    Out33L U P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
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
  obtain ⟨y, z, hyz, hy, hz, P', hP', hlen, hEq, hLU, hout⟩ := long_lemma_3_2_loc hU hP hA hcd hcA₁ hdA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact ⟨P', hP', hlen, hEq, hLU, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hnA₁ := nbrs_eq hA₁c hy hz hyz
  have hcd' : c ≠ d := fun h => hcA₁ (h ▸ hdA₁)
  have hyd : y ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzd : z ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hcyL, hczL, hcyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hcd' hyd) (sym2_ne hcd' hyd) (sym2_ne hcd' hzd) (sym2_ne hcd' hzd)
    (by rw [← hL']; exact leave_card_eq hP hP' hlen)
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
    exact case1_ii_loc hP' hlen hEq hLU hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂ hnA₁ hyz hgB
      hcyL hczL hcyz hL'
  · rw [h] at hgB
    refine case1_ii_loc hP' hlen hEq hLU hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂
      (fun t => (hnA₁ t).trans or_comm) hyz.symm hgB hczL hcyL hcyz.symm ?_
    rw [hL', Finset.pair_comm (s(d, y)), Finset.pair_comm (s(c, y))]

/-! ## Case 2: one step of the walk -/

/-- **Case 2, one step** (Long, page 931): an edge `vw` of `A₂` with `v ∉ B₁`, `w ∈ B₁`, `w ∉ S`.
Lemma 3.2 at `(v, w)` either finishes (outcome (i)), or replaces `w` by `v` in `A₁` and in `B₁`
(`A₁†`, `B₁†`), keeping `A₂`, `B₂` and which `A₂`-edges lie in `B₁`. -/
theorem case2_loc {P : List (List V)} (hU : LeaveIn U P) (hP : IsPacking (completeEdges V) P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂]) {v w : V}
    (hvw : s(v, w) ∈ cycleEdges A₂) (hv : v ∉ B₁) (hw : w ∈ B₁) (hwS : ¬ InS A₂ B₁ w) :
    Out33L U P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) ∨
    ∃ (P₁ : List (List V)) (A₁' B₁' : List V), IsPacking (completeEdges V) P₁ ∧
      P₁.map List.length = P.map List.length ∧ EquivOff U P P₁ ∧ LeaveIn U P₁ ∧
      IsDecomp (leave (completeEdges V) P₁) [A₁', A₂] ∧
      IsDecomp (leave (completeEdges V) P₁) [B₁', B₂] ∧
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
  obtain ⟨y, z, hyz, hy, hz, P', hP', hlen, hEq, hLU, hout⟩ := long_lemma_3_2_loc hU hP hA hvw hvA₁ hwA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact Or.inl ⟨P', hP', hlen, hEq, hLU, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hvw' : v ≠ w := fun h => hvA₁ (h ▸ hwA₁)
  have hyw : y ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzw : z ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hvyL, hvzL, hvyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hvw' hyw) (sym2_ne hvw' hyw) (sym2_ne hvw' hzw) (sym2_ne hvw' hzw)
    (by rw [← hL']; exact leave_card_eq hP hP' hlen)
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
  have hLmem : ∀ e', e' ∈ leave (completeEdges V) P' ↔
      (e' ∈ leave (completeEdges V) P ∧ e' ≠ s(w, y) ∧ e' ≠ s(w, z)) ∨
        e' = s(v, y) ∨ e' = s(v, z) := fun e' => by
    rw [hL']
    exact mem_formula
  refine Or.inr ⟨P', A₁', B₁', hP', hlen, hEq, hLU, ?_, ?_, hA₁'l, hB₁'l, ?_, ?_,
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
    have heL : e ∈ leave (completeEdges V) P := (d2_iff hA _).2 (Or.inr he)
    have h1 : e ≠ s(w, y) := fun h => d2_disj hA (by rw [h]; exact hy) he
    have h2 : e ≠ s(w, z) := fun h => d2_disj hA (by rw [h]; exact hz) he
    have h3 : e ≠ s(v, y) := fun h => hvyL (h ▸ heL)
    have h4 : e ≠ s(v, z) := fun h => hvzL (h ▸ heL)
    rw [hR₂'.mem_iff, hR₂.mem_iff]
    simp only [List.mem_cons, h1, h2, h3, h4, false_or]

/-! ## The walk along `A₂` -/

/-- Walk along the path `v, M, d` of `A₂`, from `v ∉ B₁` to `d ∈ S`. -/
theorem walk_loc {A₂ : List V} {d : V} (M : List V) :
    ∀ (P : List (List V)) (A₁ B₁ B₂ : List V) (v : V),
      IsPacking (completeEdges V) P → LeaveIn U P → IsDecomp (leave (completeEdges V) P) [A₁, A₂] →
      IsDecomp (leave (completeEdges V) P) [B₁, B₂] → B₁.length + 1 < A₂.length → v ∉ B₁ →
      (∀ e ∈ pe (v :: (M ++ [d])), e ∈ cycleEdges A₂) → InS A₂ B₁ d →
      Out33L U P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  induction M with
  | nil =>
    intro P A₁ B₁ B₂ v hP hU hA hB hlt hv hpath hd
    exact case1_loc hU hP hA hB hlt (hpath _ (by simp)) hv hd
  | cons w M ih =>
    intro P A₁ B₁ B₂ v hP hU hA hB hlt hv hpath hd
    have hvw : s(v, w) ∈ cycleEdges A₂ := hpath _ (by simp)
    have hpath' : ∀ e ∈ pe (w :: (M ++ [d])), e ∈ cycleEdges A₂ := fun e he =>
      hpath e (by rw [List.cons_append, pe_cons_cons]; exact List.mem_cons_of_mem _ he)
    by_cases hS : InS A₂ B₁ w
    · exact case1_loc hU hP hA hB hlt hvw hv hS
    by_cases hw : w ∈ B₁
    · rcases case2_loc hU hP hA hB hvw hv hw hS with h |
          ⟨P₁, A₁', B₁', hP₁, hlen, hEq, hU₁, hA', hB', hl1, hl2, hwB, hinv, hsh⟩
      · exact h
      · have hd' : InS A₂ B₁' d := by
          obtain ⟨f, hf1, hf2⟩ := hd
          exact ⟨f, hf1, (hinv _ hf1).2 hf2⟩
        have h := ih P₁ A₁' B₁' B₂ w hP₁ hU₁ hA' hB' (by rw [hl2]; exact hlt) hwB hpath' hd'
        rw [hl1, hl2] at h
        exact h.lift (Equiv.swap v w) hlen hEq hsh
    · exact ih P A₁ B₁ B₂ w hP hU hA hB hlt hw hpath' hd


/-- **Long Lemma 3.3** (Bryant–Horsley 2009, page 930), `n` odd (cycle packings, no 1-factor).
`P` is an `(M)*`-packing of `K_V` whose leave `L` has two distinct decompositions `{A₁, A₂}`
and `{B₁, B₂}` (as unordered pairs of edge sets) with `b₁ < a₂`. Then some `(M)*`-packing `P'`
(same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, an `(a₁+1)`-cycle and an `(a₂−1)`-cycle whose shared (degree-4) vertices are
the image of those of `A₁, A₂` under a permutation `σ` (same degree sequence); or
(ii) two distinct decompositions `{A₁', A₂'}` (lengths `a₁, a₂`, shared vertices the `σ`-image
of those of `A₁, A₂`: same degree sequence) and `{B₁', B₂'}` (lengths `b₁+1, b₂−1`). -/
theorem long_lemma_3_3_loc {P : List (List V)} (hU : LeaveIn U P) (hP : IsPacking (completeEdges V) P)
    {A₁ A₂ B₁ B₂ : List V} (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂]) (hlt : B₁.length < A₂.length)
    (hne : ¬ (((cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset) ∨
            ((cycleEdges A₁).toFinset = (cycleEdges B₂).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₁).toFinset))) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
          D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ A₁ ∧ σ a ∈ A₂)) ∨
        (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (leave (completeEdges V) P') [A₁', A₂'] ∧
          IsDecomp (leave (completeEdges V) P') [B₁', B₂'] ∧
          A₁'.length = A₁.length ∧ A₂'.length = A₂.length ∧
          B₁'.length = B₁.length + 1 ∧ B₂'.length + 1 = B₂.length ∧
          ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
              ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ σ a ∈ A₁ ∧ σ a ∈ A₂))) := by
  show Out33L U P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂)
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
  · refine ⟨P, hP, rfl, EquivOn.refl, hU, Or.inl ⟨B₂, B₁, d2_comm hB, by omega, by omega, Equiv.refl V,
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
  have hA' : IsDecomp (leave (completeEdges V) P) [A₁, v₀ :: (M ++ d :: N)] := by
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
  have h := walk_loc M P A₁ B₁ B₂ v₀ hP hU hA' hB hlt'' hv₀B hpath hd
  rw [hPA.length_eq] at h
  exact h.lift (Equiv.refl V) rfl EquivOn.refl (fun a => and_congr Iff.rfl hPA.mem_iff)


/-! ## Lemma 3.4, tracked iteration (text of `L34.iter`) -/

/-- Apply Lemma 3.3 `k + 1` times, where `b₁ + 1 + k = a₂`. -/
theorem iter_loc {a₁ a₂ : ℕ} {Sh : V → Prop} : ∀ (k : ℕ) (P : List (List V)) (A₁ A₂ B₁ B₂ : List V),
    IsPacking (completeEdges V) P → LeaveIn U P →
    IsDecomp (leave (completeEdges V) P) [A₁, A₂] →
    IsDecomp (leave (completeEdges V) P) [B₁, B₂] →
    A₁.length = a₁ → A₂.length = a₂ → B₁.length + 1 + k = a₂ →
    B₁.length + B₂.length = a₁ + a₂ → Dist A₁ A₂ B₁ B₂ →
    (∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁ ∧ a ∈ A₂ ↔ Sh (σ a))) →
    ∃ (P' : List (List V)) (D₁ D₂ : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧ IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
      D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
      ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a)) := by
  intro k
  induction k with
  | zero =>
    intro P A₁ A₂ B₁ B₂ hP hU hA hB _ _ hb hs _ hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    refine ⟨P, B₂, B₁, hP, rfl, EquivOn.refl, hU, L33.d2_comm hB, by omega, by omega, σ, fun a => ?_⟩
    rw [← hσ a, shared_iff hA hB a]
    exact and_comm
  | succ k ih =>
    intro P A₁ A₂ B₁ B₂ hP hU hA hB h1 h2 hb hs hne hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    obtain ⟨P', hP', hlen, hEq, hLU, hout⟩ := long_lemma_3_3_loc hU hP hA hB (by omega) hne
    rcases hout with ⟨D₁, D₂, hD, hd1, hd2, τ, hτ⟩ |
        ⟨A₁', A₂', B₁', B₂', hA', hB', ha1, ha2, hb1, hb2, hne', τ, hτ⟩
    · refine ⟨P', D₁, D₂, hP', hlen, hEq, hLU, hD, by omega, by omega, τ.trans σ, fun a => ?_⟩
      rw [Equiv.trans_apply, hτ a, hσ (τ a)]
    · obtain ⟨P'', D₁, D₂, hP'', hlen', hEq', hLU', rest⟩ :=
        ih P' A₁' A₂' B₁' B₂' hP' hLU hA' hB' (by omega) (by omega) (by omega) (by omega) hne'
          ⟨τ.trans σ, fun a => by rw [Equiv.trans_apply, hτ a, hσ (τ a)]⟩
      exact ⟨P'', D₁, D₂, hP'', hlen'.trans hlen, hEq.trans hEq', hLU', rest⟩

end Loc

open Loc L34 in
/-- **Long Lemma 3.4, local** (page 932, with V's strengthening, V lines ~556–581), `n` odd.
As `long_lemma_3_4`, and moreover: if every leave edge of `P` has both ends in `U`
(`deg_L(x) = 0` off `U`), then the new packing `P'` is equivalent to `P` on `V \ U` (V §5.1) and
its leave again lies in `U`. -/
theorem long_lemma_3_4_local (U : Set V) (P : List (List V)) (A₁ A₂ : List V)
    (hP : IsPacking (completeEdges V) P) (hU : LeaveIn U P)
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂]) (hlt : A₁.length < A₂.length)
    (hk : 2 ≤ (A₁.toFinset ∩ A₂.toFinset).card) :
    ∃ (P' : List (List V)) (D₁ D₂ : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
      D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
      (D₁.toFinset ∩ D₂.toFinset).card = (A₁.toFinset ∩ A₂.toFinset).card := by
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
  obtain ⟨P', D₁, D₂, hP', hlen, hEq, hLU, hD, h1, h2, σ, hσ⟩ :=
    iter_loc (a₁ := A₁.length) (a₂ := A₂.length) (Sh := fun x => x ∈ A₁ ∧ x ∈ A₂)
      (A₂.length - C₁.length - 1) P A₁ A₂ C₁ C₂ hP hU hA hC rfl rfl (by omega) (by omega) hneC
      ⟨Equiv.refl V, fun _ => Iff.rfl⟩
  refine ⟨P', D₁, D₂, hP', hlen, hEq, hLU, hD, h1, h2, ?_⟩
  have hmap : A₁.toFinset ∩ A₂.toFinset = (D₁.toFinset ∩ D₂.toFinset).map σ.toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, Finset.mem_inter, Finset.mem_inter, List.mem_toFinset,
      List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, hσ]
    simp
  rw [hmap, Finset.card_map]

/-- **Long Lemma 1.2, local** (page 928, as V's Lemma 27 / Asym 2.11 case 1b use it), `n` odd.
If `K_V` has a decomposition `Q ++ [C₁, C₂]` whose cycles `C₁`, `C₂` lie in `U` and share at
least two vertices, then for all `m₁ ≤ m₁' ≤ m₂' ≤ m₂` with `m₁' + m₂' = m₁ + m₂` it has a
decomposition `Q' ++ [D₁, D₂]` with `Q'` of the same lengths as `Q`, `D₁`, `D₂` of lengths
`m₁'`, `m₂'` inside `U`, which is equivalent to the original on `V \ U` (V §5.1). -/
theorem long_lemma_1_2_local (U : Set V) (Q : List (List V)) (C₁ C₂ : List V) (m₁' m₂' : ℕ)
    (h : IsDecomp (completeEdges V) (Q ++ [C₁, C₂])) (hC₁ : ∀ x ∈ C₁, x ∈ U)
    (hC₂ : ∀ x ∈ C₂, x ∈ U) (hsh : 2 ≤ (C₁.toFinset ∩ C₂.toFinset).card)
    (h1 : C₁.length ≤ m₁') (hle : m₁' ≤ m₂') (h2 : m₂' ≤ C₂.length)
    (hs : m₁' + m₂' = C₁.length + C₂.length) :
    ∃ (Q' : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q' ++ [D₁, D₂]) ∧
      Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂' ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U Q Q' ∧
      EquivOff U (Q ++ [C₁, C₂]) (Q' ++ [D₁, D₂]) := by
  have aux : ∀ (d : ℕ) (Q : List (List V)) (C₁ C₂ : List V),
      IsDecomp (completeEdges V) (Q ++ [C₁, C₂]) → (∀ x ∈ C₁, x ∈ U) → (∀ x ∈ C₂, x ∈ U) →
      2 ≤ (C₁.toFinset ∩ C₂.toFinset).card →
      C₁.length + d = m₁' → m₁' + m₂' = C₁.length + C₂.length →
      ∃ (Q' : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q' ++ [D₁, D₂]) ∧
        Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂' ∧
        (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U Q Q' := by
    intro d
    induction d with
    | zero =>
      intro Q C₁ C₂ h hc1 hc2 _ hd hs
      exact ⟨Q, C₁, C₂, h, rfl, by omega, by omega, hc1, hc2, EquivOn.refl⟩
    | succ d ih =>
      intro Q C₁ C₂ h hc1 hc2 hsh hd hs
      obtain ⟨hQ, hL⟩ := isDecomp_append_split h
      obtain ⟨P', D₁, D₂, hP', hlen, hEq, hLU, hD, hd1, hd2, hsh'⟩ :=
        long_lemma_3_4_local U Q C₁ C₂ hQ (Loc.leaveIn_of_decomp hL hc1 hc2) hL (by omega) hsh
      obtain ⟨hD1, hD2⟩ := Loc.verts_of_leaveIn hLU hD
      obtain ⟨Q', E₁, E₂, hE, hlen', he1, he2, hE1, hE2, hEq'⟩ :=
        ih P' D₁ D₂ (isDecomp_append_join hP' hD) hD1 hD2 (hsh' ▸ hsh) (by omega) (by omega)
      exact ⟨Q', E₁, E₂, hE, hlen'.trans hlen, he1, he2, hE1, hE2, hEq.trans hEq'⟩
  obtain ⟨Q', D₁, D₂, hE, hlen, he1, he2, hD1, hD2, hEq⟩ :=
    aux (m₁' - C₁.length) Q C₁ C₂ h hC₁ hC₂ hsh (by omega) hs
  have hin : ∀ {X Y : List V}, (∀ x ∈ X, x ∈ U) → (∀ x ∈ Y, x ∈ U) →
      ∀ c ∈ [X, Y], ∀ x ∈ c, x ∈ U := by
    intro X Y hX hY c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hX
    · exact hY
  exact ⟨Q', D₁, D₂, hE, hlen, he1, he2, hD1, hD2, hEq,
    Loc.equivOff_append hEq (hin hC₁ hC₂) (hin hD1 hD2)⟩

end LongLocal

end Alspach
