module

public import Alspach.Switch

@[expose] public section

/-!
# Bryant–Horsley 2009 ("Long"), Lemma 3.2, `n` odd (first step)

Source: D. Bryant and D. Horsley, *Decompositions of complete graphs into long cycles* (Long),
Bull. London Math. Soc. 41(5) (2009), 927–934, doi:10.1112/blms/bdp069; Lemma 3.2.

The target is Long's **Lemma 1.2** (page 928): if `K_n` has an `(M, m₁, m₂)*`-decomposition in
which an `m₁`-cycle and an `m₂`-cycle share at least two vertices, then it has an
`(M, m₁', m₂')*`-decomposition for all `m₁ ≤ m₁' ≤ m₂' ≤ m₂` **with `m₁' + m₂' = m₁ + m₂`**.
Long proves it (Section 3, pages 930–932) by repeating Lemma 3.4, which uses Thomason's
theorem (Theorem 3.1: a Hamilton-decomposable 4-regular multigraph has a second Hamilton
decomposition) and Lemma 3.3, which repeats **Lemma 3.2**. Lemma 3.2 is the one place where Long
switches; it is proved here in full for cycle packings (`n` odd: no 1-factor), using
`exists_switch` (Long Lemma 2.1).

Long Lemma 3.2 (page 930), with `L` the leave of an `(M)*`-packing, `L = C₁ ∪ C₂` a
`c₁`-cycle and a `c₂`-cycle, `vw ∈ E(C₂)`, `v ∉ V(C₁)`, `w ∈ V(C₁)`, `y, z` the two neighbours
of `w` in `C₁`: there is an `(M)*`-packing with leave `L'` such that
(i) `L'` has the same degree sequence as `L` and decomposes into a `(c₁+1)`-cycle and a
`(c₂−1)`-cycle; or (ii) `E(L') = (E(L) \ {wy, wz}) ∪ {vy, vz}`.

"Same degree sequence" is given here as what the later steps use for a leave that is two
edge-disjoint cycles: its degree-4 vertices are the vertices the two cycles share, and the new
shared set is the image of the old one under a permutation `σ` of the vertices.
-/

namespace Alspach

section LongL32

variable {V : Type*} [DecidableEq V]

/-! ## Small list and edge facts -/

theorem lastOr_cons_irrel (d d' x : V) (r : List V) : lastOr d (x :: r) = lastOr d' (x :: r) := by
  induction r generalizing x with
  | nil => rfl
  | cons y r ih => exact ih y

theorem lastOr_append_single (d : V) (l : List V) (b : V) : lastOr d (l ++ [b]) = b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => exact ih

theorem lastOr_cons_append_single (d x : V) (l : List V) (b : V) :
    lastOr d (x :: (l ++ [b])) = b :=
  lastOr_append_single d (x :: l) b

theorem lastOr_mem_tail (d y a : V) (p : List V) : lastOr d (y :: a :: p) ∈ a :: p :=
  lastOr_mem d a p

theorem not_mem_pe {l : List V} {a t : V} (ha : a ∉ l) : s(a, t) ∉ pe l := by
  intro h
  obtain ⟨x, hx, y, hy, he⟩ := mem_pe h
  rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
  · subst h1; exact ha hx
  · subst h1; exact ha hy

theorem mem_d1_iff {a v w y : V} {p : List V} (hav : a ≠ v) :
    a ∈ v :: y :: (p ++ [w]) ↔ a ∈ w :: y :: p := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hav, false_or]
  tauto

/-- The edges of a cycle `a, x, ..., last`: `ax`, the path `x ... last`, and `last a`. -/
theorem ce_cc (a x : V) (r : List V) :
    cycleEdges (a :: x :: r) = s(a, x) :: (pe (x :: r) ++ [s(lastOr a (x :: r), a)]) := by
  rw [cycleEdges_cons, pe_seg]

theorem edgesOf_pair (a b : List V) : edgesOf [a, b] = cycleEdges a ++ cycleEdges b := by
  simp [edgesOf]

/-- Reading a cycle backwards from the same vertex gives the same edges. -/
theorem cycleEdges_cons_reverse (a : V) (l : List V) :
    (cycleEdges (a :: l.reverse)).Perm (cycleEdges (a :: l)) := by
  rw [cycleEdges_cons, cycleEdges_cons,
    show a :: (l.reverse ++ [a]) = (a :: (l ++ [a])).reverse by simp, pe_reverse]
  exact List.reverse_perm _

/-- A cycle decomposition is unchanged by replacing each cycle with one with the same edges. -/
theorem IsDecomp.of_perm {E : Finset (Sym2 V)} {cs cs' : List (List V)} (h : IsDecomp E cs)
    (hp : (edgesOf cs').Perm (edgesOf cs)) (hc : ∀ c ∈ cs', IsCycleList c) : IsDecomp E cs' :=
  ⟨⟨hc, hp.nodup_iff.2 h.nodup, fun e he => h.subset e (hp.subset he)⟩,
    fun e he => hp.symm.subset (h.cover e he)⟩

/-- Membership in `L ∆ S` when `S` is two edges `a, b` of `L` and two edges `c, d` outside it. -/
theorem mem_symmDiff_swap {L S : Finset (Sym2 V)} {a b c d : Sym2 V}
    (hS : ∀ e, e ∈ S ↔ e = a ∨ e = b ∨ e = c ∨ e = d)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∉ L) (hd : d ∉ L) (e : Sym2 V) :
    e ∈ symmDiff L S ↔ (e ∈ L ∧ e ≠ a ∧ e ≠ b) ∨ e = c ∨ e = d := by
  rw [Finset.mem_symmDiff, hS e]
  constructor
  · rintro (⟨he, hne⟩ | ⟨h, hne⟩)
    · exact Or.inl ⟨he, fun h => hne (Or.inl h), fun h => hne (Or.inr (Or.inl h))⟩
    · rcases h with h | h | h | h
      · exact absurd (h ▸ ha) hne
      · exact absurd (h ▸ hb) hne
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (⟨he, hea, heb⟩ | h | h)
    · refine Or.inl ⟨he, ?_⟩
      rintro (h | h | h | h)
      · exact hea h
      · exact heb h
      · exact hc (h ▸ he)
      · exact hd (h ▸ he)
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl h)), h ▸ hc⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr h)), h ▸ hd⟩

/-- Trading two edges `a, b` of a decomposed edge set `L` for two new edges `c, d` keeps a
decomposition, when the new cycles' edges are the old ones with `a, b` replaced by `c, d`. -/
theorem isDecomp_swap {L L' : Finset (Sym2 V)} {C D : List (List V)} {a b c d : Sym2 V}
    {R : List (Sym2 V)} (hC : IsDecomp L C) (hCp : (edgesOf C).Perm (a :: b :: R))
    (hDc : ∀ X ∈ D, IsCycleList X) (hDp : (edgesOf D).Perm (c :: d :: R))
    (hc : c ∉ L) (hd : d ∉ L) (hcd : c ≠ d)
    (hL' : ∀ e, e ∈ L' ↔ (e ∈ L ∧ e ≠ a ∧ e ≠ b) ∨ e = c ∨ e = d) : IsDecomp L' D := by
  have hnd : (a :: b :: R).Nodup := hCp.nodup_iff.1 hC.nodup
  have hRL : ∀ e ∈ R, e ∈ L := fun e he =>
    hC.subset e (hCp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
  have ha : a ∉ R := fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h)
  have hb : b ∉ R := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have hR : R.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
  refine ⟨⟨hDc, ?_, ?_⟩, ?_⟩
  · rw [hDp.nodup_iff]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h => hd (hRL _ h), hR⟩⟩
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hcd h
    · exact hc (hRL _ h)
  · intro e he
    rw [hL']
    rcases List.mem_cons.1 (hDp.subset he) with h | h
    · exact Or.inr (Or.inl h)
    rcases List.mem_cons.1 h with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨hRL e h, fun h' => ha (h' ▸ h), fun h' => hb (h' ▸ h)⟩
  · intro e he
    rw [hL'] at he
    rcases he with ⟨heL, hea, heb⟩ | h | h
    · rcases List.mem_cons.1 (hCp.subset (hC.cover e heL)) with h | h
      · exact absurd h hea
      rcases List.mem_cons.1 h with h | h
      · exact absurd h heb
      · exact hDp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · exact hDp.symm.subset (h ▸ List.mem_cons_self)
    · exact hDp.symm.subset (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- A switched cycle has the length of the old one. -/
theorem SwitchedCycle.length_eq {α β : V} {c c' : List V} (h : SwitchedCycle α β c c') :
    c'.length = c.length := by
  by_cases ha : α ∈ c <;> by_cases hb : β ∈ c
  · rcases h.2.2 ha hb with h | h | ⟨k, p, q, hk, h | h⟩
    · simp [h]
    · simp [h]
    · rw [h, ← List.length_rotate c k, hk]; simp
    · rw [h, ← List.length_rotate c k, hk]; simp
  · rcases h.2.1 (Or.inl ⟨ha, hb⟩) with h | h <;> simp [h]
  · rcases h.2.1 (Or.inr ⟨hb, ha⟩) with h | h <;> simp [h]
  · rw [h.1 ha hb]

theorem map_length_of_forall₂ {α β : V} {P P' : List (List V)}
    (h : List.Forall₂ (SwitchedCycle α β) P P') : P'.map List.length = P.map List.length := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp [ih, hc.length_eq]

/-! ## Lemma 3.2, normalised: `C₁ = w y ... z`, `C₂ = v w x ... u` -/

variable [Fintype V]

set_option maxHeartbeats 1000000 in
/-- **Long Lemma 3.2** (page 930) with the cycles read from `w` and `v`:
`C₁ = w :: y :: p` (so `z = lastOr w (y :: p)`), `C₂ = v :: w :: x :: r`
(so `u = lastOr v (x :: r)`), and `y ≠ u` (Long: "we may assume `y ≠ u`"). -/
theorem long_lemma_3_2_core {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    {v w x y : V} {p r : List V}
    (hL : IsDecomp (leave (completeEdges V) P) [w :: y :: p, v :: w :: x :: r])
    (hp : p ≠ []) (hv0 : v ∉ w :: y :: p) (hyu : y ≠ lastOr v (x :: r)) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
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
  obtain ⟨P', hP', hF, -, hL'⟩ := hsw y hZy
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
    refine ⟨P', hP', hlen, Or.inl ⟨v :: y :: (p ++ [w]), w :: x :: r, ?_, by simp, by simp, ?_⟩⟩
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
      refine ⟨P', hP', hlen, Or.inr ?_⟩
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
      refine ⟨P', hP', hlen, Or.inl ⟨v :: y :: (p ++ [w]), v :: x :: r, ?_, by simp, by simp, ?_⟩⟩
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

/-! ## Lemma 3.2 as Long states it: any cycles `C₁`, `C₂` -/

theorem exists_rotate_cons {c : List V} {a : V} (ha : a ∈ c) : ∃ k l, c.rotate k = a :: l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  exact ⟨s.length, t ++ s, by rw [List.rotate_append_length_eq]; rfl⟩

/-- Read a cycle from `w`: `w, y, ..., z`. -/
theorem exists_form1 {c : List V} (hc : IsCycleList c) {w : V} (hw : w ∈ c) :
    ∃ y m z, (w :: y :: (m ++ [z])).Perm c ∧
      (cycleEdges (w :: y :: (m ++ [z]))).Perm (cycleEdges c) := by
  obtain ⟨k, l, hk⟩ := exists_rotate_cons hw
  have hlen : 3 ≤ (w :: l).length := by rw [← hk, List.length_rotate]; exact hc.2
  obtain ⟨y, l', rfl⟩ : ∃ y l', l = y :: l' :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen)
  have hl' : l'.reverse ≠ [] := by
    intro h
    rw [List.reverse_eq_nil_iff] at h
    subst h
    simp at hlen
  obtain ⟨z, m', hm⟩ := List.exists_cons_of_ne_nil hl'
  have hl'e : l' = m'.reverse ++ [z] := by rw [← List.reverse_reverse l', hm]; simp
  refine ⟨y, m'.reverse, z, ?_, ?_⟩
  · rw [← hl'e, ← hk]; exact List.rotate_perm c k
  · rw [← hl'e, ← hk]; exact cycleEdges_rotate c k

/-- Read a cycle through the edge `vw` from `v` towards `w`: `v, w, x, ..., u`. -/
theorem exists_form2 {c : List V} (hc : IsCycleList c) {v w : V} (h : s(v, w) ∈ cycleEdges c) :
    ∃ x r, (v :: w :: x :: r).Perm c ∧ (cycleEdges (v :: w :: x :: r)).Perm (cycleEdges c) := by
  have hv : v ∈ c := mem_of_mem_cycleEdges h (Sym2.mem_mk_left v w)
  obtain ⟨k, l, hk⟩ := exists_rotate_cons hv
  have hP1 : (v :: l).Perm c := hk ▸ List.rotate_perm c k
  have hE1 : (cycleEdges (v :: l)).Perm (cycleEdges c) := hk ▸ cycleEdges_rotate c k
  have hnd : (v :: l).Nodup := hP1.nodup_iff.2 hc.1
  have hlen : 3 ≤ (v :: l).length := hP1.length_eq ▸ hc.2
  have hvw : v ≠ w := fun e => not_isDiag_of_mem_cycleEdges hc h (Sym2.mk_isDiag_iff.2 e)
  obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen)
  have h' : s(v, w) ∈ cycleEdges (v :: a :: l') := hE1.symm.subset h
  rw [ce_cc] at h'
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h'
  rcases h' with h' | h' | h'
  · have hwa : w = a := Sym2.congr_right.1 h'
    subst hwa
    obtain ⟨x, r, rfl⟩ : ∃ x r, l' = x :: r :=
      List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen)
    exact ⟨x, r, hP1, hE1⟩
  · exact absurd h' (not_mem_pe (List.nodup_cons.1 hnd).1)
  · have hwl : w = lastOr v (a :: l') := by
      rcases Sym2.eq_iff.1 h' with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd h2.symm hvw
      · exact h2
    obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil (show (a :: l').reverse ≠ [] by simp)
    have hl : a :: l' = rest.reverse ++ [b] := by
      rw [← List.reverse_reverse (a :: l'), hb]; simp
    have hbw : b = w := by rw [hwl, hl, lastOr_append_single]
    rw [hbw] at hb
    have hlen2 : 3 ≤ rest.length + 2 := by
      have := congrArg List.length hb
      simp only [List.length_reverse, List.length_cons] at this hlen
      omega
    obtain ⟨x, r, rfl⟩ : ∃ x r, rest = x :: r :=
      List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen2)
    refine ⟨x, r, ?_, ?_⟩
    · rw [← hb]; exact (List.Perm.cons v (List.reverse_perm _)).trans hP1
    · rw [← hb]; exact (cycleEdges_cons_reverse v (a :: l')).trans hE1

/-- **Long Lemma 3.2** (Bryant–Horsley 2009, page 930), odd-order specialization of Long Lemma 3.2.
`P` is an `(M)*`-packing of `K_V` (cycles only) whose leave `L` decomposes into the cycles `C₁`,
`C₂`; `vw ∈ E(C₂)`, `v ∉ V(C₁)`, `w ∈ V(C₁)`; `y ≠ z` are the two neighbours of `w` in `C₁`.
Then some `(M)*`-packing `P'` (same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, a `(c₁+1)`-cycle and a `(c₂−1)`-cycle whose shared vertices are the image of
those of `C₁`, `C₂` under a permutation `σ` (so the degree sequence is kept), or
(ii) `E(L') = (E(L) \ {wy, wz}) ∪ {vy, vz}`. -/
theorem long_lemma_3_2 {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    {C₁ C₂ : List V} (hL : IsDecomp (leave (completeEdges V) P) [C₁, C₂])
    {v w : V} (hvw : s(v, w) ∈ cycleEdges C₂) (hv : v ∉ C₁) (hw : w ∈ C₁) :
    ∃ y z : V, y ≠ z ∧ s(w, y) ∈ cycleEdges C₁ ∧ s(w, z) ∈ cycleEdges C₁ ∧
      ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
        P'.map List.length = P.map List.length ∧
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
          P'.map List.length = P.map List.length ∧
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
    obtain ⟨P', hP', hlen, hout⟩ := long_lemma_3_2_core hP hL2 hp' hv' hyu
    have hz1 : lastOr w (y' :: p') ∈ p' := by
      obtain ⟨a, p'', rfl⟩ := List.exists_cons_of_ne_nil hp'
      exact lastOr_mem_tail w y' a p''
    have hnd := hP1'.nodup_iff.2 hC1.1
    refine ⟨y', lastOr w (y' :: p'), ?_, ?_, ?_, P', hP', hlen, ?_⟩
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

/-! ## Lemma 1.2 from Lemma 3.4

A decomposition `Q ++ [C₁, C₂]` of `K_V` is the same thing as the packing `Q` whose leave
decomposes into `C₁, C₂`. Long's proof of Lemma 1.2 is "repeated application of Lemma 3.4";
that iteration is proved here. Lemma 3.4 itself (Thomason's theorem + Lemma 3.3, which repeats
Lemma 3.2) is not proved: it is the hypothesis `LongLemma34 V`. -/

/-- **Long Lemma 1.2** (Bryant–Horsley 2009, page 928), `n = |V|` odd (no 1-factor):
if `K_V` has an `(M, m₁, m₂)*`-decomposition `Q ++ [C₁, C₂]` (`Q` has lengths `M`, `C₁` is an
`m₁`-cycle, `C₂` an `m₂`-cycle) in which `C₁` and `C₂` share at least two vertices, then for
all `m₁ ≤ m₁' ≤ m₂' ≤ m₂` with `m₁' + m₂' = m₁ + m₂` it has an `(M, m₁', m₂')*`-decomposition. -/
def LongLemma12 (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (Q : List (List V)) (C₁ C₂ : List V) (m₁' m₂' : ℕ),
    IsDecomp (completeEdges V) (Q ++ [C₁, C₂]) →
    2 ≤ (C₁.toFinset ∩ C₂.toFinset).card →
    C₁.length ≤ m₁' → m₁' ≤ m₂' → m₂' ≤ C₂.length → m₁' + m₂' = C₁.length + C₂.length →
    ∃ (Q' : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q' ++ [D₁, D₂]) ∧
      Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂'

/-- **Long Lemma 3.4** (page 932), `n` odd: an `(M)*`-packing whose leave is an `a₁`-cycle and an
`a₂`-cycle, `a₁ < a₂`, with at least two degree-4 vertices (= shared vertices of the two cycles)
gives an `(M)*`-packing whose leave is an `(a₁+1)`-cycle and an `(a₂−1)`-cycle with the same
degree sequence (= the same number of shared vertices). -/
def LongLemma34 (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (P : List (List V)) (A₁ A₂ : List V), IsPacking (completeEdges V) P →
    IsDecomp (leave (completeEdges V) P) [A₁, A₂] → A₁.length < A₂.length →
    2 ≤ (A₁.toFinset ∩ A₂.toFinset).card →
    ∃ (P' : List (List V)) (D₁ D₂ : List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
      D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
      (D₁.toFinset ∩ D₂.toFinset).card = (A₁.toFinset ∩ A₂.toFinset).card

theorem isDecomp_append_split {Q R : List (List V)} (h : IsDecomp (completeEdges V) (Q ++ R)) :
    IsPacking (completeEdges V) Q ∧ IsDecomp (leave (completeEdges V) Q) R := by
  have hnd := h.nodup
  rw [edgesOf_append] at hnd
  have hdis := List.disjoint_of_nodup_append hnd
  refine ⟨⟨fun c hc => h.isCycle c (List.mem_append_left _ hc), hnd.of_append_left,
    fun e he => h.subset e (by rw [edgesOf_append]; exact List.mem_append_left _ he)⟩,
    ⟨fun c hc => h.isCycle c (List.mem_append_right _ hc), hnd.of_append_right,
    fun e he => mem_leave.2 ⟨h.subset e (by rw [edgesOf_append]; exact List.mem_append_right _ he),
      fun hq => hdis hq he⟩⟩, fun e he => ?_⟩
  obtain ⟨heK, heQ⟩ := mem_leave.1 he
  have := h.cover e heK
  rw [edgesOf_append, List.mem_append] at this
  exact this.resolve_left heQ

theorem isDecomp_append_join {Q R : List (List V)} (hQ : IsPacking (completeEdges V) Q)
    (hR : IsDecomp (leave (completeEdges V) Q) R) : IsDecomp (completeEdges V) (Q ++ R) := by
  have hRQ : ∀ e ∈ edgesOf R, e ∉ edgesOf Q := fun e he => (mem_leave.1 (hR.subset e he)).2
  refine ⟨⟨fun c hc => ?_, ?_, fun e he => ?_⟩, fun e he => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hQ.isCycle c hc
    · exact hR.isCycle c hc
  · rw [edgesOf_append]
    exact hQ.nodup.append hR.nodup (fun e h1 h2 => hRQ e h2 h1)
  · rw [edgesOf_append, List.mem_append] at he
    rcases he with he | he
    · exact hQ.subset e he
    · exact (mem_leave.1 (hR.subset e he)).1
  · rw [edgesOf_append, List.mem_append]
    by_cases hq : e ∈ edgesOf Q
    · exact Or.inl hq
    · exact Or.inr (hR.cover e (mem_leave.2 ⟨he, hq⟩))

/-- Long's proof of Lemma 1.2 ("repeated application of Lemma 3.4"), `n` odd. -/
theorem longLemma12_of_longLemma34 (h34 : LongLemma34 V) : LongLemma12 V := by
  have aux : ∀ (d : ℕ) (Q : List (List V)) (C₁ C₂ : List V) (m₁' m₂' : ℕ),
      IsDecomp (completeEdges V) (Q ++ [C₁, C₂]) → 2 ≤ (C₁.toFinset ∩ C₂.toFinset).card →
      C₁.length + d = m₁' → m₁' ≤ m₂' → m₁' + m₂' = C₁.length + C₂.length →
      ∃ (Q' : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q' ++ [D₁, D₂]) ∧
        Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂' := by
    intro d
    induction d with
    | zero =>
      intro Q C₁ C₂ m₁' m₂' h _ hd _ hs
      exact ⟨Q, C₁, C₂, h, rfl, by omega, by omega⟩
    | succ d ih =>
      intro Q C₁ C₂ m₁' m₂' h hsh hd hle hs
      obtain ⟨hQ, hL⟩ := isDecomp_append_split h
      obtain ⟨P', D₁, D₂, hP', hlen, hD, h1, h2, hsh'⟩ :=
        h34 Q C₁ C₂ hQ hL (by omega) hsh
      obtain ⟨Q', E₁, E₂, hE, hlen', he1, he2⟩ :=
        ih P' D₁ D₂ m₁' m₂' (isDecomp_append_join hP' hD) (hsh' ▸ hsh) (by omega) hle (by omega)
      exact ⟨Q', E₁, E₂, hE, hlen'.trans hlen, he1, he2⟩
  intro Q C₁ C₂ m₁' m₂' h hsh h1 hle _ hs
  exact aux (m₁' - C₁.length) Q C₁ C₂ m₁' m₂' h hsh (by omega) hle hs

end LongL32

end Alspach
