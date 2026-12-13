module

public import Alspach.EvenLong
public import Alspach.EvenSwitch
public import Alspach.LongSwitch

@[expose] public section

/-!
# Long Lemma 3.2 and Lemma 1.2, `n` even (packings `{F} ∪ P` with a 1-factor `F`)

The odd proof (`LongSwitch.lean`, `long_lemma_3_2_core`, `long_lemma_3_2`,
`longLemma12_of_longLemma34`) carried over: `IsPacking (completeEdges V) P` becomes
`IsEvenPacking F P`, `leave` becomes `evenLeave`, and `exists_switch` becomes
`exists_switch_even` (V Lemma 24 for even `n`), whose new 1-factor is `F` or `π(F)`.
The internal forms also return `F'.card = F.card` (π is a bijection on edges), which
Lemma 3.3 uses to compare leave sizes. The list and leave-edge arguments are unchanged.
-/

namespace Alspach

section EvenL32

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option maxHeartbeats 1000000 in
/-- **Long Lemma 3.2** (page 930) with the cycles read from `w` and `v`:
`C₁ = w :: y :: p` (so `z = lastOr w (y :: p)`), `C₂ = v :: w :: x :: r`
(so `u = lastOr v (x :: r)`), and `y ≠ u` (Long: "we may assume `y ≠ u`"). -/
theorem even_long_lemma_3_2_core {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P)
    {v w x y : V} {p r : List V}
    (hL : IsDecomp (evenLeave F P) [w :: y :: p, v :: w :: x :: r])
    (hp : p ≠ []) (hv0 : v ∉ w :: y :: p) (hyu : y ≠ lastOr v (x :: r)) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧ F'.card = F.card ∧
      P'.map List.length = P.map List.length ∧
      ((∃ D₁ D₂ : List V, IsDecomp (evenLeave F' P') [D₁, D₂] ∧
          D₁.length = (w :: y :: p).length + 1 ∧ D₂.length + 1 = (v :: w :: x :: r).length ∧
          ∃ σ : Equiv.Perm V, ∀ a,
            (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ w :: y :: p ∧ σ a ∈ v :: w :: x :: r)) ∨
        evenLeave F' P' =
          (evenLeave F P \ {s(w, y), s(w, lastOr w (y :: p))}) ∪
            {s(v, y), s(v, lastOr w (y :: p))}) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, lastOr w (y :: p) = z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, lastOr v (x :: r) = u := ⟨_, rfl⟩
  rw [hz]
  rw [hu] at hyu
  set L := evenLeave F P with hLdef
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
  obtain ⟨hpair, hsw⟩ := exists_switch_even hvw hP
  obtain ⟨⟨htv, htw, htx⟩, hty, -⟩ := hpair y hZy
  obtain ⟨F', P', hP', hFc, hF, -, hL'⟩ := hsw y hZy
  have hcard : F'.card = F.card := by
    rcases hFc with rfl | rfl
    · rfl
    · exact Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective _))
  have hlen := map_length_of_forall₂ hF
  set t := pairZE F v w P y with ht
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
    refine ⟨F', P', hP', hcard, hlen, Or.inl ⟨v :: y :: (p ++ [w]), w :: x :: r, ?_, by simp, by simp, ?_⟩⟩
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
      refine ⟨F', P', hP', hcard, hlen, Or.inr ?_⟩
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
      refine ⟨F', P', hP', hcard, hlen, Or.inl ⟨v :: y :: (p ++ [w]), v :: x :: r, ?_, by simp, by simp, ?_⟩⟩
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

/-- **Long Lemma 3.2** (Bryant–Horsley 2009, page 930), `n` even, with the 1-factor carried.
`{F} ∪ P` is an `(M)*`-packing of `K_V` (`F` a 1-factor) whose leave `L` decomposes into the cycles `C₁`,
`C₂`; `vw ∈ E(C₂)`, `v ∉ V(C₁)`, `w ∈ V(C₁)`; `y ≠ z` are the two neighbours of `w` in `C₁`.
Then some even packing `{F'} ∪ P'` (`|F'| = |F|`, same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, a `(c₁+1)`-cycle and a `(c₂−1)`-cycle whose shared vertices are the image of
those of `C₁`, `C₂` under a permutation `σ` (so the degree sequence is kept), or
(ii) `E(L') = (E(L) \ {wy, wz}) ∪ {vy, vz}`. -/
theorem even_long_lemma_3_2_card {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P)
    {C₁ C₂ : List V} (hL : IsDecomp (evenLeave F P) [C₁, C₂])
    {v w : V} (hvw : s(v, w) ∈ cycleEdges C₂) (hv : v ∉ C₁) (hw : w ∈ C₁) :
    ∃ y z : V, y ≠ z ∧ s(w, y) ∈ cycleEdges C₁ ∧ s(w, z) ∈ cycleEdges C₁ ∧
      ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧ F'.card = F.card ∧
        P'.map List.length = P.map List.length ∧
        ((∃ D₁ D₂ : List V, IsDecomp (evenLeave F' P') [D₁, D₂] ∧
            D₁.length = C₁.length + 1 ∧ D₂.length + 1 = C₂.length ∧
            ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ C₁ ∧ σ a ∈ C₂)) ∨
          evenLeave F' P' =
            (evenLeave F P \ {s(w, y), s(w, z)}) ∪ {s(v, y), s(v, z)}) := by
  have hC1 : IsCycleList C₁ := hL.isCycle _ (by simp)
  have hC2 : IsCycleList C₂ := hL.isCycle _ (by simp)
  obtain ⟨y, m, z, hP1, hE1⟩ := exists_form1 hC1 hw
  obtain ⟨x, r, hP2, hE2⟩ := exists_form2 hC2 hvw
  have key : ∀ (y' : V) (p' : List V), (w :: y' :: p').Perm C₁ →
      (cycleEdges (w :: y' :: p')).Perm (cycleEdges C₁) → p' ≠ [] →
      y' ≠ lastOr v (x :: r) →
      ∃ y z : V, y ≠ z ∧ s(w, y) ∈ cycleEdges C₁ ∧ s(w, z) ∈ cycleEdges C₁ ∧
        ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧ F'.card = F.card ∧
          P'.map List.length = P.map List.length ∧
          ((∃ D₁ D₂ : List V, IsDecomp (evenLeave F' P') [D₁, D₂] ∧
              D₁.length = C₁.length + 1 ∧ D₂.length + 1 = C₂.length ∧
              ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ C₁ ∧ σ a ∈ C₂)) ∨
            evenLeave F' P' =
              (evenLeave F P \ {s(w, y), s(w, z)}) ∪ {s(v, y), s(v, z)}) := by
    intro y' p' hP1' hE1' hp' hyu
    have hL2 : IsDecomp (evenLeave F P) [w :: y' :: p', v :: w :: x :: r] := by
      refine hL.of_perm ?_ ?_
      · rw [edgesOf_pair, edgesOf_pair]; exact hE1'.append hE2
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨hP1'.nodup_iff.2 hC1.1, hP1'.length_eq ▸ hC1.2⟩
        · exact ⟨hP2.nodup_iff.2 hC2.1, hP2.length_eq ▸ hC2.2⟩
    have hv' : v ∉ w :: y' :: p' := fun h => hv (hP1'.subset h)
    obtain ⟨F', P', hP', hcard, hlen, hout⟩ := even_long_lemma_3_2_core hP hL2 hp' hv' hyu
    have hz1 : lastOr w (y' :: p') ∈ p' := by
      obtain ⟨a, p'', rfl⟩ := List.exists_cons_of_ne_nil hp'
      exact lastOr_mem_tail w y' a p''
    have hnd := hP1'.nodup_iff.2 hC1.1
    refine ⟨y', lastOr w (y' :: p'), ?_, ?_, ?_, F', P', hP', hcard, hlen, ?_⟩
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

/-! ## Lemma 1.2, `n` even, from Lemma 3.4

An `(M, m₁, m₂)*`-decomposition of `K_V` for `n` even is `{F} ∪ Q ∪ {C₁, C₂}` with `F` a
1-factor: `IsOneFactor F` and `IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂])`. -/

/-- **Long Lemma 1.2** (page 928), `n` even: if `K_V` has an `(M, m₁, m₂)*`-decomposition
`{F} ∪ Q ∪ {C₁, C₂}` in which `C₁` and `C₂` share at least two vertices, then for all
`m₁ ≤ m₁' ≤ m₂' ≤ m₂` with `m₁' + m₂' = m₁ + m₂` it has an `(M, m₁', m₂')*`-decomposition. -/
def EvenLongLemma12 (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (F : Finset (Sym2 V)) (Q : List (List V)) (C₁ C₂ : List V) (m₁' m₂' : ℕ),
    IsOneFactor F → IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂]) →
    2 ≤ (C₁.toFinset ∩ C₂.toFinset).card →
    C₁.length ≤ m₁' → m₁' ≤ m₂' → m₂' ≤ C₂.length → m₁' + m₂' = C₁.length + C₂.length →
    ∃ (F' : Finset (Sym2 V)) (Q' : List (List V)) (D₁ D₂ : List V), IsOneFactor F' ∧
      IsDecomp (completeEdges V \ F') (Q' ++ [D₁, D₂]) ∧
      Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂'

theorem isDecomp_append_split_any {E : Finset (Sym2 V)} {Q R : List (List V)}
    (h : IsDecomp E (Q ++ R)) : IsPacking E Q ∧ IsDecomp (leave E Q) R := by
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

theorem isDecomp_append_join_any {E : Finset (Sym2 V)} {Q R : List (List V)}
    (hQ : IsPacking E Q) (hR : IsDecomp (leave E Q) R) : IsDecomp E (Q ++ R) := by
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

/-- Long's proof of Lemma 1.2 ("repeated application of Lemma 3.4"), `n` even. -/
theorem evenLongLemma12_of_evenLongLemma34 (h34 : EvenLongLemma34 V) : EvenLongLemma12 V := by
  have aux : ∀ (d : ℕ) (F : Finset (Sym2 V)) (Q : List (List V)) (C₁ C₂ : List V) (m₁' m₂' : ℕ),
      IsOneFactor F → IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂]) →
      2 ≤ (C₁.toFinset ∩ C₂.toFinset).card →
      C₁.length + d = m₁' → m₁' ≤ m₂' → m₁' + m₂' = C₁.length + C₂.length →
      ∃ (F' : Finset (Sym2 V)) (Q' : List (List V)) (D₁ D₂ : List V), IsOneFactor F' ∧
        IsDecomp (completeEdges V \ F') (Q' ++ [D₁, D₂]) ∧
        Q'.map List.length = Q.map List.length ∧ D₁.length = m₁' ∧ D₂.length = m₂' := by
    intro d
    induction d with
    | zero =>
      intro F Q C₁ C₂ m₁' m₂' hF h _ hd _ hs
      exact ⟨F, Q, C₁, C₂, hF, h, rfl, by omega, by omega⟩
    | succ d ih =>
      intro F Q C₁ C₂ m₁' m₂' hF h hsh hd hle hs
      obtain ⟨hQ, hL⟩ := isDecomp_append_split_any h
      obtain ⟨F', P', D₁, D₂, hP', hlen, hD, h1, h2, hsh'⟩ :=
        h34 F Q C₁ C₂ ⟨hF, hQ⟩ hL (by omega) hsh
      obtain ⟨F'', Q', E₁, E₂, hF'', hE, hlen', he1, he2⟩ :=
        ih F' P' D₁ D₂ m₁' m₂' hP'.oneFactor (isDecomp_append_join_any hP'.packing hD)
          (hsh' ▸ hsh) (by omega) hle (by omega)
      exact ⟨F'', Q', E₁, E₂, hF'', hE, hlen'.trans hlen, he1, he2⟩
  intro F Q C₁ C₂ m₁' m₂' hF h hsh h1 hle _ hs
  exact aux (m₁' - C₁.length) F Q C₁ C₂ m₁' m₂' hF h hsh (by omega) hle hs

end EvenL32

end Alspach
