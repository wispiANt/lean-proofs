module

public import Alspach.O345Lib

@[expose] public section

/-!
# V Lemmas 31 and 32: `n` even, many 3-cycles, one Hamilton cycle, a 4- or 5-cycle

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemma 31 (`nEvenOneHamMany3sAtLeastOne4`) and
Lemma 32 (`nEvenOneHamMany3sAtLeastOne5`). The inductive hypothesis gives a cycle decomposition
`D` of `K_U` with `|U|` odd.

* Lemma 31: `|U| = n - 3`, vertices `U ⊕ Fin 3` (`∞₁, ∞₂, ∞₃ = inr 0, inr 1, inr 2`); `D` has an
  `(n-3)`-cycle `H` and `(n-4)`-cycles `C₁, C₂`, split into matchings `{I, I₁}` and `{I₂, I₃}`;
  `w ∉ C₁`, `x ∉ C₂`, `y` next to `x` on `H`, `z` the `I₃`-mate of `y`. New: the 1-factor
  `I + ∞₁w + ∞₂∞₃`, `H' = (H - xy) ∪ [x, ∞₂, ∞₁, ∞₃, y]`, the 4-cycle `(∞₃, x, y, z)` and the
  3-cycles `(∞₁, ab)` over `I₁`, `(∞₂, ab)` over `I₂`, `(∞₃, ab)` over `I₃ - yz`.
* Lemma 32: `|U| = n - 1`, vertices `U ⊕ Unit`; `D` has an `(n-1)`-cycle `H` and an
  `(n-2)`-cycle `C` split into matchings `{I, I₁}`; `v ∉ C`, `xy` an edge of `H` missing `v`,
  `w`, `z` the `I₁`-mates of `x`, `y`. New: the 1-factor `I + v∞`, `H' = (H - xy) ∪ [x, ∞, y]`,
  the 5-cycle `(∞, w, x, y, z)` and the 3-cycles over `I₁ - {wx, yz}`. (V's text writes
  `I - {wx, yz}` for the last family; `wx, yz ∈ I₁`, so `I₁` is meant.)

Proof method as in `O4`. V assumes `n ≥ 16` (Lemma 2); `n ≥ 8` suffices here.
-/

namespace Alspach.O345

open Finset Alspach.O4

section Steps

variable {U : Type*} [DecidableEq U] [Fintype U]

/-- V Lemma 32, the construction (`n = 2i + 8`, `|U| = n - 1`). -/
theorem even5_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 7)
    {H C : List U} {D0 : List (List U)} (hD : IsDecomp (completeEdges U) (H :: C :: D0))
    (hH : H.length = 2 * i + 7) (hC : C.length = 2 * i + 6) (hM : D0.map List.length = M) :
    ∃ (F' : Finset (Sym2 (U ⊕ Unit))) (cs : List (List (U ⊕ Unit))), IsOneFactor F' ∧
      IsDecomp (completeEdges (U ⊕ Unit) \ F') cs ∧
      cs.map List.length = (2 * i + 8) :: 5 :: (M ++ List.replicate (i + 1) 3) := by
  have hHc : IsCycleList H := hD.isCycle _ (List.mem_cons_self ..)
  have hCc : IsCycleList C := hD.isCycle _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hdisj : ∀ e ∈ cycleEdges H, e ∉ cycleEdges C := by
    intro e h1 h2
    have hnd := hD.nodup
    rw [edgesOf_cons, edgesOf_cons, List.nodup_append] at hnd
    exact hnd.2.2 _ h1 _ (List.mem_append_left _ h2) rfl
  obtain ⟨v, hvC, hallC⟩ := exists_miss (isCycleList_iff.1 hCc).1 (by rw [hC, hU])
  have hHall := mem_of_length_eq_card (isCycleList_iff.1 hHc).1 (by rw [hH, hU])
  obtain ⟨k, x, y, t, hr⟩ := exists_rotate_end (hHall v) (by omega)
  obtain ⟨hrnd, hrmem, hrE, hrlen⟩ := rot_facts hr (isCycleList_iff.1 hHc).1
  rw [hH] at hrlen
  have htl : (t ++ [v]).length = 2 * i + 5 := by simp only [List.length_cons] at hrlen; omega
  have hxv : x ≠ v := by intro h; rw [h] at hrnd; simp at hrnd
  have hyv : y ≠ v := by intro h; rw [h] at hrnd; simp at hrnd
  have hxyH : s(x, y) ∈ cycleEdges H :=
    hrE.mem_iff.1 (by rw [cycleEdges_xy]; exact List.mem_cons_self ..)
  have hnd := hrnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, -⟩, -, -⟩ := hnd
  obtain ⟨A, B, hA, hB, hAB, hAC, -⟩ :=
    cycle_split (isCycleList_iff.1 hCc).1 (by rw [hC]; omega)
  obtain ⟨w, hxw⟩ := hA.mate (hallC x hxv)
  obtain ⟨z, hyz⟩ := hA.mate (hallC y hyv)
  have hwC : w ∈ C := hA.right hxw
  have hzC : z ∈ C := hA.right hyz
  have hwv : w ≠ v := by rintro rfl; exact hvC hwC
  have hzv : z ≠ v := by rintro rfl; exact hvC hzC
  have hwx : w ≠ x := (hA.ne hxw).symm
  have hzy : z ≠ y := (hA.ne hyz).symm
  have hwy : w ≠ y := by
    rintro rfl
    exact hdisj _ hxyH (hAC _ hxw)
  have hzx : z ≠ x := by
    rintro rfl
    exact hdisj _ hxyH (by rw [Sym2.eq_swap]; exact hAC _ hyz)
  have hwz : w ≠ z := by
    rintro rfl
    exact hxy (hA.eq_of_common hxw hyz)
  have he12 : s(x, w) ≠ s(y, z) := edge_ne_of hxy (Ne.symm hzx)
  -- the new 1-factor
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (U ⊕ Unit)),
      F' = {s(Sum.inl v, Sum.inr ())} ∪ B.image (Sym2.map Sum.inl) := ⟨_, rfl⟩
  have hF'1 : IsOneFactor F' := by
    rw [hF']
    refine ((isMatchOn_single (a := (Sum.inl v : U ⊕ Unit)) (b := Sum.inr ()) (by simp)).union
      (hB.image Sum.inl_injective) ?_).isOneFactor ?_
    · rintro p (rfl | rfl) ⟨u, hu, hup⟩
      · have h := Sum.inl_injective hup
        subst h
        exact hvC hu
      · exact Sum.inl_ne_inr hup
    · rintro (u | ⟨⟩)
      · by_cases huv : u = v
        · left; left; rw [huv]
        · right; exact ⟨u, hallC u huv, rfl⟩
      · left; right; rfl
  -- the new cycles
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 U), R = (A.erase s(x, w)).erase s(y, z) := ⟨_, rfl⟩
  have hRsub : ∀ e ∈ R, e ∈ A := fun e he => by
    rw [hR] at he; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have hRmem : ∀ e ∈ A, e ≠ s(x, w) → e ≠ s(y, z) → e ∈ R := fun e he h1 h2 => by
    rw [hR]; exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, he⟩⟩
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Unit),
      H' = (y :: ((t ++ [v]) ++ [x])).map Sum.inl ++ [Sum.inr ()] := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List (U ⊕ Unit),
      Q = [Sum.inr (), Sum.inl w, Sum.inl x, Sum.inl y, Sum.inl z] := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Unit)),
      cs = H' :: Q :: (D0.map (List.map Sum.inl) ++ tris () R) := ⟨_, rfl⟩
  have edge : ∀ c ∈ cs, ∀ e ∈ cycleEdges c, e ∈ edgesOf cs :=
    fun c hc e he => mem_edgesOf.2 ⟨c, hc, he⟩
  have hH'm : H' ∈ cs := by rw [hcs]; exact List.mem_cons_self ..
  have hQm : Q ∈ cs := by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hD0m : ∀ c ∈ D0, c.map Sum.inl ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)))
  have htm : ∀ e ∈ edgesOf (tris () R), e ∈ edgesOf cs := fun e he => by
    obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
    exact edge c (by
      rw [hcs]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))) e he
  have hH'e : cycleEdges H' = (pe (y :: ((t ++ [v]) ++ [x]))).map (Sym2.map Sum.inl) ++
      [s(Sum.inl x, Sum.inr ()), s(Sum.inr (), Sum.inl y)] := by
    rw [hH', cycleEdges_splice]; rfl
  have hQe : cycleEdges Q = [s(Sum.inr (), Sum.inl w), s(Sum.inl w, Sum.inl x),
      s(Sum.inl x, Sum.inl y), s(Sum.inl y, Sum.inl z), s(Sum.inl z, Sum.inr ())] := by
    rw [hQ, cycleEdges_cons]; rfl
  -- cycles
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with h | h | ⟨c0, hc0, rfl⟩ | hc
    · rw [h, hH']
      refine isCycle_splice hrnd (by simp) (by simp) ?_
      intro u hu
      simp at hu
    · rw [h, hQ]
      exact isCycleList_iff.2 ⟨by simp [hwx, hwy, hwz, hxy, Ne.symm hzx, Ne.symm hzy], by simp⟩
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc0))).map
        Sum.inl_injective
    · exact tris_isCycle () (fun e he => (hA.1 e (hRsub e he)).1) c hc
  -- edges at ∞ (other than `v∞ ∈ F'`)
  have hspoke : ∀ u : U, u ≠ v → s(Sum.inl u, Sum.inr ()) ∈ edgesOf cs := by
    intro u huv
    by_cases hux : u = x
    · rw [hux]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huy : u = y
    · rw [huy]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huw : u = w
    · rw [huw]; exact edge Q hQm _ (by rw [hQe]; simp)
    by_cases huz : u = z
    · rw [huz]; exact edge Q hQm _ (by rw [hQe]; simp)
    obtain ⟨u', hu'⟩ := hA.mate (hallC u huv)
    exact htm _ (tris_spoke () (hRmem _ hu' (edge_ne_of hux huw) (edge_ne_of huy huz))
      (Sym2.mem_mk_left u u'))
  have hvF : (s(Sum.inl v, Sum.inr ()) : Sym2 (U ⊕ Unit)) ∈ F' := by
    rw [hF']; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  -- every edge off `F'` is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Unit) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | ⟨⟩ <;> rcases q with u' | ⟨⟩
      · have huv : u ≠ u' := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have hmap : (s(Sum.inl u, Sum.inl u') : Sym2 (U ⊕ Unit)) =
            Sym2.map Sum.inl s(u, u') := rfl
        have hnB : s(u, u') ∉ B := fun h => hnF (by
          rw [hF', hmap]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
        have h1 : s(u, u') ∈ edgesOf (H :: C :: D0) :=
          hD.cover _ (mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)))
        rw [edgesOf_cons, edgesOf_cons, List.mem_append, List.mem_append] at h1
        rcases h1 with h1 | h1 | h1
        · have h1' := hrE.mem_iff.2 h1
          rw [cycleEdges_xy, List.mem_cons] at h1'
          rcases h1' with h1' | h1'
          · exact edge Q hQm _ (by rw [hQe, hmap, h1']; simp [Sym2.map_mk])
          · refine edge H' hH'm _ ?_
            rw [hH'e, hmap]
            exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1', rfl⟩)
        · rcases hAB _ h1 with h2 | h2
          · by_cases h3 : s(u, u') = s(x, w)
            · exact edge Q hQm _ (by rw [hQe, hmap, h3]; simp [Sym2.map_mk])
            by_cases h4 : s(u, u') = s(y, z)
            · exact edge Q hQm _ (by rw [hQe, hmap, h4]; simp [Sym2.map_mk])
            exact htm _ (by rw [hmap]; exact tris_edge () (hRmem _ h2 h3 h4))
          · exact absurd h2 hnB
        · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
          refine edge _ (hD0m c0 hc0) _ ?_
          rw [cycleEdges_map, hmap]
          exact List.mem_map.2 ⟨_, he0, rfl⟩
      · by_cases huv : u = v
        · rw [huv] at hnF; exact absurd hvF hnF
        · exact hspoke u huv
      · rw [Sym2.eq_swap] at hnF ⊢
        by_cases huv : u' = v
        · rw [huv] at hnF; exact absurd hvF hnF
        · exact hspoke u' huv
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
  -- lengths
  have hAc := hA.card_list (isCycleList_iff.1 hCc).1
  rw [hC] at hAc
  have hRc : R.card = i + 1 := by
    rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨he12.symm, hyz⟩),
      Finset.card_erase_of_mem hxw]
    omega
  have hH'len : H'.length = 2 * i + 8 := by
    rw [hH']
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at htl ⊢
    omega
  have hlens : cs.map List.length = (2 * i + 8) :: 5 :: (M ++ List.replicate (i + 1) 3) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_append, map_length_map, hM, tris_lengths,
      hRc, hH'len, hQ]
    rfl
  have hF'c := card_oneFactor_mul_two hF'1
  rw [Fintype.card_sum, Fintype.card_unit, hU] at hF'c
  have hcW := card_sdiff_add (F := F') hF'1.1
  rw [Fintype.card_sum, Fintype.card_unit, hU,
    choose_two_eq (m := 2 * i + 7 + 1) (k := 2 * i * i + 15 * i + 28)
      (by rw [show 2 * i + 7 + 1 - 1 = 2 * i + 7 by omega]; ring)] at hcW
  have hDsum := hD.sum_length
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hM, hH, hC,
    card_completeEdges, hU, choose_two_eq (m := 2 * i + 7) (k := 2 * i * i + 13 * i + 21)
      (by rw [show 2 * i + 7 - 1 = 2 * i + 6 by omega]; ring)] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Unit) \ F').card := by
    rw [hlens]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨F', cs, hF'1, isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-- V Lemma 31, the construction (`n = 2i + 8`, `|U| = n - 3`). -/
theorem even4_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 5)
    {H C1 C2 : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U) (H :: C1 :: C2 :: D0)) (hH : H.length = 2 * i + 5)
    (hC1 : C1.length = 2 * i + 4) (hC2 : C2.length = 2 * i + 4)
    (hM : D0.map List.length = M) :
    ∃ (F' : Finset (Sym2 (U ⊕ Fin 3))) (cs : List (List (U ⊕ Fin 3))), IsOneFactor F' ∧
      IsDecomp (completeEdges (U ⊕ Fin 3) \ F') cs ∧
      cs.map List.length = (2 * i + 8) :: 4 :: (M ++ List.replicate (3 * i + 5) 3) := by
  have hHc : IsCycleList H := hD.isCycle _ (List.mem_cons_self ..)
  have hC1c : IsCycleList C1 := hD.isCycle _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hC2c : IsCycleList C2 :=
    hD.isCycle _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨w, hwC1, hallC1⟩ := exists_miss (isCycleList_iff.1 hC1c).1 (by rw [hC1, hU])
  obtain ⟨x, hxC2, hallC2⟩ := exists_miss (isCycleList_iff.1 hC2c).1 (by rw [hC2, hU])
  have hHall := mem_of_length_eq_card (isCycleList_iff.1 hHc).1 (by rw [hH, hU])
  obtain ⟨k, y, t, hr⟩ := exists_rotate_start (hHall x) (by omega)
  obtain ⟨hrnd, hrmem, hrE, hrlen⟩ := rot_facts hr (isCycleList_iff.1 hHc).1
  rw [hH] at hrlen
  have htl : t.length = 2 * i + 3 := by simp only [List.length_cons] at hrlen; omega
  have hnd := hrnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, -⟩, -, -⟩ := hnd
  obtain ⟨A1, B1, hA1, hB1, hAB1, -, -⟩ :=
    cycle_split (isCycleList_iff.1 hC1c).1 (by rw [hC1]; omega)
  obtain ⟨A2, B2, hA2, hB2, hAB2, -, -⟩ :=
    cycle_split (isCycleList_iff.1 hC2c).1 (by rw [hC2]; omega)
  have hyC2 : y ∈ C2 := hallC2 y (Ne.symm hxy)
  obtain ⟨z, hyz⟩ := hB2.mate hyC2
  have hzC2 : z ∈ C2 := hB2.right hyz
  have hzx : z ≠ x := by rintro rfl; exact hxC2 hzC2
  have hzy : z ≠ y := (hB2.ne hyz).symm
  -- the new 1-factor `I + ∞₁w + ∞₂∞₃`
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (U ⊕ Fin 3)),
      F' = ({s(Sum.inl w, Sum.inr 0)} ∪ {s(Sum.inr 1, Sum.inr 2)}) ∪
        A1.image (Sym2.map Sum.inl) := ⟨_, rfl⟩
  have hF'1 : IsOneFactor F' := by
    rw [hF']
    refine (((isMatchOn_single (a := (Sum.inl w : U ⊕ Fin 3)) (b := Sum.inr 0) (by simp)).union
      (isMatchOn_single (a := (Sum.inr 1 : U ⊕ Fin 3)) (b := Sum.inr 2) (by simp)) ?_).union
      (hA1.image Sum.inl_injective) ?_).isOneFactor ?_
    · rintro p (rfl | rfl) (h | h) <;> simp at h
    · rintro p ((rfl | rfl) | (rfl | rfl)) ⟨u, hu, hup⟩
      · have h := Sum.inl_injective hup
        subst h
        exact hwC1 hu
      all_goals simp at hup
    · rintro (u | a)
      · by_cases huw : u = w
        · left; left; left; rw [huw]
        · right; exact ⟨u, hallC1 u huw, rfl⟩
      · left
        rcases fin3_cases a with rfl | rfl | rfl
        · left; right; rfl
        · right; left; rfl
        · right; right; rfl
  -- the new cycles
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 U), R = B2.erase s(y, z) := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Fin 3),
      H' = (y :: (t ++ [x])).map Sum.inl ++ [Sum.inr 1, Sum.inr 0, Sum.inr 2] := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List (U ⊕ Fin 3),
      Q = [Sum.inr 2, Sum.inl x, Sum.inl y, Sum.inl z] := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Fin 3)),
      cs = H' :: Q :: (D0.map (List.map Sum.inl) ++
        (tris (0 : Fin 3) B1 ++ (tris (1 : Fin 3) A2 ++ tris (2 : Fin 3) R))) := ⟨_, rfl⟩
  have edge : ∀ c ∈ cs, ∀ e ∈ cycleEdges c, e ∈ edgesOf cs :=
    fun c hc e he => mem_edgesOf.2 ⟨c, hc, he⟩
  have hH'm : H' ∈ cs := by rw [hcs]; exact List.mem_cons_self ..
  have hQm : Q ∈ cs := by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hD0m : ∀ c ∈ D0, c.map Sum.inl ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)))
  have hTm : ∀ c ∈ tris (0 : Fin 3) B1 ++ (tris (1 : Fin 3) A2 ++ tris (2 : Fin 3) R),
      c ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  have htm0 : ∀ e ∈ edgesOf (tris (0 : Fin 3) B1), e ∈ edgesOf cs := fun e he => by
    obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
    exact edge c (hTm c (List.mem_append_left _ hc)) e he
  have htm1 : ∀ e ∈ edgesOf (tris (1 : Fin 3) A2), e ∈ edgesOf cs := fun e he => by
    obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
    exact edge c (hTm c (List.mem_append_right _ (List.mem_append_left _ hc))) e he
  have htm2 : ∀ e ∈ edgesOf (tris (2 : Fin 3) R), e ∈ edgesOf cs := fun e he => by
    obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
    exact edge c (hTm c (List.mem_append_right _ (List.mem_append_right _ hc))) e he
  have hH'e : cycleEdges H' = (pe (y :: (t ++ [x]))).map (Sym2.map Sum.inl) ++
      [s(Sum.inl x, Sum.inr 1), s(Sum.inr 1, Sum.inr 0), s(Sum.inr 0, Sum.inr 2),
        s(Sum.inr 2, Sum.inl y)] := by
    rw [hH', cycleEdges_splice]; rfl
  have hQe : cycleEdges Q = [s(Sum.inr 2, Sum.inl x), s(Sum.inl x, Sum.inl y),
      s(Sum.inl y, Sum.inl z), s(Sum.inl z, Sum.inr 2)] := by
    rw [hQ, cycleEdges_four]
  -- cycles
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with h | h | ⟨c0, hc0, rfl⟩ | hc | hc | hc
    · rw [h, hH']
      refine isCycle_splice hrnd (by simp) (by simp) ?_
      intro u hu
      simp at hu
    · rw [h, hQ]
      exact isCycleList_iff.2 ⟨by simp [hxy, Ne.symm hzx, Ne.symm hzy], by simp⟩
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hc0)))).map Sum.inl_injective
    · exact tris_isCycle _ (fun e he => (hB1.1 e he).1) c hc
    · exact tris_isCycle _ (fun e he => (hA2.1 e he).1) c hc
    · have hRsub : ∀ e ∈ R, e ∈ B2 := fun e he => by
        rw [hR] at he; exact Finset.mem_of_mem_erase he
      exact tris_isCycle _ (fun e he => (hB2.1 e (hRsub e he)).1) c hc
  -- edges at `∞₁, ∞₂, ∞₃` (other than `∞₁w ∈ F'`)
  have hspoke : ∀ (u : U) (a : Fin 3), s(Sum.inl u, Sum.inr a) ∉ F' →
      s(Sum.inl u, Sum.inr a) ∈ edgesOf cs := by
    intro u a ha
    rcases fin3_cases a with rfl | rfl | rfl
    · have huw : u ≠ w := by
        rintro rfl
        exact ha (by rw [hF']; simp)
      obtain ⟨u', hu'⟩ := hB1.mate (hallC1 u huw)
      exact htm0 _ (tris_spoke _ hu' (Sym2.mem_mk_left u u'))
    · by_cases hux : u = x
      · rw [hux]; exact edge H' hH'm _ (by rw [hH'e]; simp)
      obtain ⟨u', hu'⟩ := hA2.mate (hallC2 u hux)
      exact htm1 _ (tris_spoke _ hu' (Sym2.mem_mk_left u u'))
    · by_cases huy : u = y
      · rw [huy]; exact edge H' hH'm _ (by rw [hH'e]; simp)
      by_cases hux : u = x
      · rw [hux]; exact edge Q hQm _ (by rw [hQe]; simp)
      by_cases huz : u = z
      · rw [huz]; exact edge Q hQm _ (by rw [hQe]; simp)
      obtain ⟨u', hu'⟩ := hB2.mate (hallC2 u hux)
      have hR' : s(u, u') ∈ R := by
        rw [hR]; exact Finset.mem_erase.2 ⟨edge_ne_of huy huz, hu'⟩
      exact htm2 _ (tris_spoke _ hR' (Sym2.mem_mk_left u u'))
  -- every edge off `F'` is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Fin 3) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | a <;> rcases q with u' | b
      · have huv : u ≠ u' := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have hmap : (s(Sum.inl u, Sum.inl u') : Sym2 (U ⊕ Fin 3)) =
            Sym2.map Sum.inl s(u, u') := rfl
        have hnA : s(u, u') ∉ A1 := fun h => hnF (by
          rw [hF', hmap]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
        have h1 : s(u, u') ∈ edgesOf (H :: C1 :: C2 :: D0) :=
          hD.cover _ (mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)))
        rw [edgesOf_cons, edgesOf_cons, edgesOf_cons, List.mem_append, List.mem_append,
          List.mem_append] at h1
        rcases h1 with h1 | h1 | h1 | h1
        · have h1' := hrE.mem_iff.2 h1
          rw [cycleEdges_xy, List.mem_cons] at h1'
          rcases h1' with h1' | h1'
          · exact edge Q hQm _ (by rw [hQe, hmap, h1']; simp [Sym2.map_mk])
          · refine edge H' hH'm _ ?_
            rw [hH'e, hmap]
            exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1', rfl⟩)
        · rcases hAB1 _ h1 with h2 | h2
          · exact absurd h2 hnA
          · exact htm0 _ (by rw [hmap]; exact tris_edge _ h2)
        · rcases hAB2 _ h1 with h2 | h2
          · exact htm1 _ (by rw [hmap]; exact tris_edge _ h2)
          · by_cases h3 : s(u, u') = s(y, z)
            · exact edge Q hQm _ (by rw [hQe, hmap, h3]; simp [Sym2.map_mk])
            · have hR' : s(u, u') ∈ R := by rw [hR]; exact Finset.mem_erase.2 ⟨h3, h2⟩
              exact htm2 _ (by rw [hmap]; exact tris_edge _ hR')
        · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
          refine edge _ (hD0m c0 hc0) _ ?_
          rw [cycleEdges_map, hmap]
          exact List.mem_map.2 ⟨_, he0, rfl⟩
      · exact hspoke u b hnF
      · rw [Sym2.eq_swap] at hnF ⊢
        exact hspoke u' a hnF
      · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
        all_goals first
          | exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
          | (refine edge H' hH'm _ ?_; rw [hH'e]; simp; done)
          | (exfalso; apply hnF; rw [hF']; simp; done)
  -- lengths
  have hB1c := hB1.card_list (isCycleList_iff.1 hC1c).1
  have hA2c := hA2.card_list (isCycleList_iff.1 hC2c).1
  have hB2c := hB2.card_list (isCycleList_iff.1 hC2c).1
  rw [hC1] at hB1c
  rw [hC2] at hA2c hB2c
  have hRc : R.card = i + 1 := by
    rw [hR, Finset.card_erase_of_mem hyz]
    omega
  have hB1c' : B1.card = i + 2 := by omega
  have hA2c' : A2.card = i + 2 := by omega
  have hH'len : H'.length = 2 * i + 8 := by
    rw [hH']
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hrep : List.replicate (i + 2) 3 ++ (List.replicate (i + 2) 3 ++ List.replicate (i + 1) 3)
      = List.replicate (3 * i + 5) 3 := by
    simp only [List.replicate_append_replicate]
    congr 1
    omega
  have hlens : cs.map List.length = (2 * i + 8) :: 4 :: (M ++ List.replicate (3 * i + 5) 3) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_append, List.map_append, List.map_append,
      map_length_map, hM, tris_lengths, tris_lengths, tris_lengths, hB1c', hA2c', hRc, hrep,
      hH'len, hQ]
    rfl
  have hF'c := card_oneFactor_mul_two hF'1
  rw [Fintype.card_sum, Fintype.card_fin, hU] at hF'c
  have hcW := card_sdiff_add (F := F') hF'1.1
  rw [Fintype.card_sum, Fintype.card_fin, hU,
    choose_two_eq (m := 2 * i + 5 + 3) (k := 2 * i * i + 15 * i + 28)
      (by rw [show 2 * i + 5 + 3 - 1 = 2 * i + 7 by omega]; ring)] at hcW
  have hDsum := hD.sum_length
  rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
    hM, hH, hC1, hC2, card_completeEdges, hU,
    choose_two_eq (m := 2 * i + 5) (k := 2 * i * i + 9 * i + 10)
      (by rw [show 2 * i + 5 - 1 = 2 * i + 4 by omega]; ring)] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Fin 3) \ F').card := by
    rw [hlens]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨F', cs, hF'1, isDecomp_of_cover hcyc hcov hsum, hlens⟩

end Steps

/-! ## The lemmas as V states them -/

/-- **V Lemma 31** (`nEvenOneHamMany3sAtLeastOne4`). If `n` is even, Theorem 1 holds below `n`,
and `(M, 3^{(3n-14)/2}, 4, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(3n-14)/2}, 4, n)`-decomposition. (V assumes `n ≥ 16` by Lemma 2; `n ≥ 8` suffices.) -/
theorem nEvenOneHamMany3sAtLeastOne4 {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h8 : 8 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((3 * n - 14) / 2) 3 ++ [4, n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((3 * n - 14) / 2) 3 ++ [4, n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 8 := ⟨(n - 8) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show (3 * (2 * i + 8) - 14) / 2 = 3 * i + 5 by omega] at hA ⊢
  -- V: "it follows from (5) in the definition of ancestor lists that any cycle length in M is at
  -- most n - 3"
  have hMle : ∀ m ∈ M, 3 ≤ m ∧ m ≤ 2 * i + 5 := by
    intro m hm
    have hL : ∀ a ∈ M, a ∈ M ++ List.replicate (3 * i + 5) 3 ++ [4, 2 * i + 8] := fun a ha =>
      List.mem_append_left _ (List.mem_append_left _ ha)
    have hb := hA.1.1 m (hL m hm)
    refine ⟨hb.1, ?_⟩
    have hne : m ≠ 2 * i + 8 := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
    have h4 : 0 < nu 4 (M ++ List.replicate (3 * i + 5) 3 ++ [4, 2 * i + 8]) :=
      List.count_pos_iff.2 (List.mem_append_right _ (by simp))
    by_contra hc
    have hpos : 0 < nu m (M ++ List.replicate (3 * i + 5) 3 ++ [4, 2 * i + 8]) :=
      List.count_pos_iff.2 (hL m hm)
    have h1 : 1 ≤ nu (2 * i + 8 - 2) (M ++ List.replicate (3 * i + 5) 3 ++ [4, 2 * i + 8]) +
        nu (2 * i + 8 - 1) (M ++ List.replicate (3 * i + 5) 3 ++ [4, 2 * i + 8]) := by
      rcases (show m = 2 * i + 8 - 2 ∨ m = 2 * i + 8 - 1 by omega) with h | h <;>
        (rw [h] at hpos; omega)
    have := (hA.2.2.2.2.2.1 h1).1
    omega
  have hsum := hA.1.2
  rw [show (2 * i + 8 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 5) ((2 * i + 5) :: (2 * i + 4) :: (2 * i + 4) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | hm
      · omega
      · omega
      · omega
      · exact hMle m hm
    · rw [List.sum_cons, List.sum_cons, List.sum_cons,
        show (2 * i + 5 - 1) / 2 = i + 2 by omega]
      nlinarith
  obtain ⟨cs, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 5)) (by omega) (Fintype.card_fin _) hadm).odd
      (by rw [Fintype.card_fin]; exact ⟨i + 2, by ring⟩)
  rcases cs with _ | ⟨H, _ | ⟨C1, _ | ⟨C2, D0⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hC1len, hC2len, hD0⟩ := hlen
  obtain ⟨F', cs', hF', hD', hlen'⟩ :=
    even4_step (Fintype.card_fin _) hD hHlen hC1len hC2len hD0
  have hW : Fintype.card (Fin (2 * i + 5) ⊕ Fin 3) = 2 * i + 8 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact ((MDecomp.of_even (by rw [hW]; exact ⟨i + 4, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm (perm_two _ _ _)

/-- **V Lemma 32** (`nEvenOneHamMany3sAtLeastOne5`). If `n` is even, Theorem 1 holds below `n`,
and `(M, 3^{(n-6)/2}, 5, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(n-6)/2}, 5, n)`-decomposition. (V assumes `n ≥ 16` by Lemma 2; `n ≥ 8` suffices.) -/
theorem nEvenOneHamMany3sAtLeastOne5 {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h8 : 8 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((n - 6) / 2) 3 ++ [5, n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 6) / 2) 3 ++ [5, n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 8 := ⟨(n - 8) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show (2 * i + 8 - 6) / 2 = i + 1 by omega] at hA ⊢
  have hMle := entries_lt hA.1
    (fun m hm => List.mem_append_left _ (List.mem_append_left _ hm)) hM
  have hsum := hA.1.2
  rw [show (2 * i + 8 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 7) ((2 * i + 7) :: (2 * i + 6) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · omega
      · omega
      · have := hMle m hm; omega
    · rw [List.sum_cons, List.sum_cons, show (2 * i + 7 - 1) / 2 = i + 3 by omega]
      nlinarith
  obtain ⟨cs, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 7)) (by omega) (Fintype.card_fin _) hadm).odd
      (by rw [Fintype.card_fin]; exact ⟨i + 3, by ring⟩)
  rcases cs with _ | ⟨H, _ | ⟨C, D0⟩⟩
  · simp at hlen
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hClen, hD0⟩ := hlen
  obtain ⟨F', cs', hF', hD', hlen'⟩ := even5_step (Fintype.card_fin _) hD hHlen hClen hD0
  have hW : Fintype.card (Fin (2 * i + 7) ⊕ Unit) = 2 * i + 8 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  exact ((MDecomp.of_even (by rw [hW]; exact ⟨i + 4, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm (perm_two _ _ _)

end Alspach.O345
