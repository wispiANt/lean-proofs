module

public import Alspach.O345Lib

@[expose] public section

/-!
# V Lemmas 29 and 30: `n` odd, many 3-cycles, one Hamilton cycle, a 4- or 5-cycle

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemma 29 (`nOddOneHamMany3sAtLeastOne4`) and
Lemma 30 (`nOddOneHamMany3sAtLeastOne5`). Vertices `U ⊕ Unit`, `|U| = n - 1`, `∞ = inr ()`.
The inductive hypothesis gives a decomposition `{I} ∪ D` of `K_U` (`I` a 1-factor).

* Lemma 29: `D ∋ H`, an `(n-2)`-cycle; `w ∉ H`, `x` its `I`-mate, `y` next to `x` on `H`, `z` the
  `I`-mate of `y`. New: `H' = (H - xy) ∪ [x, w, ∞, y]`, the 4-cycle `(∞, x, y, z)` and the
  3-cycles `(∞, a, b)` for `ab ∈ I - {wx, yz}`.
* Lemma 30: `D ∋ H`, an `(n-1)`-cycle `(x, y, ...)`; `w`, `z` the `I`-mates of `x`, `y`. New:
  `H' = (H - xy) ∪ [x, ∞, y]`, the 5-cycle `(∞, w, x, y, z)` and the 3-cycles over
  `I - {wx, yz}`.

Proof method as in `O4`: every edge of `K_{U ⊕ Unit}` lies on a new cycle and the lengths sum to
`|K_{U ⊕ Unit}|` (`isDecomp_of_cover`). V assumes `n ≥ 15` (Lemma 2); `n ≥ 7` suffices here.
-/

namespace Alspach.O345

open Finset Alspach.O4

section Steps

variable {U : Type*} [DecidableEq U] [Fintype U]

/-- V Lemma 29, the construction (`n = 2i + 7`, `|U| = n - 1`, `H` an `(n-2)`-cycle). -/
theorem odd4_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 6)
    {F : Finset (Sym2 U)} (hF : IsOneFactor F) {H : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U \ F) (H :: D0)) (hH : H.length = 2 * i + 5)
    (hM : D0.map List.length = M) :
    ∃ cs : List (List (U ⊕ Unit)), IsDecomp (completeEdges (U ⊕ Unit)) cs ∧
      cs.map List.length = (2 * i + 7) :: 4 :: (M ++ List.replicate (i + 1) 3) := by
  have hFm := oneFactor_isMatchOn hF
  have hHc : IsCycleList H := hD.isCycle _ (List.mem_cons_self ..)
  have hHF : ∀ e ∈ cycleEdges H, e ∉ F := fun e he =>
    (Finset.mem_sdiff.1 (hD.subset e (by rw [edgesOf_cons]; exact List.mem_append_left _ he))).2
  obtain ⟨w, hwH, hall⟩ := exists_miss (isCycleList_iff.1 hHc).1 (by rw [hH, hU])
  obtain ⟨x, hwx⟩ := hFm.mate (v := w) trivial
  have hxw : x ≠ w := (hFm.ne hwx).symm
  obtain ⟨k, y, t, hr⟩ := exists_rotate_start (hall x hxw) (by omega)
  obtain ⟨hrnd, hrmem, hrE, hrlen⟩ := rot_facts hr (isCycleList_iff.1 hHc).1
  rw [hH] at hrlen
  have htl : t.length = 2 * i + 3 := by simp only [List.length_cons] at hrlen; omega
  have hwr0 : w ∉ x :: y :: t := fun h => hwH ((hrmem w).2 h)
  have hxyH : s(x, y) ∈ cycleEdges H :=
    hrE.mem_iff.1 (by rw [cycleEdges_xy]; exact List.mem_cons_self ..)
  obtain ⟨z, hyz⟩ := hFm.mate (v := y) trivial
  have hnd := hrnd
  have hwr := hwr0
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hwr
  obtain ⟨⟨hxy, hxt⟩, hyt, ht⟩ := hnd
  obtain ⟨hwx', hwy, hwt⟩ := hwr
  have hzy : z ≠ y := (hFm.ne hyz).symm
  have hzx : z ≠ x := by
    rintro rfl
    exact hHF _ hxyH (by rw [Sym2.eq_swap]; exact hyz)
  have hzw : z ≠ w := by
    rintro rfl
    exact hxy (hFm.eq_of_common (by rw [Sym2.eq_swap]; exact hwx) hyz)
  have he12 : s(w, x) ≠ s(y, z) := edge_ne_of hwy (Ne.symm hzw)
  -- the new cycles
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 U), R = (F.erase s(w, x)).erase s(y, z) := ⟨_, rfl⟩
  have hRsub : ∀ e ∈ R, e ∈ F := fun e he => by
    rw [hR] at he; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have hRmem : ∀ e ∈ F, e ≠ s(w, x) → e ≠ s(y, z) → e ∈ R := fun e he h1 h2 => by
    rw [hR]; exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, he⟩⟩
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Unit),
      H' = (y :: (t ++ [x])).map Sum.inl ++ [Sum.inl w, Sum.inr ()] := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List (U ⊕ Unit),
      Q = [Sum.inr (), Sum.inl x, Sum.inl y, Sum.inl z] := ⟨_, rfl⟩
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
  have hH'e : cycleEdges H' = (pe (y :: (t ++ [x]))).map (Sym2.map Sum.inl) ++
      [s(Sum.inl x, Sum.inl w), s(Sum.inl w, Sum.inr ()), s(Sum.inr (), Sum.inl y)] := by
    rw [hH', cycleEdges_splice]; rfl
  have hQe : cycleEdges Q = [s(Sum.inr (), Sum.inl x), s(Sum.inl x, Sum.inl y),
      s(Sum.inl y, Sum.inl z), s(Sum.inl z, Sum.inr ())] := by
    rw [hQ, cycleEdges_four]
  -- cycles
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with h | h | ⟨c0, hc0, rfl⟩ | hc
    · rw [h, hH']
      refine isCycle_splice hrnd (by simp) (by simp) ?_
      intro u hu
      have hu' : u = w := by simpa using hu
      rw [hu']; exact hwr0
    · rw [h, hQ]
      exact isCycleList_iff.2 ⟨by simp [hxy, Ne.symm hzx, Ne.symm hzy], by simp⟩
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map Sum.inl_injective
    · exact tris_isCycle () (fun e he => hF.1 e (hRsub e he)) c hc
  -- edges at ∞
  have hspoke : ∀ u : U, s(Sum.inl u, Sum.inr ()) ∈ edgesOf cs := by
    intro u
    by_cases huw : u = w
    · rw [huw]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huy : u = y
    · rw [huy]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases hux : u = x
    · rw [hux]; exact edge Q hQm _ (by rw [hQe]; simp)
    by_cases huz : u = z
    · rw [huz]; exact edge Q hQm _ (by rw [hQe]; simp)
    obtain ⟨u', hu'⟩ := hFm.mate (v := u) trivial
    exact htm _ (tris_spoke () (hRmem _ hu' (edge_ne_of huw hux) (edge_ne_of huy huz))
      (Sym2.mem_mk_left u u'))
  -- every edge is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Unit), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | ⟨⟩ <;> rcases q with v | ⟨⟩
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        have hmap : (s(Sum.inl u, Sum.inl v) : Sym2 (U ⊕ Unit)) = Sym2.map Sum.inl s(u, v) :=
          rfl
        by_cases hF0 : s(u, v) ∈ F
        · by_cases h1 : s(u, v) = s(w, x)
          · exact edge H' hH'm _ (by rw [hH'e, hmap, h1]; simp [Sym2.map_mk])
          by_cases h2 : s(u, v) = s(y, z)
          · exact edge Q hQm _ (by rw [hQe, hmap, h2]; simp [Sym2.map_mk])
          exact htm _ (by rw [hmap]; exact tris_edge () (hRmem _ hF0 h1 h2))
        · have h1 : s(u, v) ∈ edgesOf (H :: D0) :=
            hD.cover _ (Finset.mem_sdiff.2
              ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hF0⟩)
          rw [edgesOf_cons, List.mem_append] at h1
          rcases h1 with h1 | h1
          · have h1' := hrE.mem_iff.2 h1
            rw [cycleEdges_xy, List.mem_cons] at h1'
            rcases h1' with h1' | h1'
            · exact edge Q hQm _ (by rw [hQe, hmap, h1']; simp [Sym2.map_mk])
            · refine edge H' hH'm _ ?_
              rw [hH'e, hmap]
              exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1', rfl⟩)
          · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
            refine edge _ (hD0m c0 hc0) _ ?_
            rw [cycleEdges_map, hmap]
            exact List.mem_map.2 ⟨_, he0, rfl⟩
      · exact hspoke u
      · rw [Sym2.eq_swap]; exact hspoke v
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
  -- lengths
  have hFc := card_oneFactor_mul_two hF
  rw [hU] at hFc
  have hRc : R.card = i + 1 := by
    rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨he12.symm, hyz⟩),
      Finset.card_erase_of_mem hwx]
    omega
  have hH'len : H'.length = 2 * i + 7 := by
    rw [hH']
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hlens : cs.map List.length = (2 * i + 7) :: 4 :: (M ++ List.replicate (i + 1) 3) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_append, map_length_map, hM, tris_lengths,
      hRc, hH'len, hQ]
    rfl
  have hcU := card_sdiff_add (F := F) hF.1
  rw [hU, choose_two_eq (m := 2 * i + 6) (k := 2 * i * i + 11 * i + 15)
    (by rw [show 2 * i + 6 - 1 = 2 * i + 5 by omega]; ring)] at hcU
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM, hH] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Unit)).card := by
    rw [hlens, card_completeEdges, Fintype.card_sum, Fintype.card_unit, hU,
      choose_two_eq (m := 2 * i + 6 + 1) (k := 2 * i * i + 13 * i + 21)
        (by rw [show 2 * i + 6 + 1 - 1 = 2 * i + 6 by omega]; ring)]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨cs, isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-- V Lemma 30, the construction (`n = 2i + 7`, `|U| = n - 1`, `H` an `(n-1)`-cycle). -/
theorem odd5_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 6)
    {F : Finset (Sym2 U)} (hF : IsOneFactor F) {H : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U \ F) (H :: D0)) (hH : H.length = 2 * i + 6)
    (hM : D0.map List.length = M) :
    ∃ cs : List (List (U ⊕ Unit)), IsDecomp (completeEdges (U ⊕ Unit)) cs ∧
      cs.map List.length = (2 * i + 7) :: 5 :: (M ++ List.replicate (i + 1) 3) := by
  have hFm := oneFactor_isMatchOn hF
  have hHc : IsCycleList H := hD.isCycle _ (List.mem_cons_self ..)
  have hHF : ∀ e ∈ cycleEdges H, e ∉ F := fun e he =>
    (Finset.mem_sdiff.1 (hD.subset e (by rw [edgesOf_cons]; exact List.mem_append_left _ he))).2
  obtain ⟨x, y, t, rfl⟩ : ∃ x y t, H = x :: y :: t := by
    rcases H with _ | ⟨x, _ | ⟨y, t⟩⟩
    · rw [List.length_nil] at hH; omega
    · rw [List.length_singleton] at hH; omega
    · exact ⟨x, y, t, rfl⟩
  have htl : t.length = 2 * i + 4 := by simp only [List.length_cons] at hH; omega
  have hrnd := (isCycleList_iff.1 hHc).1
  have hxyH : s(x, y) ∈ cycleEdges (x :: y :: t) := by
    rw [cycleEdges_xy]; exact List.mem_cons_self ..
  obtain ⟨w, hxw⟩ := hFm.mate (v := x) trivial
  obtain ⟨z, hyz⟩ := hFm.mate (v := y) trivial
  have hnd := hrnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, hxt⟩, hyt, ht⟩ := hnd
  have hwx : w ≠ x := (hFm.ne hxw).symm
  have hzy : z ≠ y := (hFm.ne hyz).symm
  have hwy : w ≠ y := by
    rintro rfl
    exact hHF _ hxyH hxw
  have hzx : z ≠ x := by
    rintro rfl
    exact hHF _ hxyH (by rw [Sym2.eq_swap]; exact hyz)
  have hwz : w ≠ z := by
    rintro rfl
    exact hxy (hFm.eq_of_common hxw hyz)
  have he12 : s(x, w) ≠ s(y, z) := edge_ne_of hxy (Ne.symm hzx)
  -- the new cycles
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 U), R = (F.erase s(x, w)).erase s(y, z) := ⟨_, rfl⟩
  have hRsub : ∀ e ∈ R, e ∈ F := fun e he => by
    rw [hR] at he; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have hRmem : ∀ e ∈ F, e ≠ s(x, w) → e ≠ s(y, z) → e ∈ R := fun e he h1 h2 => by
    rw [hR]; exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, he⟩⟩
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Unit),
      H' = (y :: (t ++ [x])).map Sum.inl ++ [Sum.inr ()] := ⟨_, rfl⟩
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
  have hH'e : cycleEdges H' = (pe (y :: (t ++ [x]))).map (Sym2.map Sum.inl) ++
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
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map Sum.inl_injective
    · exact tris_isCycle () (fun e he => hF.1 e (hRsub e he)) c hc
  -- edges at ∞
  have hspoke : ∀ u : U, s(Sum.inl u, Sum.inr ()) ∈ edgesOf cs := by
    intro u
    by_cases hux : u = x
    · rw [hux]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huy : u = y
    · rw [huy]; exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huw : u = w
    · rw [huw]; exact edge Q hQm _ (by rw [hQe]; simp)
    by_cases huz : u = z
    · rw [huz]; exact edge Q hQm _ (by rw [hQe]; simp)
    obtain ⟨u', hu'⟩ := hFm.mate (v := u) trivial
    exact htm _ (tris_spoke () (hRmem _ hu' (edge_ne_of hux huw) (edge_ne_of huy huz))
      (Sym2.mem_mk_left u u'))
  -- every edge is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Unit), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | ⟨⟩ <;> rcases q with v | ⟨⟩
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        have hmap : (s(Sum.inl u, Sum.inl v) : Sym2 (U ⊕ Unit)) = Sym2.map Sum.inl s(u, v) :=
          rfl
        by_cases hF0 : s(u, v) ∈ F
        · by_cases h1 : s(u, v) = s(x, w)
          · exact edge Q hQm _ (by rw [hQe, hmap, h1]; simp [Sym2.map_mk])
          by_cases h2 : s(u, v) = s(y, z)
          · exact edge Q hQm _ (by rw [hQe, hmap, h2]; simp [Sym2.map_mk])
          exact htm _ (by rw [hmap]; exact tris_edge () (hRmem _ hF0 h1 h2))
        · have h1 : s(u, v) ∈ edgesOf ((x :: y :: t) :: D0) :=
            hD.cover _ (Finset.mem_sdiff.2
              ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hF0⟩)
          rw [edgesOf_cons, List.mem_append] at h1
          rcases h1 with h1 | h1
          · rw [cycleEdges_xy, List.mem_cons] at h1
            rcases h1 with h1 | h1
            · exact edge Q hQm _ (by rw [hQe, hmap, h1]; simp [Sym2.map_mk])
            · refine edge H' hH'm _ ?_
              rw [hH'e, hmap]
              exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩)
          · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
            refine edge _ (hD0m c0 hc0) _ ?_
            rw [cycleEdges_map, hmap]
            exact List.mem_map.2 ⟨_, he0, rfl⟩
      · exact hspoke u
      · rw [Sym2.eq_swap]; exact hspoke v
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
  -- lengths
  have hFc := card_oneFactor_mul_two hF
  rw [hU] at hFc
  have hRc : R.card = i + 1 := by
    rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨he12.symm, hyz⟩),
      Finset.card_erase_of_mem hxw]
    omega
  have hH'len : H'.length = 2 * i + 7 := by
    rw [hH']
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hlens : cs.map List.length = (2 * i + 7) :: 5 :: (M ++ List.replicate (i + 1) 3) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_append, map_length_map, hM, tris_lengths,
      hRc, hH'len, hQ]
    rfl
  have hcU := card_sdiff_add (F := F) hF.1
  rw [hU, choose_two_eq (m := 2 * i + 6) (k := 2 * i * i + 11 * i + 15)
    (by rw [show 2 * i + 6 - 1 = 2 * i + 5 by omega]; ring)] at hcU
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM, hH] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Unit)).card := by
    rw [hlens, card_completeEdges, Fintype.card_sum, Fintype.card_unit, hU,
      choose_two_eq (m := 2 * i + 6 + 1) (k := 2 * i * i + 13 * i + 21)
        (by rw [show 2 * i + 6 + 1 - 1 = 2 * i + 6 by omega]; ring)]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨cs, isDecomp_of_cover hcyc hcov hsum, hlens⟩

end Steps

/-! ## The lemmas as V states them -/

/-- **V Lemma 29** (`nOddOneHamMany3sAtLeastOne4`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 3^{(n-5)/2}, 4, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(n-5)/2}, 4, n)`-decomposition. (V assumes `n ≥ 15` by Lemma 2; `n ≥ 7` suffices.) -/
theorem nOddOneHamMany3sAtLeastOne4 {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h7 : 7 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((n - 5) / 2) 3 ++ [4, n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 5) / 2) 3 ++ [4, n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 7 := ⟨(n - 7) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * i + 7 - 5) / 2 = i + 1 by omega] at hA ⊢
  have hMle := entries_lt hA.1
    (fun m hm => List.mem_append_left _ (List.mem_append_left _ hm)) hM
  have hsum := hA.1.2
  rw [show (2 * i + 7 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 6) ((2 * i + 5) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · have := hMle m hm; omega
    · rw [List.sum_cons, show (2 * i + 6 - 1) / 2 = i + 2 by omega]
      nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 6)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨i + 3, by ring⟩)
  rcases cs with _ | ⟨H, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hD0⟩ := hlen
  obtain ⟨cs', hD', hlen'⟩ := odd4_step (Fintype.card_fin _) hF hD hHlen hD0
  have hW : Fintype.card (Fin (2 * i + 6) ⊕ Unit) = 2 * i + 7 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  exact ((MDecomp.of_odd (by rw [hW]; exact ⟨i + 3, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm (perm_two _ _ _)

/-- **V Lemma 30** (`nOddOneHamMany3sAtLeastOne5`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 3^{(n-5)/2}, 5, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(n-5)/2}, 5, n)`-decomposition. (V assumes `n ≥ 15` by Lemma 2; `n ≥ 7` suffices.) -/
theorem nOddOneHamMany3sAtLeastOne5 {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h7 : 7 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((n - 5) / 2) 3 ++ [5, n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 5) / 2) 3 ++ [5, n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 7 := ⟨(n - 7) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * i + 7 - 5) / 2 = i + 1 by omega] at hA ⊢
  have hMle := entries_lt hA.1
    (fun m hm => List.mem_append_left _ (List.mem_append_left _ hm)) hM
  have hsum := hA.1.2
  rw [show (2 * i + 7 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 6) ((2 * i + 6) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · have := hMle m hm; omega
    · rw [List.sum_cons, show (2 * i + 6 - 1) / 2 = i + 2 by omega]
      nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 6)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨i + 3, by ring⟩)
  rcases cs with _ | ⟨H, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hD0⟩ := hlen
  obtain ⟨cs', hD', hlen'⟩ := odd5_step (Fintype.card_fin _) hF hD hHlen hD0
  have hW : Fintype.card (Fin (2 * i + 6) ⊕ Unit) = 2 * i + 7 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  exact ((MDecomp.of_odd (by rw [hW]; exact ⟨i + 3, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm (perm_two _ _ _)

end Alspach.O345
