module

public import Alspach.EvR31

@[expose] public section

/-!
# Asym Lemmas 2.16, 3.2 and 3.3, `n` even (packings `{F} ∪ P` with a 1-factor `F`)

The odd proofs (AsymRed3233.lean, namespace `A3234`) carried over as in EvR31: even packings,
`evenLeave`, the even 2.14 and the even 3.1 machinery (`fromXE`). List helpers of `A3234`
(`exists_meet`, `perm2`, `perm3`, `isDecomp_perm`, `chain_two`, ...) are reused as they are.
-/

namespace Alspach

namespace EvR

open Finset EF A31 A3234 EvEnc

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem goal_of_permE {P R : List (List V)} {a b : ℕ}
    (hl : (R.map List.length).Perm (P.map List.length)) (h : GoalE R a b) : GoalE P a b := by
  obtain ⟨F', Q, D₁, D₂, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨Q', hQ', hQ'l⟩ := exists_perm_map List.length (P.map List.length) Q (by rw [h2]; exact hl)
  exact ⟨F', Q', D₁, D₂, h0, isDecomp_perm h1 (hQ'.symm.append_right _), hQ'l, h3, h4⟩

/-- **Asym Lemma 2.16** (`n` even), for `m₁ + m₂ ≤ n + 1`. The leave of the `(M)*`-packing `P` has
`m₁ + m₂` edges, even degrees, a vertex of degree `≥ 4` and `k` non-trivial components;
`3 ≤ m₁ ≤ m₂ ≤ 2 m₁`; `m₁, m₂` both odd or `m₁ + m₂` odd. Then `K_n` has an
`(M, m₁, m₂)*`-decomposition. -/
theorem asym_2_16E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {m₁ m₂ k : ℕ}
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hcard : (evenLeave F P).card = m₁ + m₂)
    (hev : ∀ v, Even (deg (evenLeave F P) v))
    {w : V} (hw : 4 ≤ deg (evenLeave F P) w)
    (hk : NComp (evenLeave F P) k)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : GoalE P m₁ m₂ := by
  have hX : 1 ≤ ex (evenLeave F P) := by
    have := single_le_ex (evenLeave F P) w
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (evenLeave F P).card)
  have hk0 := EF.NComp.pos hk he
  by_cases h11 : ex (evenLeave F P) = 1 ∧ k = 1
  · obtain ⟨hx1, rfl⟩ := h11
    obtain ⟨w', hw', h02⟩ := shape1 hev hx1
    refine even_2_14 hP h1 (by omega) (by omega) (by omega) hcard hw' h02 hk ?_
    intro _ as hch hco
    obtain ⟨a, b, rfl⟩ := chain_two h02 hch
    have hc : (evenLeave F P).card = a + b := by rw [hch.card]; simp
    have ha : a % 2 = 1 := hco.1 a rfl
    have hb : b % 2 = 1 := hco.2 b (by simp)
    rcases hpar with hp | hp
    · exact hp
    · exfalso; omega
  · have h11' : ex (evenLeave F P) = 1 → k ≠ 1 := fun hx hk1 => h11 ⟨hx, hk1⟩
    exact fromXE hP h1 (by omega) h21 hn hcard hev rfl hX hk
      (fun hx => by have := h11' hx; omega) (fun hlt => by omega)

/-- Three edge-disjoint cycles `X`, `Y`, `Z` with `X`, `Y` meeting form the leave of `R`: 2.16. -/
theorem reduce3E {F : Finset (Sym2 V)} {P R : List (List V)} {X Y Z : List V} {m₁ m₂ : ℕ}
    (hF : IsOneFactor F)
    (hD : IsDecomp (completeEdges V \ F) (R ++ [X, Y, Z]))
    (hl : (R.map List.length).Perm (P.map List.length)) (hXY : ∃ a ∈ X, a ∈ Y)
    (hs : X.length + Y.length + Z.length = m₁ + m₂)
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : GoalE P m₁ m₂ := by
  obtain ⟨hR, hcyc, hnd, hL⟩ := even_split_decomp hF hD
  have hX := hcyc X (by simp)
  have hY := hcyc Y (by simp)
  have hZ := hcyc Z (by simp)
  have hcard : (evenLeave F R).card = m₁ + m₂ := by
    rw [hL, card_cycs hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hdeg : ∀ v, deg (evenLeave F R) v = 2 * ((if v ∈ X then 1 else 0) +
      (if v ∈ Y then 1 else 0) + (if v ∈ Z then 1 else 0)) := fun v => by
    rw [hL]; exact deg3 hcyc hnd v
  obtain ⟨a, haX, haY⟩ := hXY
  have hw : 4 ≤ deg (evenLeave F R) a := by
    rw [hdeg a, if_pos haX, if_pos haY]; omega
  have hev : ∀ v, Even (deg (evenLeave F R) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hL3 : evenLeave F R = cyc Z ∪ (cyc X ∪ cyc Y) := by
    rw [hL, cycs3]; ext e; simp only [Finset.mem_union]; tauto
  have hXYc : OneComp (cyc X ∪ cyc Y) := oneComp_union (oneComp_cyc hX) (oneComp_cyc hY)
    (exists_edge_of_mem hX haX) (exists_edge_of_mem hY haY)
  have hk : ∃ k, NComp (evenLeave F R) k := by
    rw [hL3]
    by_cases hZm : ∃ b ∈ Z, b ∈ X ∨ b ∈ Y
    · obtain ⟨b, hbZ, hb⟩ := hZm
      refine ⟨1, EF.ncomp_one (oneComp_union (oneComp_cyc hZ) hXYc (exists_edge_of_mem hZ hbZ) ?_)⟩
      rcases hb with hb | hb
      · obtain ⟨e, he, hbe⟩ := exists_edge_of_mem hX hb
        exact ⟨e, Finset.mem_union_left _ he, hbe⟩
      · obtain ⟨e, he, hbe⟩ := exists_edge_of_mem hY hb
        exact ⟨e, Finset.mem_union_right _ he, hbe⟩
    · push_neg at hZm
      exact ⟨2, ncomp2 hZ hX hY (fun b hb => (hZm b hb).1) (fun b hb => (hZm b hb).2)
        ⟨a, haX, haY⟩⟩
  obtain ⟨k, hk⟩ := hk
  exact goal_of_permE hl (asym_2_16E hR h1 h12 h21 hn hcard hev hw hk hpar)

/-- Rearranging `P ++ S` as `X :: Y :: Z :: R` (with `X, Y, Z` the lengths of `S`), then
`reduce3E`. -/
theorem finish3E {F : Finset (Sym2 V)} {P R S : List (List V)} {X Y Z : List V} {m₁ m₂ : ℕ}
    (hF : IsOneFactor F)
    (hD : IsDecomp (completeEdges V \ F) (P ++ S)) (hp : (P ++ S).Perm (X :: Y :: Z :: R))
    (hS : ([X, Y, Z].map List.length).Perm (S.map List.length)) (hXY : ∃ a ∈ X, a ∈ Y)
    (hs : X.length + Y.length + Z.length = m₁ + m₂)
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : GoalE P m₁ m₂ := by
  have hp' : (P ++ S).Perm (R ++ [X, Y, Z]) :=
    hp.trans (List.perm_append_comm (l₁ := [X, Y, Z]) (l₂ := R))
  have hl : (R.map List.length).Perm (P.map List.length) := by
    have h1 := hp'.map List.length
    rw [List.map_append, List.map_append] at h1
    exact (List.perm_append_right_iff _).1 ((List.Perm.append_left _ hS.symm).trans h1.symm)
  exact reduce3E hF (isDecomp_perm hD hp') hl hXY hs h1 h12 h21 hn hpar

/-- A cycle of a decomposition is a cycle list. -/
theorem nodup_of_memE {F : Finset (Sym2 V)} {T : List (List V)} (hD : IsDecomp (completeEdges V \ F) T) {c : List V}
    (hc : c ∈ T) : c.Nodup := (hD.isCycle c hc).1

/-- **Asym Lemma 3.2** (`n` even, `n ≥ 8`). If `3 ν₃(M) ≥ n - 8` and `K_n` has an
`(M, 3, 3, 3)*`-decomposition `P ++ [A, B, C]` (`M` the lengths of `P`), then it has an
`(M, 4, 5)*`-decomposition `Q ++ [D₁, D₂]`. -/
theorem asym_3_2E {F : Finset (Sym2 V)} {P : List (List V)} {A B C : List V} (hF : IsOneFactor F)
    (hD : IsDecomp (completeEdges V \ F) (P ++ [A, B, C]))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 3)
    (hnu : Fintype.card V ≤ 3 * (P.map List.length).count 3 + 8) (hn : 8 ≤ Fintype.card V) :
    GoalE P 4 5 := by
  set T := P ++ [A, B, C] with hT
  set p : List V → Bool := fun c => decide (c.length = 3) with hpdef
  have hcnt : T.countP p = (P.map List.length).count 3 + 3 := by
    rw [hpdef, countP_eq_count, hT, List.map_append, List.count_append]
    simp [hA, hB, hC]
  set Fs := T.filter p with hFs
  have hFl : ∀ c ∈ Fs, c.length = 3 := fun c hc => by
    simpa [hFs, hpdef] using (List.mem_filter.1 hc).2
  have hsum : Fintype.card V < (Fs.map List.length).sum := by
    rw [sum_map_const hFl, hFs, ← List.countP_eq_length_filter, hcnt]
    omega
  obtain ⟨X, Y, hXY, hmeet⟩ := exists_meet (fun c hc => nodup_of_memE hD
    (List.filter_sublist.subset hc)) hsum
  have hX3 := hFl X (hXY.subset (by simp))
  have hY3 := hFl Y (hXY.subset (by simp))
  obtain ⟨hXT, hYT⟩ := mem_erase_of_sublist (hXY.trans List.filter_sublist)
  have hp2 := perm2 hXT hYT
  have hrest : 0 < ((T.erase X).erase Y).countP p := by
    have := hp2.countP_eq p
    rw [hcnt] at this
    simp [hpdef, hX3, hY3] at this
    rw [hpdef]
    omega
  obtain ⟨Z, hZ, hZ3⟩ := List.countP_pos_iff.1 hrest
  have hZ3' : Z.length = 3 := by simpa [hpdef] using hZ3
  have hS : ([X, Y, Z].map List.length).Perm ([A, B, C].map List.length) := by
    simp [hX3, hY3, hZ3', hA, hB, hC]
  exact finish3E hF hD (perm3 hXT hYT hZ) hS hmeet (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inr (by norm_num))

/-- **Asym Lemma 3.3** (`n` even, `n ≥ 9`). If `3 ν₃(M) ≥ n - 9` and `K_n` has an
`(M, 3, 3, 4)*`-decomposition `P ++ [A, B, C]`, then it has an `(M, 5, 5)*`-decomposition. -/
theorem asym_3_3E {F : Finset (Sym2 V)} {P : List (List V)} {A B C : List V} (hF : IsOneFactor F)
    (hD : IsDecomp (completeEdges V \ F) (P ++ [A, B, C]))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 4)
    (hnu : Fintype.card V ≤ 3 * (P.map List.length).count 3 + 9) (hn : 9 ≤ Fintype.card V) :
    GoalE P 5 5 := by
  set T := P ++ [A, B, C] with hT
  set p : List V → Bool := fun c => decide (c.length = 3) with hpdef
  have hcnt : T.countP p = (P.map List.length).count 3 + 2 := by
    rw [hpdef, countP_eq_count, hT, List.map_append, List.count_append]
    simp [hA, hB, hC]
  have hCT : C ∈ T := by simp [hT]
  set Fs := T.filter p with hFs
  have hFl : ∀ c ∈ Fs, c.length = 3 := fun c hc => by
    simpa [hFs, hpdef] using (List.mem_filter.1 hc).2
  have hsum : Fintype.card V < ((C :: Fs).map List.length).sum := by
    rw [List.map_cons, List.sum_cons, sum_map_const hFl, hFs, ← List.countP_eq_length_filter,
      hcnt, hC]
    omega
  have hnd : ∀ c ∈ C :: Fs, c.Nodup := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact nodup_of_memE hD hCT
    · exact nodup_of_memE hD (List.filter_sublist.subset hc)
  obtain ⟨X, Y, hXY, hmeet⟩ := exists_meet hnd hsum
  have hS : ∀ {X Y Z : List V}, X.length = 3 → Y.length = 3 → Z.length = 4 →
      ([X, Y, Z].map List.length).Perm ([A, B, C].map List.length) := fun h1 h2 h3 => by
    simp [h1, h2, h3, hA, hB, hC]
  have hS' : ∀ {X Y Z : List V}, X.length = 3 → Y.length = 4 → Z.length = 3 →
      ([X, Y, Z].map List.length).Perm ([A, B, C].map List.length) := fun h1 h2 h3 => by
    simp only [List.map_cons, List.map_nil, h1, h2, h3, hA, hB, hC]
    decide
  rcases List.sublist_cons_iff.1 hXY with hXY | ⟨r, hr, hrF⟩
  · -- two 3-cycles meet; `C` is the third cycle
    have hX3 := hFl X (hXY.subset (by simp))
    have hY3 := hFl Y (hXY.subset (by simp))
    obtain ⟨hXT, hYT⟩ := mem_erase_of_sublist (hXY.trans List.filter_sublist)
    have hCr : C ∈ (T.erase X).erase Y := by
      have hCX : C ≠ X := fun h => by rw [h] at hC; omega
      have hCY : C ≠ Y := fun h => by rw [h] at hC; omega
      exact (List.mem_erase_of_ne hCY).2 ((List.mem_erase_of_ne hCX).2 hCT)
    exact finish3E hF hD (perm3 hXT hYT hCr) (hS hX3 hY3 hC) hmeet (by omega) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (Or.inl (by norm_num))
  · -- `C` meets a 3-cycle `Y`
    obtain ⟨hXC, hrY⟩ := List.cons.inj hr
    rw [hXC] at hmeet
    rw [← hrY] at hrF
    have hYF : Y ∈ Fs := hrF.subset (by simp)
    have hY3 := hFl Y hYF
    have hYT : Y ∈ T := List.filter_sublist.subset hYF
    have hCY : C ≠ Y := fun h => by rw [h] at hC; omega
    have hCT' : C ∈ T.erase Y := (List.mem_erase_of_ne hCY).2 hCT
    have hp2 := perm2 hYT hCT'
    have hrest : 0 < ((T.erase Y).erase C).countP p := by
      have := hp2.countP_eq p
      rw [hcnt] at this
      simp [hpdef, hY3, hC] at this
      rw [hpdef]
      omega
    obtain ⟨Z, hZ, hZ3⟩ := List.countP_pos_iff.1 hrest
    have hZ3' : Z.length = 3 := by simpa [hpdef] using hZ3
    obtain ⟨a, haX, haY⟩ := hmeet
    exact finish3E hF hD (perm3 hYT hCT' hZ) (hS' hY3 hC hZ3') ⟨a, haY, haX⟩ (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl (by norm_num))


end EvR

end Alspach
