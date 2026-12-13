module

public import Alspach.AsymRed31

@[expose] public section

/-!
# Asym Lemmas 2.16, 3.2 and 3.3, `n` odd

Bryant-Horsley 2010, p. 1266-1269.

* `asym_2_16`: a packing whose leave has `m₁ + m₂` edges, even degrees and a vertex of degree
  `≥ 4` extends to an `(M, m₁, m₂)*`-decomposition, for `3 ≤ m₁ ≤ m₂ ≤ 2 m₁`,
  `m₁ + m₂ ≤ n + 1`, and (`m₁`, `m₂` both odd, or `m₁ + m₂` odd). This covers Asym's three cases
  `(e, m₁, m₂) ∈ {(8,3,5), (9,4,5), (10,5,5)}`. Asym's proof: repeat 2.15 down to one vertex of
  degree 4, then 2.14. Here it is the 3.1 machinery `A31.fromX` (2.15 steps, 2.11 / 2.14), plus a
  direct 2.14 call when the leave is already a single 2-chain. The bound `e ≤ n + 1` replaces
  Asym's appeal to Balister for `n ≤ 8`: no small-`n` certificates are needed.
* `asym_3_2`: `3 ν₃(M) ≥ n - 8`, `(M, 3, 3, 3)*` gives `(M, 4, 5)*` (for `n ≥ 8`).
* `asym_3_3`: `3 ν₃(M) ≥ n - 9`, `(M, 3, 3, 4)*` gives `(M, 5, 5)*` (for `n ≥ 9`).

`ν₃(M)` is `(P.map List.length).count 3`. These are the lower bounds for the individual reduction
lemmas (2.16 with `e ≤ n + 1`). The ancestor-list reduction is used only for `n ≥ 10`; order 9 is
certified directly.
-/

namespace Alspach

namespace A3234

open Finset EF A31

section Lists

theorem exists_perm_map {α β : Type*} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (m : List β) (Q : List α), (Q.map f).Perm m → ∃ Q' : List α, Q'.Perm Q ∧ Q'.map f = m
  | [], Q, h => ⟨Q, List.Perm.refl _, List.perm_nil.1 h⟩
  | b :: m, Q, h => by
    have hb : b ∈ Q.map f := h.symm.subset List.mem_cons_self
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    have hQ := List.perm_cons_erase hq
    have h2 : (f q :: (Q.erase q).map f).Perm (f q :: m) := (hQ.map f).symm.trans h
    obtain ⟨R, hR, hRm⟩ := exists_perm_map f m (Q.erase q) h2.cons_inv
    exact ⟨q :: R, (hR.cons q).trans hQ.symm, by simp [hRm]⟩

theorem perm3 {α : Type*} [BEq α] [LawfulBEq α] {T : List α} {X Y Z : α} (hX : X ∈ T)
    (hY : Y ∈ T.erase X) (hZ : Z ∈ (T.erase X).erase Y) :
    T.Perm (X :: Y :: Z :: ((T.erase X).erase Y).erase Z) :=
  (List.perm_cons_erase hX).trans
    (((List.perm_cons_erase hY).trans ((List.perm_cons_erase hZ).cons Y)).cons X)

theorem perm2 {α : Type*} [BEq α] [LawfulBEq α] {T : List α} {X Y : α} (hX : X ∈ T)
    (hY : Y ∈ T.erase X) : T.Perm (X :: Y :: (T.erase X).erase Y) :=
  (List.perm_cons_erase hX).trans ((List.perm_cons_erase hY).cons X)

theorem mem_erase_of_sublist {α : Type*} [BEq α] [LawfulBEq α] {T : List α} {X Y : α}
    (h : [X, Y].Sublist T) : X ∈ T ∧ Y ∈ T.erase X := by
  refine ⟨h.subset (by simp), ?_⟩
  have h2 := h.erase X
  simp only [List.erase_cons_head] at h2
  exact h2.subset (by simp)

theorem sum_map_const {α : Type*} {F : List (List α)} {j : ℕ} (h : ∀ c ∈ F, c.length = j) :
    (F.map List.length).sum = j * F.length := by
  induction F with
  | nil => simp
  | cons c F ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h c List.mem_cons_self, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    ring

theorem countP_eq_count {α : Type*} (l : List (List α)) (j : ℕ) :
    l.countP (fun c => decide (c.length = j)) = (l.map List.length).count j := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.countP_cons, List.map_cons, List.count_cons, ih]
    by_cases h : c.length = j <;> simp [h]

/-- More vertex occurrences than vertices: two of the cycles (as a sublist) meet. -/
theorem exists_meet {V : Type*} [DecidableEq V] [Fintype V] {F : List (List V)}
    (hF : ∀ c ∈ F, c.Nodup) (hlen : Fintype.card V < (F.map List.length).sum) :
    ∃ X Y, [X, Y].Sublist F ∧ ∃ a ∈ X, a ∈ Y := by
  by_contra hno
  push_neg at hno
  have hpw : F.Pairwise List.Disjoint :=
    List.pairwise_iff_forall_sublist.2 (fun h a ha hb => hno _ _ h a ha hb)
  have hnd : F.flatten.Nodup := List.nodup_flatten.2 ⟨hF, hpw⟩
  have := hnd.length_le_card
  rw [List.length_flatten] at this
  omega

end Lists

section Main

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem isDecomp_perm {E : Finset (Sym2 V)} {l l' : List (List V)} (h : IsDecomp E l)
    (hp : l.Perm l') : IsDecomp E l' := by
  have he : (edgesOf l).Perm (edgesOf l') := hp.flatMap_right cycleEdges
  exact ⟨⟨fun c hc => h.isCycle c (hp.symm.subset hc), he.nodup_iff.1 h.nodup,
    fun e hc => h.subset e (he.symm.subset hc)⟩, fun e hE => he.subset (h.cover e hE)⟩

theorem goal_of_perm {P R : List (List V)} {a b : ℕ}
    (hl : (R.map List.length).Perm (P.map List.length)) (h : Goal R a b) : Goal P a b := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4⟩ := h
  obtain ⟨Q', hQ', hQ'l⟩ := exists_perm_map List.length (P.map List.length) Q (by rw [h2]; exact hl)
  exact ⟨Q', D₁, D₂, isDecomp_perm h1 (hQ'.symm.append_right _), hQ'l, h3, h4⟩

/-- A chain with exactly one vertex of degree 4 is a 2-chain (copy of `NLFrame.chain_two`). -/
theorem chain_two {G : Finset (Sym2 V)} {w : V} (h02 : ∀ v, v ≠ w → deg G v = 0 ∨ deg G v = 2)
    {as : List ℕ} (hch : IsChain G as) : ∃ a b, as = [a, b] := by
  obtain ⟨A, x, hA, rfl, rfl⟩ := hch
  have hx : x.length ≤ 1 := by
    have h1 : x.toFinset ⊆ {w} := fun y hy => Finset.mem_singleton.2 (by
      have := (hA.deg_eq_four_iff y).2 (List.mem_toFinset.1 hy)
      by_contra hne
      rcases h02 y hne with h | h <;> omega)
    have := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hA.nodup_x, Finset.card_singleton] at this
  have hlen2 : A.length = 2 := by
    have := hA.length_x
    have := hA.two_le
    omega
  rcases A with _ | ⟨c, _ | ⟨d, _ | ⟨e, A⟩⟩⟩
  · simp only [List.length_nil] at hlen2; omega
  · simp only [List.length_cons, List.length_nil] at hlen2; omega
  · exact ⟨c.length, d.length, rfl⟩
  · simp only [List.length_cons] at hlen2; omega

/-- **Asym Lemma 2.16** (`n` odd), for `m₁ + m₂ ≤ n + 1`. The leave of the `(M)*`-packing `P` has
`m₁ + m₂` edges, even degrees, a vertex of degree `≥ 4` and `k` non-trivial components;
`3 ≤ m₁ ≤ m₂ ≤ 2 m₁`; `m₁, m₂` both odd or `m₁ + m₂` odd. Then `K_n` has an
`(M, m₁, m₂)*`-decomposition. -/
theorem asym_2_16 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {m₁ m₂ k : ℕ}
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂)
    (hev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    {w : V} (hw : 4 ≤ deg (leave (completeEdges V) P) w)
    (hk : NComp (leave (completeEdges V) P) k)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : Goal P m₁ m₂ := by
  have hX : 1 ≤ ex (leave (completeEdges V) P) := by
    have := single_le_ex (leave (completeEdges V) P) w
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (leave (completeEdges V) P).card)
  have hk0 := EF.NComp.pos hk he
  by_cases h11 : ex (leave (completeEdges V) P) = 1 ∧ k = 1
  · obtain ⟨hx1, rfl⟩ := h11
    obtain ⟨w', hw', h02⟩ := shape1 hev hx1
    refine OD4.asym_2_14 hP h1 (by omega) (by omega) (by omega) hcard hw' h02 hk ?_
    intro _ as hch hco
    obtain ⟨a, b, rfl⟩ := chain_two h02 hch
    have hc : (leave (completeEdges V) P).card = a + b := by rw [hch.card]; simp
    have ha : a % 2 = 1 := hco.1 a rfl
    have hb : b % 2 = 1 := hco.2 b (by simp)
    rcases hpar with hp | hp
    · exact hp
    · exfalso; omega
  · have h11' : ex (leave (completeEdges V) P) = 1 → k ≠ 1 := fun hx hk1 => h11 ⟨hx, hk1⟩
    exact fromX hP h1 (by omega) h21 hn hcard hev rfl hX hk
      (fun hx => by have := h11' hx; omega) (fun hlt => by omega)

/-- Three edge-disjoint cycles `X`, `Y`, `Z` with `X`, `Y` meeting form the leave of `R`: 2.16. -/
theorem reduce3 {P R : List (List V)} {X Y Z : List V} {m₁ m₂ : ℕ}
    (hD : IsDecomp (completeEdges V) (R ++ [X, Y, Z]))
    (hl : (R.map List.length).Perm (P.map List.length)) (hXY : ∃ a ∈ X, a ∈ Y)
    (hs : X.length + Y.length + Z.length = m₁ + m₂)
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : Goal P m₁ m₂ := by
  obtain ⟨hR, hcyc, hnd, hL⟩ := split_decomp hD
  have hX := hcyc X (by simp)
  have hY := hcyc Y (by simp)
  have hZ := hcyc Z (by simp)
  have hcard : (leave (completeEdges V) R).card = m₁ + m₂ := by
    rw [hL, card_cycs hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hdeg : ∀ v, deg (leave (completeEdges V) R) v = 2 * ((if v ∈ X then 1 else 0) +
      (if v ∈ Y then 1 else 0) + (if v ∈ Z then 1 else 0)) := fun v => by
    rw [hL]; exact deg3 hcyc hnd v
  obtain ⟨a, haX, haY⟩ := hXY
  have hw : 4 ≤ deg (leave (completeEdges V) R) a := by
    rw [hdeg a, if_pos haX, if_pos haY]; omega
  have hev : ∀ v, Even (deg (leave (completeEdges V) R) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hL3 : leave (completeEdges V) R = cyc Z ∪ (cyc X ∪ cyc Y) := by
    rw [hL, cycs3]; ext e; simp only [Finset.mem_union]; tauto
  have hXYc : OneComp (cyc X ∪ cyc Y) := oneComp_union (oneComp_cyc hX) (oneComp_cyc hY)
    (exists_edge_of_mem hX haX) (exists_edge_of_mem hY haY)
  have hk : ∃ k, NComp (leave (completeEdges V) R) k := by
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
  exact goal_of_perm hl (asym_2_16 hR h1 h12 h21 hn hcard hev hw hk hpar)

/-- Rearranging `P ++ S` as `X :: Y :: Z :: R` (with `X, Y, Z` the lengths of `S`), then
`reduce3`. -/
theorem finish3 {P R S : List (List V)} {X Y Z : List V} {m₁ m₂ : ℕ}
    (hD : IsDecomp (completeEdges V) (P ++ S)) (hp : (P ++ S).Perm (X :: Y :: Z :: R))
    (hS : ([X, Y, Z].map List.length).Perm (S.map List.length)) (hXY : ∃ a ∈ X, a ∈ Y)
    (hs : X.length + Y.length + Z.length = m₁ + m₂)
    (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) (h21 : m₂ ≤ 2 * m₁) (hn : m₁ + m₂ ≤ Fintype.card V + 1)
    (hpar : (m₁ % 2 = 1 ∧ m₂ % 2 = 1) ∨ (m₁ + m₂) % 2 = 1) : Goal P m₁ m₂ := by
  have hp' : (P ++ S).Perm (R ++ [X, Y, Z]) :=
    hp.trans (List.perm_append_comm (l₁ := [X, Y, Z]) (l₂ := R))
  have hl : (R.map List.length).Perm (P.map List.length) := by
    have h1 := hp'.map List.length
    rw [List.map_append, List.map_append] at h1
    exact (List.perm_append_right_iff _).1 ((List.Perm.append_left _ hS.symm).trans h1.symm)
  exact reduce3 (isDecomp_perm hD hp') hl hXY hs h1 h12 h21 hn hpar

/-- A cycle of a decomposition is a cycle list. -/
theorem nodup_of_mem {T : List (List V)} (hD : IsDecomp (completeEdges V) T) {c : List V}
    (hc : c ∈ T) : c.Nodup := (hD.isCycle c hc).1

/-- **Asym Lemma 3.2** (`n` odd, `n ≥ 8`). If `3 ν₃(M) ≥ n - 8` and `K_n` has an
`(M, 3, 3, 3)*`-decomposition `P ++ [A, B, C]` (`M` the lengths of `P`), then it has an
`(M, 4, 5)*`-decomposition `Q ++ [D₁, D₂]`. -/
theorem asym_3_2 {P : List (List V)} {A B C : List V}
    (hD : IsDecomp (completeEdges V) (P ++ [A, B, C]))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 3)
    (hnu : Fintype.card V ≤ 3 * (P.map List.length).count 3 + 8) (hn : 8 ≤ Fintype.card V) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = 4 ∧ D₂.length = 5 := by
  set T := P ++ [A, B, C] with hT
  set p : List V → Bool := fun c => decide (c.length = 3) with hpdef
  have hcnt : T.countP p = (P.map List.length).count 3 + 3 := by
    rw [hpdef, countP_eq_count, hT, List.map_append, List.count_append]
    simp [hA, hB, hC]
  set F := T.filter p with hF
  have hFl : ∀ c ∈ F, c.length = 3 := fun c hc => by
    simpa [hF, hpdef] using (List.mem_filter.1 hc).2
  have hsum : Fintype.card V < (F.map List.length).sum := by
    rw [sum_map_const hFl, hF, ← List.countP_eq_length_filter, hcnt]
    omega
  obtain ⟨X, Y, hXY, hmeet⟩ := exists_meet (fun c hc => nodup_of_mem hD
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
  exact finish3 hD (perm3 hXT hYT hZ) hS hmeet (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inr (by norm_num))

/-- **Asym Lemma 3.3** (`n` odd, `n ≥ 9`). If `3 ν₃(M) ≥ n - 9` and `K_n` has an
`(M, 3, 3, 4)*`-decomposition `P ++ [A, B, C]`, then it has an `(M, 5, 5)*`-decomposition. -/
theorem asym_3_3 {P : List (List V)} {A B C : List V}
    (hD : IsDecomp (completeEdges V) (P ++ [A, B, C]))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 4)
    (hnu : Fintype.card V ≤ 3 * (P.map List.length).count 3 + 9) (hn : 9 ≤ Fintype.card V) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = 5 ∧ D₂.length = 5 := by
  set T := P ++ [A, B, C] with hT
  set p : List V → Bool := fun c => decide (c.length = 3) with hpdef
  have hcnt : T.countP p = (P.map List.length).count 3 + 2 := by
    rw [hpdef, countP_eq_count, hT, List.map_append, List.count_append]
    simp [hA, hB, hC]
  have hCT : C ∈ T := by simp [hT]
  set F := T.filter p with hF
  have hFl : ∀ c ∈ F, c.length = 3 := fun c hc => by
    simpa [hF, hpdef] using (List.mem_filter.1 hc).2
  have hsum : Fintype.card V < ((C :: F).map List.length).sum := by
    rw [List.map_cons, List.sum_cons, sum_map_const hFl, hF, ← List.countP_eq_length_filter,
      hcnt, hC]
    omega
  have hnd : ∀ c ∈ C :: F, c.Nodup := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact nodup_of_mem hD hCT
    · exact nodup_of_mem hD (List.filter_sublist.subset hc)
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
    exact finish3 hD (perm3 hXT hYT hCr) (hS hX3 hY3 hC) hmeet (by omega) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (Or.inl (by norm_num))
  · -- `C` meets a 3-cycle `Y`
    obtain ⟨hXC, hrY⟩ := List.cons.inj hr
    rw [hXC] at hmeet
    rw [← hrY] at hrF
    have hYF : Y ∈ F := hrF.subset (by simp)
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
    exact finish3 hD (perm3 hYT hCT' hZ) (hS' hY3 hC hZ3') ⟨a, haY, haX⟩ (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl (by norm_num))

end Main

end A3234

end Alspach
