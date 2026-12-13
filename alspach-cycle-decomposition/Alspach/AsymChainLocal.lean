module

public import Alspach.AsymDiamond
public import Alspach.ConnPair

@[expose] public section

/-!
# Asym Lemmas 2.4-2.8 in V's `U`-local form (for the local Asym 2.11), `n` odd

The proofs of Asym 2.4-2.8 with
the `U` bookkeeping of V §5.1 threaded through: every switch is an `asym_2_3` switch whose two
switching vertices lie on the leave, so if the leave lies in `U` (`LeaveIn U P`) every result is
equivalent to `P` off `U` (`EquivOff U`) and its leave again lies in `U`.

The file lives in namespace `Alspach.CL`; the helpers `nodup_of_count_le`, `ne_of_count_le`,
`not_mem_of_count_le` are taken from `AsymDiamond` (same argument order). The plain forms are the case `U = univ`.
2.4-2.7 here return `IsConnCyclePair` (ConnPair.lean): the two
cycles share a vertex, as Asym promises; 2.8's statements are unchanged.

New here: `asym_2_3_loc`, `asym_2_3_pair_loc` (`asym_2_3` plus `LeaveIn U P'`, `EquivOff U P P'`).
Main results: `asym_2_8_pair`, `asym_2_8_local`.
-/

namespace Alspach

namespace CL

open Finset

section A23Loc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `asym_2_3` with V's `U` bookkeeping: if the leave lies in `U`, the switched packing is
equivalent to `P` off `U` and its leave lies in `U` (all four switched edges join leave
vertices: `x0`, `xk`, the origin `x1` and the terminus, which lies in `Z`). -/
theorem asym_2_3_loc (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {x0 x1 xl xk y1 yl : V} {am bm : List V}
    (hX : (x0 :: x1 :: (am ++ [xl, xk])).Nodup) (hY : (x0 :: y1 :: (bm ++ [yl, xk])).Nodup)
    (hE : (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).Nodup)
    (hL : leave (completeEdges V) P =
      (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).toFinset)
    (hx1 : x1 ≠ yl) :
    ∃ P' : List (List V), (IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ x0 ∧ x ≠ xk} P P' ∧
      leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
        {s(x0, x1), s(xk, x1), s(x0, pairZ x0 xk P x1), s(xk, pairZ x0 xk P x1)} ∧
      (∀ w, deg (leave (completeEdges V) P) w = 4 → deg (leave (completeEdges V) P') w = 4) ∧
      (pairZ x0 xk P x1 = xl ∨
        (pairZ x0 xk P x1 = y1 ∧ leave (completeEdges V) P' =
            cyc (x1 :: (am ++ [xl, xk])) ∪ cyc (y1 :: (bm ++ [yl, xk])) ∧
          Disjoint (cyc (x1 :: (am ++ [xl, xk]))) (cyc (y1 :: (bm ++ [yl, xk])))) ∨
        (pairZ x0 xk P x1 = yl ∧ leave (completeEdges V) P' =
            cyc (x1 :: (am ++ [xl, xk])) ∪ cyc (x0 :: y1 :: (bm ++ [yl])) ∧
          Disjoint (cyc (x1 :: (am ++ [xl, xk]))) (cyc (x0 :: y1 :: (bm ++ [yl])))))) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  have hx0X : x0 ∉ x1 :: (am ++ [xl, xk]) := (List.nodup_cons.1 hX).1
  have hx1X : x1 ∉ am ++ [xl, xk] := (List.nodup_cons.1 (List.nodup_cons.1 hX).2).1
  have h01 : x0 ≠ x1 := fun h => hx0X (by simp [h])
  have h0k : x0 ≠ xk := fun h => hx0X (by simp [h])
  have h1k : x1 ≠ xk := fun h => hx1X (by simp [h])
  have h1l : x1 ≠ xl := fun h => hx1X (by simp [h])
  have hPeq : x0 :: x1 :: (am ++ [xl, xk]) = (x0 :: x1 :: am) ++ [xl, xk] := by simp
  have hQeq : x0 :: y1 :: (bm ++ [yl, xk]) = (x0 :: y1 :: bm) ++ [yl, xk] := by simp
  have hmemL : ∀ e, e ∈ leave (completeEdges V) P ↔
      e ∈ pe (x0 :: x1 :: (am ++ [xl, xk])) ∨ e ∈ pe (x0 :: y1 :: (bm ++ [yl, xk])) := by
    intro e
    rw [hL, List.mem_toFinset, List.mem_append]
  have hNk : ∀ e ∈ leave (completeEdges V) P, xk ∈ e → e = s(xl, xk) ∨ e = s(yl, xk) := by
    intro e he hx
    rcases (hmemL e).1 he with h | h
    · rw [hPeq] at hX h
      exact Or.inl (pe_last_eq hX h hx)
    · rw [hQeq] at hY h
      exact Or.inr (pe_last_eq hY h hx)
  have h01L : s(x0, x1) ∈ leave (completeEdges V) P := (hmemL _).2 (Or.inl (by simp))
  have hlkL : s(xl, xk) ∈ leave (completeEdges V) P := (hmemL _).2 (Or.inl (by
    rw [hPeq, pe_append]; simp))
  have hk1L : s(xk, x1) ∉ leave (completeEdges V) P := by
    intro h
    rcases hNk _ h (Sym2.mem_mk_left _ _) with h' | h' <;> rw [Sym2.eq_iff] at h' <;>
      rcases h' with ⟨_, h⟩ | ⟨_, h⟩
    · exact h1k h
    · exact h1l h
    · exact h1k h
    · exact hx1 h
  have hZ1 : InZ (leave (completeEdges V) P) x0 xk x1 := ⟨h01.symm, h1k, Or.inl ⟨h01L, hk1L⟩⟩
  have hZt := ((exists_switch h0k hP).1 x1 hZ1).1
  have hx0U : x0 ∈ U := hU _ h01L x0 (Sym2.mem_mk_left _ _)
  have hx1U : x1 ∈ U := hU _ h01L x1 (Sym2.mem_mk_right _ _)
  have hxkU : xk ∈ U := hU _ hlkL xk (Sym2.mem_mk_right _ _)
  have htU : pairZ x0 xk P x1 ∈ U := Loc.inZ_mem hU hZt
  obtain ⟨P', hP', hlen, heq, hL', hdeg, hcase⟩ := asym_2_3 hP hX hY hE hL hx1
  refine ⟨P', ⟨hP', hlen, heq, hL', hdeg, hcase⟩, fun e he => ?_,
    Loc.equivOff_of_switch hx0U hxkU heq⟩
  rw [hL'] at he
  exact Loc.leaveIn_symmDiff hU (Loc.four_in hx0U hxkU hx1U htU) e he

/-- The pair form of `asym_2_3` with V's `U` bookkeeping. -/
theorem asym_2_3_pair_loc (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {x0 x1 xl xk y1 yl : V} {am bm : List V}
    (hX : (x0 :: x1 :: (am ++ [xl, xk])).Nodup) (hY : (x0 :: y1 :: (bm ++ [yl, xk])).Nodup)
    (hE : (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).Nodup)
    (hL : leave (completeEdges V) P =
      (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).toFinset)
    (hx1 : x1 ≠ yl) (hterm : pairZ x0 xk P x1 ≠ xl) :
    ∃ P' : List (List V), (IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ x0 ∧ x ≠ xk} P P' ∧
      IsCyclePair (leave (completeEdges V) P') (am.length + 3) (bm.length + 3) ∧
      (∀ w, deg (leave (completeEdges V) P) w = 4 → deg (leave (completeEdges V) P') w = 4)) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  obtain ⟨P', ⟨hP', hlen, heq, -, hdeg, hcase⟩, hUP, hEqU⟩ :=
    asym_2_3_loc U hU hP hX hY hE hL hx1
  have hl1 : 3 ≤ (x1 :: (am ++ [xl, xk])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  have hc1 : IsCycleList (x1 :: (am ++ [xl, xk])) := ⟨(List.nodup_cons.1 hX).2, hl1⟩
  refine ⟨P', ⟨hP', hlen, heq, ?_, hdeg⟩, hUP, hEqU⟩
  rcases hcase with h | ⟨-, hL', hdj⟩ | ⟨-, hL', hdj⟩
  · exact absurd h hterm
  · refine ⟨_, _, hc1, ⟨(List.nodup_cons.1 hY).2, ?_⟩, ?_, ?_, hdj, hL'⟩ <;>
      simp only [List.length_cons, List.length_append, List.length_nil] <;> omega
  · have hn : (x0 :: y1 :: (bm ++ [yl])).Nodup := by
      have : x0 :: y1 :: (bm ++ [yl, xk]) = (x0 :: y1 :: (bm ++ [yl])) ++ [xk] := by simp
      rw [this] at hY
      exact hY.of_append_left
    refine ⟨_, _, hc1, ⟨hn, ?_⟩, ?_, ?_, hdj, hL'⟩ <;>
      simp only [List.length_cons, List.length_append, List.length_nil] <;> omega

end A23Loc

section Helpers

variable {V : Type*} [DecidableEq V]

theorem nodup_of_length_le_card {l : List (Sym2 V)} (h : l.length ≤ l.toFinset.card) :
    l.Nodup := by
  rw [List.card_toFinset] at h
  exact List.dedup_eq_self.1
    ((List.dedup_sublist l).eq_of_length (le_antisymm (List.dedup_sublist l).length_le h))

theorem s_ne_of {a b c d : V} (hc : a ≠ c) (hd : a ≠ d) : s(a, b) ≠ s(c, d) := by
  intro h
  have : a ∈ s(c, d) := by rw [← h]; exact Sym2.mem_mk_left a b
  rw [Sym2.mem_iff] at this
  rcases this with h' | h'
  · exact hc h'
  · exact hd h'

theorem s_ne_of' {a b c d : V} (hc : b ≠ c) (hd : b ≠ d) : s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap (a := a) (b := b)]
  exact s_ne_of hc hd

theorem s_not_mem_pe {l : List V} {a b : V} (ha : a ∉ l) : s(a, b) ∉ pe l :=
  fun h => ha (mem_of_mem_pe h (Sym2.mem_mk_left a b))

theorem s_not_mem_pe' {l : List V} {a b : V} (hb : b ∉ l) : s(a, b) ∉ pe l :=
  fun h => hb (mem_of_mem_pe h (Sym2.mem_mk_right a b))

theorem mem_pe_app {l1 l2 : List V} {b : V} {e : Sym2 V} :
    e ∈ pe (l1 ++ b :: l2) ↔ e ∈ pe (l1 ++ [b]) ∨ e ∈ pe (b :: l2) := by
  rw [pe_append, List.mem_append]

theorem mem_pe_cons_app (a : V) (l1 : List V) (b : V) (l2 : List V) {e : Sym2 V} :
    e ∈ pe (a :: (l1 ++ b :: l2)) ↔ e ∈ pe (a :: (l1 ++ [b])) ∨ e ∈ pe (b :: l2) := by
  rw [show a :: (l1 ++ b :: l2) = (a :: l1) ++ b :: l2 from rfl, mem_pe_app, List.cons_append]

theorem mem_pe_rev {l : List V} {e : Sym2 V} : e ∈ pe l.reverse ↔ e ∈ pe l := by
  rw [pe_reverse, List.mem_reverse]

theorem mem_pe_rev_snoc {l : List V} {w : V} {e : Sym2 V} :
    e ∈ pe (l.reverse ++ [w]) ↔ e ∈ pe (w :: l) := by
  rw [show l.reverse ++ [w] = (w :: l).reverse by simp, mem_pe_rev]

theorem cyc_snoc (l : List V) (c : V) : cyc (l ++ [c]) = cyc (c :: l) := by
  rw [← rotate_one_cons c l, cyc_rotate]

theorem mem_cyc_cons {a : V} {t : List V} {e : Sym2 V} :
    e ∈ cyc (a :: t) ↔ e ∈ pe (a :: (t ++ [a])) := by
  rw [mem_cyc, cycleEdges_cons]

theorem cyc_cons_reverse (a : V) (t : List V) : cyc (a :: t.reverse) = cyc (a :: t) := by
  ext e
  rw [mem_cyc_cons, mem_cyc_cons, show a :: (t.reverse ++ [a]) = (a :: (t ++ [a])).reverse by simp,
    mem_pe_rev]

theorem mem_cyc_split (c v : V) (ya t : List V) {e : Sym2 V} :
    e ∈ cyc (c :: (ya ++ v :: t)) ↔ e ∈ pe (c :: (ya ++ [v])) ∨ e ∈ pe (v :: (t ++ [c])) := by
  rw [mem_cyc_cons, show c :: ((ya ++ v :: t) ++ [c]) = c :: (ya ++ v :: (t ++ [c])) by simp,
    mem_pe_cons_app c ya v (t ++ [c])]

/-- The edges of the cycle `(x1, x2, xr.., c)`. -/
theorem mem_cyc_A (c x1 x2 : V) (xr : List V) {e : Sym2 V} :
    e ∈ cyc ((x1 :: x2 :: xr) ++ [c]) ↔
      e = s(c, x1) ∨ e = s(x1, x2) ∨ e ∈ pe (x2 :: (xr ++ [c])) := by
  rw [cyc_snoc, mem_cyc_cons]
  simp only [List.cons_append, pe_cons_cons, List.mem_cons]

/-- The edges of the cycle `(c, ya.., v, w, t..)`. -/
theorem mem_cyc_B (c v w : V) (ya t : List V) {e : Sym2 V} :
    e ∈ cyc (c :: (ya ++ v :: w :: t)) ↔
      e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, w) ∨ e ∈ pe (w :: (t ++ [c])) := by
  rw [mem_cyc_split c v ya (w :: t), List.cons_append, pe_cons_cons, List.mem_cons]

theorem mem_pe_tail {yb B : List V} {c yl : V} (hB : yb ++ [c] = yl :: B) (x : V) {e : Sym2 V} :
    e ∈ pe (yl :: (B ++ [x])) ↔ e ∈ pe (yl :: B) ∨ e = s(c, x) := by
  rw [show yl :: (B ++ [x]) = yb ++ c :: [x] by
      rw [show yl :: (B ++ [x]) = (yl :: B) ++ [x] from rfl, ← hB]; simp,
    mem_pe_app (l1 := yb) (b := c) (l2 := [x]), hB, pe_cons_cons, pe_single, List.mem_singleton]

theorem chain_ge3 {L : Finset (Sym2 V)} {p q : ℕ} (hC : IsChain L [p, q]) : 3 ≤ p ∧ 3 ≤ q := by
  obtain ⟨x, c, y, hx, hy, hx2, hy2, -, -⟩ := isChain_two_iff.1 hC
  omega

/-- A `(p, q)`-chain is a `(q, p)`-chain. -/
theorem isChain_swap {L : Finset (Sym2 V)} {p q : ℕ} (hC : IsChain L [p, q]) :
    IsChain L [q, p] := by
  obtain ⟨x, c, y, hx, hy, hx2, hy2, hnd, hL⟩ := isChain_two_iff.1 hC
  refine isChain_two_iff.2 ⟨y.reverse, c, x.reverse, by simpa using hy, by simpa using hx,
    by simpa using hy2, by simpa using hx2,
    nodup_of_count_le hnd (fun b => by
      simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega),
    ?_⟩
  rw [hL, cyc_snoc y.reverse c, cyc_cons_reverse c y, cyc_cons_reverse c x, cyc_snoc x c,
    Finset.union_comm]

/-- Split a list at position `k`, with two named entries after it. -/
theorem split2 {y : List V} {k : ℕ} (h : k + 2 ≤ y.length) :
    ∃ ya v w yb, y = ya ++ v :: w :: yb ∧ ya.length = k := by
  obtain ⟨d, hd⟩ : ∃ d, y.drop k = d := ⟨_, rfl⟩
  have hdl : 2 ≤ d.length := by rw [← hd, List.length_drop]; omega
  rcases d with _ | ⟨v, _ | ⟨w, yb⟩⟩
  · simp at hdl
  · simp at hdl
  · refine ⟨y.take k, v, w, yb, ?_, ?_⟩
    · rw [← hd, List.take_append_drop]
    · rw [List.length_take]; omega

/-- A packing whose leave is an edge-disjoint pair of cycles `c`, `d` extends to a
decomposition by adding `c` and `d`. -/
theorem decomp_of_leave_pair {E : Finset (Sym2 V)} {P : List (List V)} (hP : IsPacking E P)
    {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d) (hcd : Disjoint (cyc c) (cyc d))
    (hL : leave E P = cyc c ∪ cyc d) : IsDecomp E (P ++ [c, d]) := by
  have hmem : ∀ e, e ∈ cycleEdges c ∨ e ∈ cycleEdges d → e ∈ E ∧ e ∉ edgesOf P := by
    intro e h
    apply mem_leave.1
    rw [hL, Finset.mem_union]
    exact h.imp mem_cyc.2 mem_cyc.2
  have hE : edgesOf (P ++ [c, d]) = edgesOf P ++ (cycleEdges c ++ cycleEdges d) := by
    simp [edgesOf]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hP.isCycle x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hc
      · exact hd
  · rw [hE, List.nodup_append, List.nodup_append]
    refine ⟨hP.nodup, ⟨nodup_cycleEdges hc, nodup_cycleEdges hd, ?_⟩, ?_⟩
    · intro a ha b hb hab
      subst hab
      exact Finset.disjoint_left.1 hcd (mem_cyc.2 ha) (mem_cyc.2 hb)
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.1 hb with hb | hb
      · exact (hmem a (Or.inl hb)).2 ha
      · exact (hmem a (Or.inr hb)).2 ha
  · intro e he
    rw [hE, List.mem_append, List.mem_append] at he
    rcases he with he | he | he
    · exact hP.subset e he
    · exact (hmem e (Or.inl he)).1
    · exact (hmem e (Or.inr he)).1
  · intro e he
    rw [hE, List.mem_append, List.mem_append]
    by_cases h : e ∈ edgesOf P
    · exact Or.inl h
    · have h' : e ∈ leave E P := mem_leave.2 ⟨he, h⟩
      rw [hL, Finset.mem_union] at h'
      rcases h' with h' | h'
      · exact Or.inr (Or.inl (mem_cyc.1 h'))
      · exact Or.inr (Or.inr (mem_cyc.1 h'))

end Helpers

section Props

/-! Propositional bookkeeping for the two switched leaves (abstract atoms). -/

theorem prop_a24 {L Ec1 E12 S1 S2 Evw Ewl S3 F1 F2 : Prop}
    (hL : L ↔ (Ec1 ∨ E12 ∨ S1) ∨ (S2 ∨ Evw ∨ (Ewl ∨ S3)))
    (hF1 : F1 → ¬ L) (hF2 : F2 → ¬ L)
    (a1 : Ec1 → ¬ E12) (a2 : S1 → ¬ E12) (a3 : S2 → ¬ E12) (a4 : Ewl → ¬ E12) (a5 : S3 → ¬ E12)
    (b1 : Ec1 → ¬ Evw) (b2 : S1 → ¬ Evw) (b3 : S2 → ¬ Evw) (b4 : Ewl → ¬ Evw) (b5 : S3 → ¬ Evw) :
    ((L ∧ ¬ E12 ∧ ¬ F1 ∧ ¬ F2 ∧ ¬ Evw) ∨ (¬ L ∧ (E12 ∨ F1 ∨ F2 ∨ Evw))) ↔
      ((S2 ∨ F2 ∨ Ec1) ∨ ((F1 ∨ S1) ∨ (Ewl ∨ S3))) := by
  have keep : L → ¬ E12 → ¬ Evw → (L ∧ ¬ E12 ∧ ¬ F1 ∧ ¬ F2 ∧ ¬ Evw) ∨
      (¬ L ∧ (E12 ∨ F1 ∨ F2 ∨ Evw)) :=
    fun hl ha hb => Or.inl ⟨hl, ha, fun h' => hF1 h' hl, fun h' => hF2 h' hl, hb⟩
  constructor
  · rintro (⟨hl, h1, -, -, h4⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with (h | h | h) | (h | h | h | h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact absurd h h1
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inl (Or.inl h)
      · exact absurd h h4
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (hL.2 (Or.inl (Or.inr (Or.inl h)))) hl
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd (hL.2 (Or.inr (Or.inr (Or.inl h)))) hl
  · rintro ((h | h | h) | ((h | h) | (h | h)))
    · exact keep (hL.2 (Or.inr (Or.inl h))) (a3 h) (b3 h)
    · exact Or.inr ⟨hF2 h, Or.inr (Or.inr (Or.inl h))⟩
    · exact keep (hL.2 (Or.inl (Or.inl h))) (a1 h) (b1 h)
    · exact Or.inr ⟨hF1 h, Or.inr (Or.inl h)⟩
    · exact keep (hL.2 (Or.inl (Or.inr (Or.inr h)))) (a2 h) (b2 h)
    · exact keep (hL.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))) (a4 h) (b4 h)
    · exact keep (hL.2 (Or.inr (Or.inr (Or.inr (Or.inr h))))) (a5 h) (b5 h)

theorem prop_a25 {L Ec1 Ex12 E1 SR S2 E2 Ewl S3 F1 F2 : Prop}
    (hL : L ↔ (Ec1 ∨ Ex12 ∨ (E1 ∨ SR)) ∨ (S2 ∨ E2 ∨ (Ewl ∨ S3)))
    (hF1 : F1 → ¬ L) (hF2 : F2 → ¬ L)
    (a1 : Ec1 → ¬ E1) (a2 : Ex12 → ¬ E1) (a3 : SR → ¬ E1) (a4 : S2 → ¬ E1) (a5 : Ewl → ¬ E1)
    (a6 : S3 → ¬ E1)
    (b1 : Ec1 → ¬ E2) (b2 : Ex12 → ¬ E2) (b3 : SR → ¬ E2) (b4 : S2 → ¬ E2) (b5 : Ewl → ¬ E2)
    (b6 : S3 → ¬ E2) :
    ((L ∧ ¬ E1 ∧ ¬ F1 ∧ ¬ F2 ∧ ¬ E2) ∨ (¬ L ∧ (E1 ∨ F1 ∨ F2 ∨ E2))) ↔
      ((S2 ∨ F2 ∨ Ex12 ∨ Ec1) ∨ ((F1 ∨ SR) ∨ (Ewl ∨ S3))) := by
  have keep : L → ¬ E1 → ¬ E2 → (L ∧ ¬ E1 ∧ ¬ F1 ∧ ¬ F2 ∧ ¬ E2) ∨
      (¬ L ∧ (E1 ∨ F1 ∨ F2 ∨ E2)) :=
    fun hl ha hb => Or.inl ⟨hl, ha, fun h' => hF1 h' hl, fun h' => hF2 h' hl, hb⟩
  constructor
  · rintro (⟨hl, h1, -, -, h4⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with (h | h | h | h) | (h | h | h | h)
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact absurd h h1
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inl (Or.inl h)
      · exact absurd h h4
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (hL.2 (Or.inl (Or.inr (Or.inr (Or.inl h))))) hl
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd (hL.2 (Or.inr (Or.inr (Or.inl h)))) hl
  · rintro ((h | h | h | h) | ((h | h) | (h | h)))
    · exact keep (hL.2 (Or.inr (Or.inl h))) (a4 h) (b4 h)
    · exact Or.inr ⟨hF2 h, Or.inr (Or.inr (Or.inl h))⟩
    · exact keep (hL.2 (Or.inl (Or.inr (Or.inl h)))) (a2 h) (b2 h)
    · exact keep (hL.2 (Or.inl (Or.inl h))) (a1 h) (b1 h)
    · exact Or.inr ⟨hF1 h, Or.inr (Or.inl h)⟩
    · exact keep (hL.2 (Or.inl (Or.inr (Or.inr (Or.inr h))))) (a3 h) (b3 h)
    · exact keep (hL.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))) (a5 h) (b5 h)
    · exact keep (hL.2 (Or.inr (Or.inr (Or.inr (Or.inr h))))) (a6 h) (b6 h)

end Props

section A2425

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.4, explicit form.** The leave is the `(p, q)`-chain
`(x1, x2, xr.., c) · (c, ya.., v, w, yl, ybt..)` with `v = y_{m-p}`, `w = y_{m-p+1}`
(`|ya| = m - p - 1`). The `(x1, w)`-switch with origin `x2` gives either an `m`-cycle plus a
`(p+q-m)`-cycle (`k = |xr| + |ya| + 4 = m`, `e - k = |ybt| + 3`) or, when its terminus is `v`,
the chain `(ya.., v, x1, c) · (c, x_{p-1}, …, x2, w, yl, ybt..)`. -/
theorem asym_2_4_core (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {x1 x2 c v w yl : V} {xr ya ybt : List V}
    (hN : (x1 :: x2 :: (xr ++ c :: (ya ++ v :: w :: yl :: ybt))).Nodup)
    (hL : leave (completeEdges V) P =
      cyc ((x1 :: x2 :: xr) ++ [c]) ∪ cyc (c :: (ya ++ v :: w :: yl :: ybt))) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      (IsConnCyclePair (leave (completeEdges V) P') (xr.length + ya.length + 4) (ybt.length + 3) ∨
        leave (completeEdges V) P' =
          cyc ((ya ++ [v, x1]) ++ [c]) ∪ cyc (c :: ((x2 :: xr).reverse ++ w :: yl :: ybt))) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  -- distinct vertices
  have d_c_x1 : c ≠ x1 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_c_x2 : c ≠ x2 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_c_v : c ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_c_w : c ≠ w := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_w_x1 : w ≠ x1 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_w_x2 : w ≠ x2 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_w_c : w ≠ c := fun h => d_c_w h.symm
  have d_yl_v : yl ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_yl_w : yl ≠ w := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x2_v : x2 ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x2_w : x2 ≠ w := fun h => d_w_x2 h.symm
  have d_x2_yl : x2 ≠ yl := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x1_v : x1 ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x1_w : x1 ≠ w := fun h => d_w_x1 h.symm
  have d_x1_yl : x1 ≠ yl := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_v_c : v ≠ c := fun h => d_c_v h.symm
  have d_v_x1 : v ≠ x1 := fun h => d_x1_v h.symm
  have d_v_x2 : v ≠ x2 := fun h => d_x2_v h.symm
  -- vertices off the three paths
  have n1 : x1 ∉ x2 :: (xr ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n2 : x1 ∉ c :: (ya ++ [v]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n3 : x1 ∉ yl :: (ybt ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n4 : v ∉ x2 :: (xr ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n5 : w ∉ c :: (ya ++ [v]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n6 : v ∉ yl :: (ybt ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n7 : w ∉ x2 :: (xr ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n8 : w ∉ yl :: (ybt ++ [c]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  -- the leave, edge by edge
  have hmL : ∀ e, e ∈ leave (completeEdges V) P ↔
      (e = s(c, x1) ∨ e = s(x1, x2) ∨ e ∈ pe (x2 :: (xr ++ [c]))) ∨
        (e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, w) ∨ (e = s(w, yl) ∨ e ∈ pe (yl :: (ybt ++ [c])))) := by
    intro e
    rw [hL, Finset.mem_union, mem_cyc_A, mem_cyc_B, List.cons_append, pe_cons_cons, List.mem_cons]
  -- the two paths of Lemma 2.3
  have hpX : ∀ e, e ∈ pe (x1 :: x2 :: ((xr ++ c :: ya) ++ [v, w])) ↔
      e = s(x1, x2) ∨ (e ∈ pe (x2 :: (xr ++ [c])) ∨ (e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, w))) := by
    intro e
    rw [pe_cons_cons, List.mem_cons, List.append_assoc, List.cons_append,
      mem_pe_cons_app x2 xr c (ya ++ [v, w]), mem_pe_cons_app c ya v [w], pe_cons_cons, pe_single,
      List.mem_singleton]
  have hpY : ∀ e, e ∈ pe (x1 :: c :: (ybt.reverse ++ [yl, w])) ↔
      e = s(x1, c) ∨ (e ∈ pe (yl :: (ybt ++ [c])) ∨ e = s(yl, w)) := by
    intro e
    rw [pe_cons_cons, List.mem_cons, mem_pe_cons_app c ybt.reverse yl [w],
      show c :: (ybt.reverse ++ [yl]) = (yl :: (ybt ++ [c])).reverse by simp, mem_pe_rev,
      pe_cons_cons, pe_single, List.mem_singleton]
  have hL' : leave (completeEdges V) P =
      (pe (x1 :: x2 :: ((xr ++ c :: ya) ++ [v, w])) ++
        pe (x1 :: c :: (ybt.reverse ++ [yl, w]))).toFinset := by
    ext e
    rw [List.mem_toFinset, List.mem_append, hpX, hpY, hmL, Sym2.eq_swap (a := x1) (b := c),
      Sym2.eq_swap (a := yl) (b := w)]
    tauto
  have hX : (x1 :: x2 :: ((xr ++ c :: ya) ++ [v, w])).Nodup := nodup_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have hY : (x1 :: c :: (ybt.reverse ++ [yl, w])).Nodup := nodup_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega)
  have hcard : (leave (completeEdges V) P).card = xr.length + ya.length + ybt.length + 7 := by
    have hC : IsChain (leave (completeEdges V) P)
        [(x1 :: x2 :: xr).length + 1, (ya ++ v :: w :: yl :: ybt).length + 1] :=
      isChain_two_iff.2 ⟨x1 :: x2 :: xr, c, ya ++ v :: w :: yl :: ybt, rfl, rfl,
        by simp only [List.length_cons]; omega,
        by simp only [List.length_append, List.length_cons]; omega, hN, hL⟩
    have h := hC.card
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_append] at h
    omega
  have hE : (pe (x1 :: x2 :: ((xr ++ c :: ya) ++ [v, w])) ++
      pe (x1 :: c :: (ybt.reverse ++ [yl, w]))).Nodup := by
    apply nodup_of_length_le_card
    rw [← hL', hcard]
    simp only [List.length_append, length_pe, List.length_cons, List.length_reverse,
      List.length_nil]
    omega
  by_cases ht : pairZ x1 w P x2 = v
  · obtain ⟨P', ⟨hP', hlen, -, hL2, -, -⟩, hUP, hEqU⟩ := asym_2_3_loc U hU hP (x0 := x1) (x1 := x2) (xl := v) (xk := w)
      (y1 := c) (yl := yl) (am := xr ++ c :: ya) (bm := ybt.reverse) hX hY hE hL' d_x2_yl
    rw [ht] at hL2
    refine ⟨P', hP', hlen, Or.inr ?_, hUP, hEqU⟩
    rw [hL2]
    ext e
    have hmA : e ∈ cyc ((ya ++ [v, x1]) ++ [c]) ↔
        e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, x1) ∨ e = s(x1, c) := by
      rw [cyc_snoc, mem_cyc_split]
      simp only [List.cons_append, List.nil_append, pe_cons_cons, pe_single, List.mem_cons,
        List.not_mem_nil, or_false]
    have hmB : e ∈ cyc (c :: ((x2 :: xr).reverse ++ w :: yl :: ybt)) ↔
        (e = s(w, x2) ∨ e ∈ pe (x2 :: (xr ++ [c]))) ∨
          (e = s(w, yl) ∨ e ∈ pe (yl :: (ybt ++ [c]))) := by
      rw [mem_cyc_split, show c :: ((x2 :: xr).reverse ++ [w]) = (x2 :: (xr ++ [c])).reverse ++ [w]
          by simp, mem_pe_rev_snoc, pe_cons_cons, List.mem_cons, List.cons_append, pe_cons_cons,
        List.mem_cons]
    have nF1 : s(w, x2) ∉ leave (completeEdges V) P := by
      rw [hmL]
      rintro ((h | h | h) | (h | h | h | h))
      · exact s_ne_of d_w_c d_w_x1 h
      · exact s_ne_of d_w_x1 d_w_x2 h
      · exact s_not_mem_pe n7 h
      · exact s_not_mem_pe n5 h
      · exact s_ne_of' d_x2_v d_x2_w h
      · exact s_ne_of' d_x2_w d_x2_yl h
      · exact s_not_mem_pe n8 h
    have nF2 : s(x1, v) ∉ leave (completeEdges V) P := by
      rw [hmL]
      rintro ((h | h | h) | (h | h | h | h))
      · exact s_ne_of' d_v_c d_v_x1 h
      · exact s_ne_of' d_v_x1 d_v_x2 h
      · exact s_not_mem_pe n1 h
      · exact s_not_mem_pe n2 h
      · exact s_ne_of d_x1_v d_x1_w h
      · exact s_ne_of d_x1_w d_x1_yl h
      · exact s_not_mem_pe n3 h
    rw [mem_symmDiff4, Finset.mem_union, hmA, hmB, Sym2.eq_swap (a := w) (b := v),
      Sym2.eq_swap (a := v) (b := x1), Sym2.eq_swap (a := x1) (b := c)]
    exact prop_a24 (hmL e) (by rintro rfl; exact nF1) (by rintro rfl; exact nF2)
      (by rintro rfl; exact s_ne_of d_c_x1 d_c_x2)
      (by rintro h rfl; exact s_not_mem_pe n1 h)
      (by rintro h rfl; exact s_not_mem_pe n2 h)
      (by rintro rfl; exact s_ne_of d_w_x1 d_w_x2)
      (by rintro h rfl; exact s_not_mem_pe n3 h)
      (by rintro rfl; exact s_ne_of d_c_v d_c_w)
      (by rintro h rfl; exact s_not_mem_pe n4 h)
      (by rintro h rfl; exact s_not_mem_pe' n5 h)
      (by rintro rfl; exact s_ne_of' d_yl_v d_yl_w)
      (by rintro h rfl; exact s_not_mem_pe n6 h)
  · obtain ⟨P', ⟨hP', hlen, -, h, hdeg⟩, hUP, hEqU⟩ := asym_2_3_pair_loc U hU hP (x0 := x1) (x1 := x2) (xl := v) (xk := w)
      (y1 := c) (yl := yl) (am := xr ++ c :: ya) (bm := ybt.reverse) hX hY hE hL' d_x2_yl ht
    refine ⟨P', hP', hlen, Or.inl ?_, hUP, hEqU⟩
    rw [show (xr ++ c :: ya).length + 3 = xr.length + ya.length + 4 by
        simp only [List.length_append, List.length_cons]; omega,
      show ybt.reverse.length + 3 = ybt.length + 3 by simp only [List.length_reverse]] at h
    obtain ⟨z, hz⟩ := (chain2_isConnCyclePair (x := x1 :: x2 :: xr) (c := c) (y := ya ++ v :: w :: yl :: ybt) hN
      (by simp only [List.length_cons, List.length_append]; omega) (by simp only [List.length_cons, List.length_append]; omega) hL).exists_deg_four
    exact h.toConn_of_deg_four (hdeg z hz)

/-- **Asym Lemma 2.4** (`n` odd). Let `p ≤ m` and `p + q - m ≥ 3`. If the leave of an
`(M)*`-packing of `K_n` is a `(p, q)`-chain, there is an `(M)*`-packing (same cycle lengths)
whose leave is the edge-disjoint union of an `m`-cycle and a `(p+q-m)`-cycle, or an
`(m-p+2, 2p+q-m-2)`-chain. -/
theorem asym_2_4 (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {m p q : ℕ}
    (hpm : p ≤ m) (hpq : m + 3 ≤ p + q) (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      (IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∨
        IsChain (leave (completeEdges V) P') [m - p + 2, 2 * p + q - m - 2]) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  obtain ⟨x, c, y, hx, hy, hx2, hy2, hnd, hL⟩ := isChain_two_iff.1 hC
  rcases Nat.lt_or_ge p m with hlt | hge
  · obtain ⟨x1, x2, xr, rfl⟩ : ∃ x1 x2 xr, x = x1 :: x2 :: xr := by
      rcases x with _ | ⟨x1, _ | ⟨x2, xr⟩⟩
      · simp at hx2
      · simp at hx2
      · exact ⟨x1, x2, xr, rfl⟩
    obtain ⟨ya, v, w, yb, rfl, hya⟩ := split2 (y := y) (k := m - p - 1) (by omega)
    simp only [List.length_cons, List.length_append] at hx hy
    rcases yb with _ | ⟨yl, ybt⟩
    · simp only [List.length_nil] at hy; exfalso; omega
    obtain ⟨P', hP', hlen, h, hUP, hEqU⟩ := asym_2_4_core U hU hP hnd hL
    refine ⟨P', hP', hlen, ?_, hUP, hEqU⟩
    simp only [List.length_cons] at hy
    rcases h with h | h
    · left
      rwa [show xr.length + ya.length + 4 = m by omega,
        show ybt.length + 3 = p + q - m by omega] at h
    · right
      rw [h]
      refine isChain_two_iff.2 ⟨ya ++ [v, x1], c, (x2 :: xr).reverse ++ w :: yl :: ybt, ?_, ?_,
        ?_, ?_, ?_, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_reverse]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_reverse]; omega
      · exact nodup_of_count_le hnd (fun z => by
          simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]
          omega)
  · refine ⟨P, hP, rfl, Or.inl ?_, hU, EquivOn.refl⟩
    have h := chain2_isConnCyclePair hnd hx2 hy2 hL
    rw [hx, hy] at h
    rwa [show p + q - m = q by omega, show m = p by omega]

/-- **Asym Lemma 2.5, explicit form.** The leave is `(x1, x2, xr.., c) · (c, ya.., v, w, yb..)`
with `v = y_{m-p+1}`, `w = y_{m-p+2}` (`|ya| = m - p`). `o` is the vertex after `x2`
(`xr ++ [c] = o :: R'`), `yl` the vertex after `w` on the way back to `c`
(`yb ++ [c] = yl :: B`), and `o ≠ yl`. The `(x2, w)`-switch with origin `o` gives either an
`m`-cycle plus a `(p+q-m)`-cycle, or, when its terminus is `v`, the chain
`(ya.., v, x2, x1, c) · (c, x_{p-1}, …, x3, w, yb..)`. -/
theorem asym_2_5_core (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P)
    {x1 x2 c v w o yl : V} {xr R' ya yb B : List V}
    (hN : (x1 :: x2 :: (xr ++ c :: (ya ++ v :: w :: yb))).Nodup)
    (hR : xr ++ [c] = o :: R') (hB : yb ++ [c] = yl :: B) (hoyl : o ≠ yl)
    (hL : leave (completeEdges V) P =
      cyc ((x1 :: x2 :: xr) ++ [c]) ∪ cyc (c :: (ya ++ v :: w :: yb))) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      (IsConnCyclePair (leave (completeEdges V) P') (xr.length + ya.length + 3) (yb.length + 3) ∨
        leave (completeEdges V) P' =
          cyc ((ya ++ [v, x2, x1]) ++ [c]) ∪ cyc (c :: (xr.reverse ++ w :: yb))) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  have hRl : R'.length = xr.length := by
    have := congrArg List.length hR
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hBl : B.length = yb.length := by
    have := congrArg List.length hB
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have ho : o ∈ xr ++ [c] := by rw [hR]; simp
  have hyl : yl ∈ yb ++ [c] := by rw [hB]; simp
  -- distinct vertices
  have d_x1_x2 : x1 ≠ x2 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_c_v : c ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_c_w : c ≠ w := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x1_v : x1 ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x1_w : x1 ≠ w := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_w_x2 : w ≠ x2 := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x2_c : x2 ≠ c := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x2_v : x2 ≠ v := ne_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_w_c : w ≠ c := fun h => d_c_w h.symm
  have d_w_x1 : w ≠ x1 := fun h => d_x1_w h.symm
  have d_x2_x1 : x2 ≠ x1 := fun h => d_x1_x2 h.symm
  have d_x2_w : x2 ≠ w := fun h => d_w_x2 h.symm
  have d_v_x1 : v ≠ x1 := fun h => d_x1_v h.symm
  have d_v_x2 : v ≠ x2 := fun h => d_x2_v h.symm
  -- vertices off `xr ++ [c]` (the path from `o` to `c`) and off `yb ++ [c]`
  have m_x1 : x1 ∉ xr ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have m_x2 : x2 ∉ xr ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have m_v : v ∉ xr ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have m_w : w ∉ xr ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have k_x2 : x2 ∉ yb ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have k_v : v ∉ yb ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have k_w : w ∉ yb ++ [c] := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n_x2 : x2 ∉ c :: (ya ++ [v]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have n_w : w ∉ c :: (ya ++ [v]) := not_mem_of_count_le hN (fun z => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have d_x1_o : x1 ≠ o := fun h => m_x1 (h ▸ ho)
  have d_w_o : w ≠ o := fun h => m_w (h ▸ ho)
  have d_v_o : v ≠ o := fun h => m_v (h ▸ ho)
  have d_o_v : o ≠ v := fun h => d_v_o h.symm
  have d_o_w : o ≠ w := fun h => d_w_o h.symm
  have d_yl_v : yl ≠ v := fun h => k_v (h ▸ hyl)
  have d_yl_w : yl ≠ w := fun h => k_w (h ▸ hyl)
  have d_x2_yl : x2 ≠ yl := fun h => k_x2 (h ▸ hyl)
  have r_x2 : x2 ∉ o :: R' := by rw [← hR]; exact m_x2
  have r_v : v ∉ o :: R' := by rw [← hR]; exact m_v
  have r_w : w ∉ o :: R' := by rw [← hR]; exact m_w
  have b_x2 : x2 ∉ yl :: B := by rw [← hB]; exact k_x2
  have b_v : v ∉ yl :: B := by rw [← hB]; exact k_v
  have b_w : w ∉ yl :: B := by rw [← hB]; exact k_w
  -- the leave, edge by edge
  have hmL : ∀ e, e ∈ leave (completeEdges V) P ↔
      (e = s(c, x1) ∨ e = s(x1, x2) ∨ (e = s(x2, o) ∨ e ∈ pe (o :: R'))) ∨
        (e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, w) ∨ (e = s(w, yl) ∨ e ∈ pe (yl :: B))) := by
    intro e
    rw [hL, Finset.mem_union, mem_cyc_A, mem_cyc_B, hR, hB, pe_cons_cons, pe_cons_cons,
      List.mem_cons, List.mem_cons]
  -- the two paths of Lemma 2.3
  have hXeq : x2 :: o :: ((R' ++ ya) ++ [v, w]) = x2 :: (xr ++ c :: (ya ++ [v, w])) := by
    rw [show xr ++ c :: (ya ++ [v, w]) = (xr ++ [c]) ++ (ya ++ [v, w]) by simp, hR]
    simp
  have hpX : ∀ e, e ∈ pe (x2 :: o :: ((R' ++ ya) ++ [v, w])) ↔
      (e = s(x2, o) ∨ e ∈ pe (o :: R')) ∨ (e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, w)) := by
    intro e
    rw [hXeq, mem_pe_cons_app x2 xr c (ya ++ [v, w]), hR, pe_cons_cons, List.mem_cons,
      mem_pe_cons_app c ya v [w], pe_cons_cons, pe_single, List.mem_singleton]
  have hpY : ∀ e, e ∈ pe (x2 :: x1 :: (B.reverse ++ [yl, w])) ↔
      e = s(x2, x1) ∨ (e = s(w, yl) ∨ (e ∈ pe (yl :: B) ∨ e = s(c, x1))) := by
    intro e
    rw [pe_cons_cons, List.mem_cons,
      show x1 :: (B.reverse ++ [yl, w]) = (w :: yl :: (B ++ [x1])).reverse by simp, mem_pe_rev,
      pe_cons_cons, List.mem_cons, mem_pe_tail hB x1]
  have hL' : leave (completeEdges V) P =
      (pe (x2 :: o :: ((R' ++ ya) ++ [v, w])) ++
        pe (x2 :: x1 :: (B.reverse ++ [yl, w]))).toFinset := by
    ext e
    rw [List.mem_toFinset, List.mem_append, hpX, hpY, hmL, Sym2.eq_swap (a := x2) (b := x1)]
    tauto
  have hX : (x2 :: o :: ((R' ++ ya) ++ [v, w])).Nodup := by
    rw [hXeq]
    exact nodup_of_count_le hN (fun z => by
      simp only [List.count_cons, List.count_append, List.count_nil]; omega)
  have hY : (x2 :: x1 :: (B.reverse ++ [yl, w])).Nodup := by
    rw [show x2 :: x1 :: (B.reverse ++ [yl, w]) = x2 :: x1 :: ((yb ++ [c]).reverse ++ [w]) by
      rw [hB]; simp]
    exact nodup_of_count_le hN (fun z => by
      simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega)
  have hcard : (leave (completeEdges V) P).card = xr.length + ya.length + yb.length + 6 := by
    have hC : IsChain (leave (completeEdges V) P)
        [(x1 :: x2 :: xr).length + 1, (ya ++ v :: w :: yb).length + 1] :=
      isChain_two_iff.2 ⟨x1 :: x2 :: xr, c, ya ++ v :: w :: yb, rfl, rfl,
        by simp only [List.length_cons]; omega,
        by simp only [List.length_append, List.length_cons]; omega, hN, hL⟩
    have h := hC.card
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_append] at h
    omega
  have hE : (pe (x2 :: o :: ((R' ++ ya) ++ [v, w])) ++
      pe (x2 :: x1 :: (B.reverse ++ [yl, w]))).Nodup := by
    apply nodup_of_length_le_card
    rw [← hL', hcard]
    simp only [List.length_append, length_pe, List.length_cons, List.length_reverse,
      List.length_nil]
    omega
  by_cases ht : pairZ x2 w P o = v
  · obtain ⟨P', ⟨hP', hlen, -, hL2, -, -⟩, hUP, hEqU⟩ := asym_2_3_loc U hU hP (x0 := x2) (x1 := o) (xl := v) (xk := w)
      (y1 := x1) (yl := yl) (am := R' ++ ya) (bm := B.reverse) hX hY hE hL' hoyl
    rw [ht] at hL2
    refine ⟨P', hP', hlen, Or.inr ?_, hUP, hEqU⟩
    rw [hL2]
    ext e
    have hmA : e ∈ cyc ((ya ++ [v, x2, x1]) ++ [c]) ↔
        e ∈ pe (c :: (ya ++ [v])) ∨ e = s(v, x2) ∨ e = s(x2, x1) ∨ e = s(x1, c) := by
      rw [cyc_snoc, mem_cyc_split]
      simp only [List.cons_append, List.nil_append, pe_cons_cons, pe_single, List.mem_cons,
        List.not_mem_nil, or_false]
    have hmB : e ∈ cyc (c :: (xr.reverse ++ w :: yb)) ↔
        (e = s(w, o) ∨ e ∈ pe (o :: R')) ∨ (e = s(w, yl) ∨ e ∈ pe (yl :: B)) := by
      rw [mem_cyc_split, show c :: (xr.reverse ++ [w]) = (xr ++ [c]).reverse ++ [w] by simp,
        mem_pe_rev_snoc, hR, hB, pe_cons_cons, List.mem_cons, pe_cons_cons, List.mem_cons]
    have nF1 : s(w, o) ∉ leave (completeEdges V) P := by
      rw [hmL]
      rintro ((h | h | h | h) | (h | h | h | h))
      · exact s_ne_of d_w_c d_w_x1 h
      · exact s_ne_of d_w_x1 d_w_x2 h
      · exact s_ne_of d_w_x2 d_w_o h
      · exact s_not_mem_pe r_w h
      · exact s_not_mem_pe n_w h
      · exact s_ne_of' d_o_v d_o_w h
      · exact s_ne_of' d_o_w hoyl h
      · exact s_not_mem_pe b_w h
    have nF2 : s(x2, v) ∉ leave (completeEdges V) P := by
      rw [hmL]
      rintro ((h | h | h | h) | (h | h | h | h))
      · exact s_ne_of d_x2_c d_x2_x1 h
      · exact s_ne_of' d_v_x1 d_v_x2 h
      · exact s_ne_of' d_v_x2 d_v_o h
      · exact s_not_mem_pe r_x2 h
      · exact s_not_mem_pe n_x2 h
      · exact s_ne_of d_x2_v d_x2_w h
      · exact s_ne_of d_x2_w d_x2_yl h
      · exact s_not_mem_pe b_x2 h
    rw [mem_symmDiff4, Finset.mem_union, hmA, hmB, Sym2.eq_swap (a := w) (b := v),
      Sym2.eq_swap (a := v) (b := x2), Sym2.eq_swap (a := x2) (b := x1),
      Sym2.eq_swap (a := x1) (b := c)]
    exact prop_a25 (hmL e) (by rintro rfl; exact nF1) (by rintro rfl; exact nF2)
      (by rintro rfl; exact s_ne_of' d_x1_x2 d_x1_o)
      (by rintro rfl; exact s_ne_of d_x1_x2 d_x1_o)
      (by rintro h rfl; exact s_not_mem_pe r_x2 h)
      (by rintro h rfl; exact s_not_mem_pe n_x2 h)
      (by rintro rfl; exact s_ne_of d_w_x2 d_w_o)
      (by rintro h rfl; exact s_not_mem_pe b_x2 h)
      (by rintro rfl; exact s_ne_of d_c_v d_c_w)
      (by rintro rfl; exact s_ne_of d_x1_v d_x1_w)
      (by rintro h rfl; exact s_not_mem_pe r_v h)
      (by rintro h rfl; exact s_not_mem_pe' n_w h)
      (by rintro rfl; exact s_ne_of' d_yl_v d_yl_w)
      (by rintro h rfl; exact s_not_mem_pe b_v h)
  · obtain ⟨P', ⟨hP', hlen, -, h, hdeg⟩, hUP, hEqU⟩ := asym_2_3_pair_loc U hU hP (x0 := x2) (x1 := o) (xl := v) (xk := w)
      (y1 := x1) (yl := yl) (am := R' ++ ya) (bm := B.reverse) hX hY hE hL' hoyl ht
    refine ⟨P', hP', hlen, Or.inl ?_, hUP, hEqU⟩
    rw [show (R' ++ ya).length + 3 = xr.length + ya.length + 3 by
        simp only [List.length_append]; omega,
      show B.reverse.length + 3 = yb.length + 3 by simp only [List.length_reverse]; omega] at h
    obtain ⟨z, hz⟩ := (chain2_isConnCyclePair (x := x1 :: x2 :: xr) (c := c) (y := ya ++ v :: w :: yb) hN
      (by simp only [List.length_cons, List.length_append]; omega) (by simp only [List.length_cons, List.length_append]; omega) hL).exists_deg_four
    exact h.toConn_of_deg_four (hdeg z hz)

/-- **Asym Lemma 2.5** (`n` odd). Let `p ≤ m` and `p + q - m ≥ 3`. If the leave of an
`(M)*`-packing of `K_n` is a `(p, q)`-chain, there is an `(M)*`-packing (same cycle lengths)
whose leave is the edge-disjoint union of an `m`-cycle and a `(p+q-m)`-cycle, or an
`(m-p+4, 2p+q-m-4)`-chain. -/
theorem asym_2_5 (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {m p q : ℕ}
    (hpm : p ≤ m) (hpq : m + 3 ≤ p + q) (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      (IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∨
        IsChain (leave (completeEdges V) P') [m - p + 4, 2 * p + q - m - 4]) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  obtain ⟨x, c, y, hx, hy, hx2, hy2, hnd, hL⟩ := isChain_two_iff.1 hC
  by_cases hqm : q = m
  · refine ⟨P, hP, rfl, Or.inl ?_, hU, EquivOn.refl⟩
    have h := chain2_isConnCyclePair hnd hx2 hy2 hL
    rw [hx, hy] at h
    rw [show p + q - m = p by omega, ← hqm]
    exact IsConnCyclePair.swap h
  obtain ⟨x1, x2, xr, rfl⟩ : ∃ x1 x2 xr, x = x1 :: x2 :: xr := by
    rcases x with _ | ⟨x1, _ | ⟨x2, xr⟩⟩
    · simp at hx2
    · simp at hx2
    · exact ⟨x1, x2, xr, rfl⟩
  obtain ⟨ya, v, w, yb, rfl, hya⟩ := split2 (y := y) (k := m - p) (by omega)
  simp only [List.length_cons, List.length_append] at hx hy
  obtain ⟨o, R', hR⟩ : ∃ o R', xr ++ [c] = o :: R' := by
    rcases h : xr ++ [c] with _ | ⟨o, R'⟩
    · simp at h
    · exact ⟨o, R', rfl⟩
  obtain ⟨yl, B, hB⟩ : ∃ yl B, yb ++ [c] = yl :: B := by
    rcases h : yb ++ [c] with _ | ⟨yl, B⟩
    · simp at h
    · exact ⟨yl, B, rfl⟩
  have hoyl : o ≠ yl := by
    intro hoy
    rcases xr with _ | ⟨a, t⟩
    · simp only [List.nil_append, List.cons.injEq] at hR
      rcases yb with _ | ⟨b, t'⟩
      · apply hqm
        simp only [List.length_nil] at hx hy
        omega
      · simp only [List.cons_append, List.cons.injEq] at hB
        have hcb : c ≠ b := ne_of_count_le hnd (fun z => by
          simp only [List.count_cons, List.count_append, List.count_nil]; omega)
        exact hcb (hR.1.trans (hoy.trans hB.1.symm))
    · simp only [List.cons_append, List.cons.injEq] at hR
      have hyl : yl ∈ yb ++ [c] := by rw [hB]; simp
      have ha : a ∉ yb ++ [c] := not_mem_of_count_le hnd (fun z => by
        simp only [List.count_cons, List.count_append, List.count_nil]; omega)
      exact ha (by rw [hR.1, hoy]; exact hyl)
  obtain ⟨P', hP', hlen, h, hUP, hEqU⟩ := asym_2_5_core U hU hP hnd hR hB hoyl hL
  refine ⟨P', hP', hlen, ?_, hUP, hEqU⟩
  rcases h with h | h
  · left
    rwa [show xr.length + ya.length + 3 = m by omega,
      show yb.length + 3 = p + q - m by omega] at h
  · right
    rw [h]
    refine isChain_two_iff.2 ⟨ya ++ [v, x2, x1], c, xr.reverse ++ w :: yb, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, List.length_cons, List.length_reverse]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, List.length_cons, List.length_reverse]; omega
    · exact nodup_of_count_le hnd (fun z => by
        simp only [List.count_cons, List.count_append, List.count_reverse, List.count_nil]
        omega)

end A2425

section A2628

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.6** (`n` odd). Let `m` be odd, `p ≤ m`, `p + q - m ≥ 3`. If the leave of an
`(M)*`-packing of `K_n` is a `(p, q)`-chain, there is an `(M)*`-packing (same cycle lengths)
whose leave is the edge-disjoint union of an `m`-cycle and a `(p+q-m)`-cycle.
The paper's sequence `p, p2, …` (2.4 for odd `pᵢ`, 2.5 for even) is the induction; it reaches
`m` because `μ(p) = m - p` (odd `p`) or `p - 3` (even `p`) drops at each step. -/
theorem asym_2_6 (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {m p q : ℕ}
    (hm : m % 2 = 1) (hpm : p ≤ m) (hpq : m + 3 ≤ p + q)
    (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  suffices H : ∀ n (P : List (List V)) (p q : ℕ), (if p % 2 = 1 then m - p else p - 3) ≤ n →
      IsPacking (completeEdges V) P → LeaveIn U P → p ≤ m → m + 3 ≤ p + q →
      IsChain (leave (completeEdges V) P) [p, q] →
      ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
        P'.map List.length = P.map List.length ∧
        IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∧
        LeaveIn U P' ∧ EquivOff U P P' from
    H _ P p q le_rfl hP hU hpm hpq hC
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih P p q hμ hP hU hpm hpq hC
  have hp3 := (chain_ge3 hC).1
  by_cases hpe : p = m
  · refine ⟨P, hP, rfl, ?_, hU, EquivOn.refl⟩
    rw [← hpe, show p + q - p = q by omega]
    exact isConnCyclePair_of_chain hC
  rcases Nat.mod_two_eq_zero_or_one p with hev | hod
  · rw [if_neg (show ¬ (p % 2 = 1) by omega)] at hμ
    obtain ⟨P', hP', hl', h | h, hU', hE'⟩ := asym_2_5 U hU hP hpm hpq hC
    · exact ⟨P', hP', hl', h, hU', hE'⟩
    · obtain ⟨P'', hP'', hl'', h', hU'', hE''⟩ := ih (m - (m - p + 4)) (by omega) P' (m - p + 4)
        (2 * p + q - m - 4) (le_of_eq (if_pos (by omega))) hP' hU' (by omega) (by omega) h
      refine ⟨P'', hP'', hl''.trans hl', ?_, hU'', hE'.trans hE''⟩
      rwa [show m - p + 4 + (2 * p + q - m - 4) - m = p + q - m by omega] at h'
  · rw [if_pos hod] at hμ
    obtain ⟨P', hP', hl', h | h, hU', hE'⟩ := asym_2_4 U hU hP hpm hpq hC
    · exact ⟨P', hP', hl', h, hU', hE'⟩
    · obtain ⟨P'', hP'', hl'', h', hU'', hE''⟩ := ih (m - p + 2 - 3) (by omega) P' (m - p + 2)
        (2 * p + q - m - 2) (le_of_eq (if_neg (by omega))) hP' hU' (by omega) (by omega) h
      refine ⟨P'', hP'', hl''.trans hl', ?_, hU'', hE'.trans hE''⟩
      rwa [show m - p + 2 + (2 * p + q - m - 2) - m = p + q - m by omega] at h'

/-- **Asym Lemma 2.7** (`n` odd), `U`-local form. -/
theorem asym_2_7 (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {m p q : ℕ}
    (hp : p % 2 = 0) (hpm : p ≤ m) (hpq : m + 3 ≤ p + q)
    (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  swap
  · exact asym_2_6 U hU hP hm hpm hpq hC
  suffices H : ∀ n (P : List (List V)) (p q : ℕ),
      (if m + 4 ≤ 2 * p then 2 * m - 2 * p else 2 * p - 6) ≤ n → p % 2 = 0 →
      IsPacking (completeEdges V) P → LeaveIn U P → p ≤ m → m + 3 ≤ p + q →
      IsChain (leave (completeEdges V) P) [p, q] →
      ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
        P'.map List.length = P.map List.length ∧
        IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∧
        LeaveIn U P' ∧ EquivOff U P P' from
    H _ P p q le_rfl hp hP hU hpm hpq hC
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih P p q hμ hp hP hU hpm hpq hC
  have hp3 := (chain_ge3 hC).1
  by_cases hpe : p = m
  · refine ⟨P, hP, rfl, ?_, hU, EquivOn.refl⟩
    rw [← hpe, show p + q - p = q by omega]
    exact isConnCyclePair_of_chain hC
  by_cases hbig : m + 4 ≤ 2 * p
  · rw [if_pos hbig] at hμ
    obtain ⟨P', hP', hl', h | h, hU', hE'⟩ := asym_2_4 U hU hP hpm hpq hC
    · exact ⟨P', hP', hl', h, hU', hE'⟩
    · obtain ⟨P'', hP'', hl'', h', hU'', hE''⟩ := ih (2 * (m - p + 2) - 6) (by omega) P'
        (m - p + 2) (2 * p + q - m - 2) (le_of_eq (if_neg (by omega))) (by omega) hP' hU'
        (by omega) (by omega) h
      refine ⟨P'', hP'', hl''.trans hl', ?_, hU'', hE'.trans hE''⟩
      rwa [show m - p + 2 + (2 * p + q - m - 2) - m = p + q - m by omega] at h'
  · rw [if_neg hbig] at hμ
    obtain ⟨P', hP', hl', h | h, hU', hE'⟩ := asym_2_5 U hU hP hpm hpq hC
    · exact ⟨P', hP', hl', h, hU', hE'⟩
    · obtain ⟨P'', hP'', hl'', h', hU'', hE''⟩ := ih (2 * m - 2 * (m - p + 4)) (by omega) P'
        (m - p + 4) (2 * p + q - m - 4) (le_of_eq (if_pos (by omega))) (by omega) hP' hU'
        (by omega) (by omega) h
      refine ⟨P'', hP'', hl''.trans hl', ?_, hU'', hE'.trans hE''⟩
      rwa [show m - p + 4 + (2 * p + q - m - 4) - m = p + q - m by omega] at h'

/-- 2.6 or 2.7, whichever applies: `m` odd or `p` even. -/
theorem asym_2_67 (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {m p q : ℕ}
    (hpar : m % 2 = 1 ∨ p % 2 = 0) (hpm : p ≤ m) (hpq : m + 3 ≤ p + q)
    (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsConnCyclePair (leave (completeEdges V) P') m (p + q - m) ∧
      LeaveIn U P' ∧ EquivOff U P P' :=
  hpar.elim (fun h => asym_2_6 U hU hP h hpm hpq hC) (fun h => asym_2_7 U hU hP h hpm hpq hC)

theorem a28_cases {p q m1 m2 : ℕ} (hs : m1 + m2 = p + q)
    (hodd : p % 2 = 1 → q % 2 = 1 → m1 % 2 = 1 ∧ m2 % 2 = 1) :
    (p ≤ m1 ∧ (m1 % 2 = 1 ∨ p % 2 = 0)) ∨ (p ≤ m2 ∧ (m2 % 2 = 1 ∨ p % 2 = 0)) ∨
      (q ≤ m1 ∧ (m1 % 2 = 1 ∨ q % 2 = 0)) ∨ (q ≤ m2 ∧ (m2 % 2 = 1 ∨ q % 2 = 0)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · omega
  · omega
  · omega
  · have := hodd hp hq
    omega

/-- **Asym Lemma 2.8, leave form**, `U`-local. -/
theorem asym_2_8_pair (U : Set V) {P : List (List V)} (hU : LeaveIn U P)
    (hP : IsPacking (completeEdges V) P) {p q m1 m2 : ℕ}
    (h1 : 3 ≤ m1) (h2 : 3 ≤ m2) (hs : m1 + m2 = p + q)
    (hodd : p % 2 = 1 → q % 2 = 1 → m1 % 2 = 1 ∧ m2 % 2 = 1)
    (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsCyclePair (leave (completeEdges V) P') m1 m2 ∧
      LeaveIn U P' ∧ EquivOff U P P' := by
  have hC' := isChain_swap hC
  rcases a28_cases hs hodd with ⟨hle, hpar⟩ | ⟨hle, hpar⟩ | ⟨hle, hpar⟩ | ⟨hle, hpar⟩
  · obtain ⟨P', hP', hl, h, hU', hE'⟩ := asym_2_67 U hU hP hpar hle (by omega) hC
    exact ⟨P', hP', hl, by rw [show p + q - m1 = m2 by omega] at h; exact h.toCyclePair, hU', hE'⟩
  · obtain ⟨P', hP', hl, h, hU', hE'⟩ := asym_2_67 U hU hP hpar hle (by omega) hC
    exact ⟨P', hP', hl, by rw [show p + q - m2 = m1 by omega] at h; exact h.swap.toCyclePair, hU', hE'⟩
  · obtain ⟨P', hP', hl, h, hU', hE'⟩ := asym_2_67 U hU hP hpar hle (by omega) hC'
    exact ⟨P', hP', hl, by rw [show q + p - m1 = m2 by omega] at h; exact h.toCyclePair, hU', hE'⟩
  · obtain ⟨P', hP', hl, h, hU', hE'⟩ := asym_2_67 U hU hP hpar hle (by omega) hC'
    exact ⟨P', hP', hl, by rw [show q + p - m2 = m1 by omega] at h; exact h.swap.toCyclePair, hU', hE'⟩

end A2628

end CL

section A28Loc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.8**, V's `U`-local form (`n` odd): `m1, m2 ≥ 3`, `m1 + m2 = p + q`, `m1`,
`m2` both odd if `p`, `q` are both odd, and the leave of `P` is a `(p, q)`-chain inside `U`.
Then there is an `(M, m1, m2)*`-decomposition `Q ++ [D₁, D₂]` of `K_V`, equivalent to `P` off
`U`, with `D₁`, `D₂` inside `U` (the shape of `asym_2_9_local`). -/
theorem asym_2_8_local (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {p q m1 m2 : ℕ}
    (h1 : 3 ≤ m1) (h2 : 3 ≤ m2) (hs : m1 + m2 = p + q)
    (hodd : p % 2 = 1 → q % 2 = 1 → m1 % 2 = 1 ∧ m2 % 2 = 1)
    (hC : IsChain (leave (completeEdges V) P) [p, q]) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m1 ∧ D₂.length = m2 ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q := by
  obtain ⟨P', hP', hl, ⟨c, d, hc, hd, hcl, hdl, hcd, hL⟩, hU', hE'⟩ :=
    CL.asym_2_8_pair U hU hP h1 h2 hs hodd hC
  refine ⟨P', c, d, CL.decomp_of_leave_pair hP' hc hd hcd hL, hl, hcl, hdl,
    Loc.mem_of_leaveIn hU' hc fun e he => ?_, Loc.mem_of_leaveIn hU' hd fun e he => ?_, hE'⟩
  · rw [hL]; exact Finset.mem_union_left _ (mem_cyc.2 he)
  · rw [hL]; exact Finset.mem_union_right _ (mem_cyc.2 he)

end A28Loc

end Alspach
