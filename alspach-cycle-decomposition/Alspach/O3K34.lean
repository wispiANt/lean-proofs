module

public import Alspach.O3KBase

@[expose] public section

/-!
# O3K, part 2: V Lemmas 33 and 34 (`33kChain`, `Two3sAndAk`), either parity

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, §5.3. A packing (form `b`, `O3KBase`) whose
leave is two triangles `T₁`, `T₂` and a `k`-cycle `C` extends to an `(M, 3, k + 3)`-decomposition:
* `l33` (V Lemma 33): `T₁ ∩ T₂ = {x}`, `T₂ ∩ C = {y}`, `T₁ ∩ C = ∅`. The `(w, z)`-switch with
  origin `x` (`w ∈ T₁ - x`, `z` the neighbour of `y` on `C`). Terminus `a` (third vertex of
  `T₁`): leave = `(x, y, z)` + a `(k+3)`-cycle; terminus a neighbour of `z` on `C`: leave =
  `T₂` + a `(k+3)`-cycle.
* `l34` (V Lemma 34): `|T₁ ∩ C|, |T₂ ∩ C| ≤ 1`, `k ≤ n - 4`, and `T₁ ∩ T₂ ≠ ∅` if `k = n - 4`.
  The paper's three cases by `Δ(L)`, split here by which pairs meet:
  none meet: Asym 3.1 Case 1 (`case1G`); one pair: V Lemma 26 (`pair1`); a chain: Lemma 33;
  `T₁`, `T₂` both meet `C` at different vertices (Case 2, `l34c`): an isolated vertex `z`, the
  `(w, z)`-switch at `w ∈ T₁ ∩ C`; all three at one vertex (Case 3, `l34d`): the
  `(w, x)`-switch, `x ∈ T₂`.
Each new leave is identified by `new_leave` (contained in the new cycles, same size), the
inclusion by propositional bookkeeping of edges (`tauto`).
-/

namespace Alspach

namespace O3K

open Finset

section Lists

variable {V : Type*} [DecidableEq V]

theorem mem_cyc_cons' (y : V) (l : List V) {e : Sym2 V} :
    e ∈ cyc (y :: l) ↔ e ∈ pe (y :: (l ++ [y])) := by
  rw [mem_cyc, cycleEdges_cons]

theorem not_mem_cyc_of {c : List V} {u v : V} (hu : u ∉ c) : s(u, v) ∉ cyc c := fun h =>
  hu (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _))

theorem not_mem_cyc_of' {c : List V} {u v : V} (hv : v ∉ c) : s(u, v) ∉ cyc c := fun h =>
  hv (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_right _ _))

theorem cycs2 (c d : List V) : cycs [c, d] = cyc c ∪ cyc d := by
  simp only [cycs_cons, cycs_nil, Finset.union_empty]

theorem cycs3' (c d f : List V) : cycs [c, d, f] = cyc c ∪ cyc d ∪ cyc f := by
  simp only [cycs_cons, cycs_nil, Finset.union_empty, Finset.union_assoc]

/-- A triangle read from a vertex `x`. -/
theorem tri_at {T : List V} (hT : IsCycleList T) (hl : T.length = 3) {x : V} (hx : x ∈ T) :
    ∃ w a, x ≠ w ∧ x ≠ a ∧ w ≠ a ∧ (∀ v, v ∈ T ↔ v = x ∨ v = w ∨ v = a) ∧
      cyc T = cyc [x, w, a] := by
  obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hx
  have hlt : t.length = 2 := by
    have := congrArg List.length hk
    simp only [List.length_rotate, List.length_cons] at this
    omega
  obtain ⟨w, a, rfl⟩ : ∃ w a, t = [w, a] := by
    match t, hlt with
    | [w, a], _ => exact ⟨w, a, rfl⟩
  have hp : [x, w, a].Perm T := by rw [← hk]; exact List.rotate_perm T k
  have hnd : [x, w, a].Nodup := hp.nodup_iff.2 hT.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  refine ⟨w, a, hnd.1.1, hnd.1.2, hnd.2, fun v => ?_, by rw [← cyc_rotate T k, hk]⟩
  rw [← hp.mem_iff]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- A cycle through `y`, written `y :: z :: r :: m`. -/
theorem cyc_head {c : List V} (hc : IsCycleList c) {y : V} (hy : y ∈ c) :
    ∃ z r m, IsCycleList (y :: z :: r :: m) ∧ cyc (y :: z :: r :: m) = cyc c ∧
      (y :: z :: r :: m).Perm c := by
  obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hy
  have hc' : IsCycleList (y :: t) := by rw [← hk]; exact (isCycleList_rotate k).2 hc
  have h3 := hc'.2
  rcases t with _ | ⟨z, _ | ⟨r, m⟩⟩
  · simp at h3
  · simp at h3
  · exact ⟨z, r, m, hc', by rw [← hk, cyc_rotate], by rw [← hk]; exact List.rotate_perm c k⟩

/-- A cycle through the edge `v w`, written `v :: w :: r :: m`. -/
theorem cyc_edge {c : List V} (hc : IsCycleList c) {v w : V} (h : s(v, w) ∈ cyc c) :
    ∃ r m, IsCycleList (v :: w :: r :: m) ∧ cyc (v :: w :: r :: m) = cyc c ∧
      (v :: w :: r :: m).Perm c := by
  obtain ⟨m, c', h1, h2, h3⟩ := cyc_adj hc h
  obtain ⟨r, m', hrm⟩ : ∃ r m', m ++ [c'] = r :: m' := by
    rcases m with _ | ⟨r, m⟩
    · exact ⟨c', [], rfl⟩
    · exact ⟨r, m ++ [c'], rfl⟩
  rw [hrm] at h1 h2 h3
  exact ⟨r, m', h1, h2, h3⟩

/-- The neighbours of the second vertex of `y :: z :: r :: m` are `y` and `r`. -/
theorem nbr_snd {y z r v : V} {m : List V} (hc : IsCycleList (y :: z :: r :: m))
    (h : s(z, v) ∈ cyc (y :: z :: r :: m)) : v = y ∨ v = r := by
  have hnd := hc.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [mem_cyc_cons', List.cons_append, List.cons_append, pe_cons_cons, pe_cons_cons,
    List.mem_cons, List.mem_cons] at h
  rcases h with h | h | h
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1.symm hnd.1.1
    · exact Or.inl h2
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact absurd h1 hnd.2.1.1
  · have hz := mem_of_mem_pe h (Sym2.mem_mk_left _ _)
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz | hz
    · exact absurd hz hnd.2.1.1
    · exact absurd hz hnd.2.1.2
    · exact absurd hz.symm hnd.1.1

end Lists

set_option hygiene false in
/-- Closes `e ∈ cycs target` from `he : e ∈ L Δ {a, b, c, d}` once both sides are unfolded to
explicit edges and shared `pe` atoms. -/
macro "leave_close" : tactic => `(tactic| (
  rcases he with ⟨h, hn⟩ | ⟨hnot, h⟩ <;> (repeat' rcases (h : _ ∨ _) with h | h) <;>
  first
  | (simp only [h, eq_self_iff_true, true_or, or_true]; done)
  | (exfalso; simp only [h, eq_self_iff_true, not_true_eq_false, false_and, and_false] at hn)
  | (exfalso; simp only [h, eq_self_iff_true, true_or, or_true, not_true_eq_false] at hnot)))

section L33

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **V Lemma 33** (`33kChain`), either parity: the leave of `P` is two triangles `T₁`, `T₂` and a
cycle `C` with `T₁ ∩ T₂ = {x}`, `T₂ ∩ C = {y}` and `T₁ ∩ C = ∅`. Then there is an
`(M, 3, |C| + 3)`-decomposition. -/
theorem l33 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3) (hT2 : IsCycleList T2)
    (hT2l : T2.length = 3) (hC : IsCycleList C)
    (hL : evenLeave F P = cyc T1 ∪ cyc T2 ∪ cyc C) (hcard : (evenLeave F P).card = C.length + 6)
    {x y : V} (hx1 : x ∈ T1) (hx2 : x ∈ T2) (hy2 : y ∈ T2) (hyC : y ∈ C)
    (h12 : ∀ p, p ∈ T1 → p ∈ T2 → p = x) (h2C : ∀ p, p ∈ T2 → p ∈ C → p = y)
    (h1C : ∀ p ∈ T1, p ∉ C) : Gl b P 3 (C.length + 3) := by
  have hxy : x ≠ y := fun h => h1C x hx1 (h ▸ hyC)
  obtain ⟨w, a, hxw, hxa, hwa, hT1m, hT1c⟩ := tri_at hT1 hT1l hx1
  obtain ⟨t, hxt, hyt, hT2m, hT2c⟩ := tri_norm hT2 hT2l hx2 hy2 hxy
  obtain ⟨z, r, m, hC', hCc, hCp⟩ := cyc_head hC hyC
  have hCm : ∀ v, v ∈ C ↔ v ∈ y :: z :: r :: m := fun v => hCp.mem_iff.symm
  have hClen : C.length = m.length + 3 := by rw [← hCp.length_eq]; simp
  have hxC : x ∉ y :: z :: r :: m := fun h => h1C x hx1 ((hCm x).2 h)
  have hwC : w ∉ y :: z :: r :: m := fun h => h1C w ((hT1m w).2 (Or.inr (Or.inl rfl))) ((hCm w).2 h)
  have haC : a ∉ y :: z :: r :: m := fun h =>
    h1C a ((hT1m a).2 (Or.inr (Or.inr rfl))) ((hCm a).2 h)
  have htC : t ∉ y :: z :: r :: m := fun h =>
    hyt (h2C t ((hT2m t).2 (Or.inr (Or.inr rfl))) ((hCm t).2 h)).symm
  have hwT2 : w ∉ T2 := fun h => hxw (h12 w ((hT1m w).2 (Or.inr (Or.inl rfl))) h).symm
  have haT2 : a ∉ T2 := fun h => hxa (h12 a ((hT1m a).2 (Or.inr (Or.inr rfl))) h).symm
  have hw2 : w ≠ y ∧ w ≠ t := ⟨fun h => hwT2 ((hT2m w).2 (Or.inr (Or.inl h))),
    fun h => hwT2 ((hT2m w).2 (Or.inr (Or.inr h)))⟩
  have ha2 : a ≠ y ∧ a ≠ t := ⟨fun h => haT2 ((hT2m a).2 (Or.inr (Or.inl h))),
    fun h => haT2 ((hT2m a).2 (Or.inr (Or.inr h)))⟩
  have hCn := hC'.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hCn hxC hwC haC htC
  obtain ⟨⟨hyz, hyr, hym⟩, ⟨hzr, hzm⟩, hrm, hmn⟩ := hCn
  rw [hT1c, hT2c, ← hCc] at hL
  rw [hClen] at hcard ⊢
  have hT1' : IsCycleList [x, w, a] := tri_isCycle hxw hxa hwa
  have hT2' : IsCycleList [x, y, t] := tri_isCycle hxy hxt hyt
  have hwz : w ≠ z := hwC.2.1
  have hZ : InZ (evenLeave F P) w z x := by
    refine ⟨hxw, fun h => hxC.2.1 h, Or.inl ⟨?_, ?_⟩⟩
    · rw [hL, Sym2.eq_swap]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
        rw [mem_cyc_tri]; exact Or.inl rfl))
    · rw [hL]
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨not_mem_cyc_of ?_, not_mem_cyc_of ?_⟩, not_mem_cyc_of' ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hxC.2.1 h.symm, fun h => hwz h.symm, fun h => haC.2.1 h.symm⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hxC.2.1 h.symm, fun h => hyz h.symm, fun h => htC.2.1 h.symm⟩
      · simp only [List.mem_cons, not_or]
        exact hxC
  obtain ⟨F', P', v, hP', hlen, hZv, hvx, hL', -, -⟩ := sw hP hwz hZ
  obtain ⟨hvw, hvz, hxor⟩ := hZv
  have hc' := card_eq hP hP' hlen
  rcases hxor with ⟨h1, -⟩ | ⟨h1, -⟩
  · -- terminus `a`: leave `(x, y, z)` and `y t x a z r m`
    have hv : v = a := by
      rw [hL] at h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · have h2 := ((mem_cyc_tri' hT1' rfl).1 h1).2 v (Sym2.mem_mk_right _ _)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h2 | h2 | h2
          · exact absurd h2 hvx
          · exact absurd h2 hvw
          · exact h2
        · exact absurd h1 (not_mem_cyc_of (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨fun h => hxw h.symm, hw2.1, hw2.2⟩))
      · exact absurd h1 (not_mem_cyc_of (by simp only [List.mem_cons, not_or]; exact hwC))
    subst v
    have hB : IsCycleList (y :: t :: x :: a :: z :: r :: m) := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨hyt, hxy.symm, ha2.1.symm, hyz, hyr, hym⟩, ⟨hxt.symm, ha2.2.symm, htC.2.1, htC.2.2.1,
        htC.2.2.2⟩, ⟨hxa, hxC.2.1, hxC.2.2.1, hxC.2.2.2⟩, ⟨haC.2.1, haC.2.2.1, haC.2.2.2⟩,
        ⟨hzr, hzm⟩, hrm, hmn⟩
    have hA : IsCycleList [x, y, z] := tri_isCycle hxy hxC.2.1 hyz
    have hsub : evenLeave F' P' ⊆ cycs [[x, y, z], y :: t :: x :: a :: z :: r :: m] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append, pe_cons_cons,
        pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, hnd⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] <;> omega)
    have h := fin2 hP' hA hB (A31.disj_of_nodup2 hnd) (by rw [hL2, cycs2])
    exact (h.of hlen).congr rfl (by simp only [List.length_cons, List.length_nil] <;> omega)
  · -- terminus a neighbour `v` of `z` on `C`: leave `T₂` and `v w a x z r' m'`
    have hzT1 : z ∉ [x, w, a] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hxC.2.1 h.symm, fun h => hwz h.symm, fun h => haC.2.1 h.symm⟩
    have hzT2 : z ∉ [x, y, t] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hxC.2.1 h.symm, fun h => hyz h.symm, fun h => htC.2.1 h.symm⟩
    have hzv : s(v, z) ∈ cyc (y :: z :: r :: m) := by
      rw [hL] at h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · exact absurd h1 (not_mem_cyc_of hzT1)
        · exact absurd h1 (not_mem_cyc_of hzT2)
      · rw [Sym2.eq_swap]; exact h1
    obtain ⟨r', m', hC2, hC2c, hC2p⟩ := cyc_edge hC' hzv
    have hm' : m'.length = m.length := by
      have := hC2p.length_eq
      simp only [List.length_cons] at this
      omega
    have hC2m : ∀ u, u ∈ v :: z :: r' :: m' ↔ u ∈ y :: z :: r :: m := fun u => hC2p.mem_iff
    have hxC2 : x ∉ v :: z :: r' :: m' := fun h => by
      rw [hC2m] at h; simp only [List.mem_cons] at h; tauto
    have hwC2 : w ∉ v :: z :: r' :: m' := fun h => by
      rw [hC2m] at h; simp only [List.mem_cons] at h; tauto
    have haC2 : a ∉ v :: z :: r' :: m' := fun h => by
      rw [hC2m] at h; simp only [List.mem_cons] at h; tauto
    have hyC2 : y ∈ v :: z :: r' :: m' := (hC2m y).2 (by simp)
    have hCn2 := hC2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hCn2 hxC2 hwC2 haC2
    obtain ⟨⟨hvz', hvr', hvm'⟩, ⟨hzr', hzm'⟩, hrm', hmn'⟩ := hCn2
    rw [← hC2c] at hL
    have hB : IsCycleList (v :: w :: a :: x :: z :: r' :: m') := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨hvw, fun h => haC2.1 h.symm, fun h => hxC2.1 h.symm, hvz', hvr', hvm'⟩,
        ⟨hwa, fun h => hxw h.symm, hwC2.2.1, hwC2.2.2.1, hwC2.2.2.2⟩,
        ⟨hxa.symm, haC2.2.1, haC2.2.2.1, haC2.2.2.2⟩, ⟨hxC2.2.1, hxC2.2.2.1, hxC2.2.2.2⟩,
        ⟨hzr', hzm'⟩, hrm', hmn'⟩
    have hsub : evenLeave F' P' ⊆ cycs [[x, y, t], v :: w :: a :: x :: z :: r' :: m'] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append, pe_cons_cons,
        pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, hnd⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] <;> omega)
    have h := fin2 hP' hT2' hB (A31.disj_of_nodup2 hnd) (by rw [hL2, cycs2])
    exact (h.of hlen).congr rfl (by simp only [List.length_cons, List.length_nil] <;> omega)

end L33

section L34

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Exactly one pair of the three cycles meets, in one vertex `p`: V Lemma 26 (two components,
one vertex of degree 4). -/
theorem pair1 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {Z X Y : List V} (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hL : evenLeave F P = cyc Z ∪ cyc X ∪ cyc Y)
    (hcard : (evenLeave F P).card = Z.length + X.length + Y.length)
    (hZX : ∀ a ∈ Z, a ∉ X) (hZY : ∀ a ∈ Z, a ∉ Y) {p : V} (hpX : p ∈ X) (hpY : p ∈ Y)
    (hXY : ∀ a, a ∈ X → a ∈ Y → a = p) {m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hm : Z.length + X.length + Y.length = m₁ + m₂) : Gl b P m₁ m₂ := by
  have hLc : evenLeave F P = cycs [Z, X, Y] := by rw [hL, cycs3']
  have hnd : (edgesOf [Z, X, Y]).Nodup :=
    (RG.eq_of_sub_card (L := evenLeave F P) (l := edgesOf [Z, X, Y])
      (by rw [hLc]; exact fun e he => he)
      (by rw [length_edgesOf, hcard]; simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega)).2
  have hcy : ∀ c ∈ [Z, X, Y], IsCycleList c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  have hdeg : ∀ v, deg (evenLeave F P) v = 2 * ((if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0)) := fun v => by
    rw [hLc]; exact A31.deg3 hcy hnd v
  have hpZ : p ∉ Z := fun h => hZX p h hpX
  have hw : deg (evenLeave F P) p = 4 := by rw [hdeg, if_neg hpZ, if_pos hpX, if_pos hpY]
  have h02 : ∀ v, v ≠ p → deg (evenLeave F P) v = 0 ∨ deg (evenLeave F P) v = 2 := by
    intro v hv
    rw [hdeg v]
    have e1 : v ∈ Z → v ∉ X := hZX v
    have e2 : v ∈ Z → v ∉ Y := hZY v
    have e3 : v ∈ X → v ∉ Y := fun hx hy => hv (hXY v hx hy)
    split_ifs <;> first | omega | (exfalso; tauto)
  have hk : NComp (evenLeave F P) 2 := by
    rw [hL, Finset.union_assoc]
    exact A31.ncomp2 hZ hX hY hZX hZY ⟨p, hpX, hpY⟩
  exact a214 hP h1 h2 (by omega) (by omega) le_rfl (by rw [hcard]; exact hm) hw h02 hk

/-- Two edge-disjoint triangles share at most one vertex. -/
theorem share_le_one {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3)
    (hT2 : IsCycleList T2) (hT2l : T2.length = 3) (hnd : (edgesOf [T1, T2, C]).Nodup)
    {p q : V} (hp1 : p ∈ T1) (hp2 : p ∈ T2) (hq1 : q ∈ T1) (hq2 : q ∈ T2) : p = q := by
  by_contra hpq
  have e1 := mem_cyc.1 (tri_edge hT1 hT1l hp1 hq1 hpq)
  have e2 := mem_cyc.1 (tri_edge hT2 hT2l hp2 hq2 hpq)
  rw [edgesOf_cons, List.nodup_append] at hnd
  exact hnd.2.2 _ e1 _ (by rw [edgesOf_cons]; exact List.mem_append_left _ e2) rfl

/-- V Lemma 34, Case 2: `T₁ ∩ C = {w}`, `w ∉ T₂`, `T₂ ∩ C = {w₂}`, `z` isolated in the leave. -/
theorem l34c {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3) (hT2 : IsCycleList T2)
    (hT2l : T2.length = 3) (hC : IsCycleList C)
    (hL : evenLeave F P = cyc T1 ∪ cyc T2 ∪ cyc C) (hcard : (evenLeave F P).card = C.length + 6)
    (h12le : ∀ p q, p ∈ T1 → p ∈ T2 → q ∈ T1 → q ∈ T2 → p = q)
    {w w₂ z : V} (hw1 : w ∈ T1) (hwC : w ∈ C) (h1C : ∀ p ∈ T1, p ∈ C → p = w) (hwT2 : w ∉ T2)
    (hw₂ : w₂ ∈ T2) (hw₂C : w₂ ∈ C) (h2C : ∀ p ∈ T2, p ∈ C → p = w₂)
    (hz1 : z ∉ T1) (hz2 : z ∉ T2) (hzC : z ∉ C) : Gl b P 3 (C.length + 3) := by
  obtain ⟨x, y, hwx, hwy, hxy, hT1m, hT1c⟩ := tri_at hT1 hT1l hw1
  have hx1 : x ∈ T1 := (hT1m x).2 (Or.inr (Or.inl rfl))
  have hy1 : y ∈ T1 := (hT1m y).2 (Or.inr (Or.inr rfl))
  have hxC : x ∉ C := fun h => hwx (h1C x hx1 h).symm
  have hyC : y ∉ C := fun h => hwy (h1C y hy1 h).symm
  have hzx : z ≠ x := fun h => hz1 (h ▸ hx1)
  have hzy : z ≠ y := fun h => hz1 (h ▸ hy1)
  have hzw : z ≠ w := fun h => hz1 (h ▸ hw1)
  rw [hT1c] at hL
  have hT1' : IsCycleList [w, x, y] := tri_isCycle hwx hwy hxy
  have hiso : ∀ u, s(z, u) ∉ evenLeave F P := by
    intro u h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · refine not_mem_cyc_of ?_ h
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hzw, hzx, hzy⟩
      · exact not_mem_cyc_of hz2 h
    · exact not_mem_cyc_of hzC h
  have hZ : InZ (evenLeave F P) w z x := by
    refine ⟨fun h => hwx h.symm, fun h => hzx h.symm, Or.inl ⟨?_, hiso x⟩⟩
    rw [hL]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [mem_cyc_tri]; exact Or.inl rfl))
  obtain ⟨F', P', v, hP', hlen, hZv, hvx, hL', -, -⟩ := sw hP (Ne.symm hzw) hZ
  obtain ⟨hvw, hvz, hxor⟩ := hZv
  have hc' := card_eq hP hP' hlen
  rcases hxor with ⟨h1, -⟩ | ⟨h1, -⟩
  swap
  · exact absurd h1 (hiso v)
  rw [hL] at h1
  rcases Finset.mem_union.1 h1 with h1 | h1
  · rcases Finset.mem_union.1 h1 with h1 | h1
    · -- terminus `y`: the triangle becomes `(z, x, y)`
      have hv : v = y := by
        have h2 := ((mem_cyc_tri' hT1' rfl).1 h1).2 v (Sym2.mem_mk_right _ _)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2
        · exact absurd h2 hvw
        · exact absurd h2 hvx
        · exact h2
      subst hv
      have hN : IsCycleList [z, x, v] := tri_isCycle hzx hzy hxy
      have hsub : evenLeave F' P' ⊆ cycs [[z, x, v], T2, C] := by
        intro e he
        rw [hL', mem_symmDiff4, hL] at he
        rw [cycs3']
        simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
          pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        try simp only [Sym2.eq_swap] at he
        try simp only [Sym2.eq_swap]
        leave_close
      obtain ⟨hL2, hnd⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, hT2l] <;> omega)
      rw [cycs3'] at hL2
      have hcard' : (evenLeave F' P').card = C.length + 6 := by rw [hc', hcard]
      have hNm : ∀ u, u ∈ [z, x, v] ↔ u = z ∨ u = x ∨ u = v := fun u => by simp
      by_cases hI : ∃ p, p ∈ T2 ∧ (p = x ∨ p = v)
      · -- a chain `(z, x, v) - T₂ - C`: Lemma 33
        obtain ⟨p, hp2, hp⟩ := hI
        have hp1 : p ∈ T1 := by rcases hp with rfl | rfl <;> assumption
        refine (l33 hP' hN rfl hT2 hT2l hC hL2 hcard' (x := p) (y := w₂) (by simp; tauto) hp2 hw₂
          hw₂C (fun q hq hq2 => ?_) h2C (fun q hq hqC => ?_)).of hlen
        · rw [hNm] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd hq2 hz2
          · exact h12le _ _ ((hT1m _).2 (Or.inr (Or.inl rfl))) hq2 hp1 hp2
          · exact h12le _ _ ((hT1m _).2 (Or.inr (Or.inr rfl))) hq2 hp1 hp2
        · rw [hNm] at hq
          rcases hq with rfl | rfl | rfl
          · exact hzC hqC
          · exact hxC hqC
          · exact hyC hqC
      · -- `(z, x, v)` apart, `T₂ ∩ C = {w₂}`: Lemma 26
        push_neg at hI
        refine (pair1 hP' hN hT2 hC hL2 (by rw [hcard']; simp [hT2l]; omega) (fun u hu hu2 => ?_)
          (fun u hu huC => ?_) hw₂ hw₂C (fun u hu huC => h2C u hu huC) le_rfl (by omega)
          (by simp [hT2l]; omega)).of hlen
        · rw [hNm] at hu
          rcases hu with rfl | rfl | rfl
          · exact hz2 hu2
          · exact (hI u hu2).1 rfl
          · exact (hI u hu2).2 rfl
        · rw [hNm] at hu
          rcases hu with rfl | rfl | rfl
          · exact hzC huC
          · exact hxC huC
          · exact hyC huC
    · exact absurd h1 (not_mem_cyc_of hwT2)
  · -- terminus a neighbour `v` of `w` on `C`: leave `T₂` and `v z x y w r m`
    obtain ⟨r, m, hC2, hC2c, hC2p⟩ := cyc_edge hC (show s(v, w) ∈ cyc C by rw [Sym2.eq_swap]; exact h1)
    have hC2m : ∀ u, u ∈ v :: w :: r :: m ↔ u ∈ C := fun u => hC2p.mem_iff
    have hlenC : C.length = m.length + 3 := by rw [← hC2p.length_eq]; simp
    have hxC2 : x ∉ v :: w :: r :: m := fun h => hxC ((hC2m x).1 h)
    have hyC2 : y ∉ v :: w :: r :: m := fun h => hyC ((hC2m y).1 h)
    have hzC2 : z ∉ v :: w :: r :: m := fun h => hzC ((hC2m z).1 h)
    have hCn := hC2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hCn hxC2 hyC2 hzC2
    obtain ⟨⟨hvw', hvr, hvm⟩, ⟨hwr, hwm⟩, hrm, hmn⟩ := hCn
    rw [← hC2c] at hL
    have hB : IsCycleList (v :: z :: x :: y :: w :: r :: m) := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun h => hzC2.1 h.symm, fun h => hxC2.1 h.symm, fun h => hyC2.1 h.symm, hvw', hvr,
        hvm⟩, ⟨hzx, hzy, hzw, hzC2.2.2.1, hzC2.2.2.2⟩, ⟨hxy, fun h => hwx h.symm, hxC2.2.2.1,
        hxC2.2.2.2⟩, ⟨fun h => hwy h.symm, hyC2.2.2.1, hyC2.2.2.2⟩, ⟨hwr, hwm⟩, hrm, hmn⟩
    have hsub : evenLeave F' P' ⊆ cycs [T2, v :: z :: x :: y :: w :: r :: m] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, hnd⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, hT2l]; omega)
    have h := fin2 hP' hT2 hB (A31.disj_of_nodup2 hnd) (by rw [hL2, cycs2])
    exact (h.of hlen).congr hT2l (by simp only [List.length_cons, List.length_nil] <;> omega)

/-- V Lemma 34, Case 3: the three cycles meet in one vertex `w` (of degree 6 in the leave). -/
theorem l34d {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3) (hT2 : IsCycleList T2)
    (hT2l : T2.length = 3) (hC : IsCycleList C)
    (hL : evenLeave F P = cyc T1 ∪ cyc T2 ∪ cyc C) (hcard : (evenLeave F P).card = C.length + 6)
    {w : V} (hw1 : w ∈ T1) (hw2 : w ∈ T2) (hwC : w ∈ C)
    (h12 : ∀ p, p ∈ T1 → p ∈ T2 → p = w) (h1C : ∀ p ∈ T1, p ∈ C → p = w)
    (h2C : ∀ p ∈ T2, p ∈ C → p = w) : Gl b P 3 (C.length + 3) := by
  obtain ⟨y, z', hwy, hwz, hyz, hT1m, hT1c⟩ := tri_at hT1 hT1l hw1
  obtain ⟨x, x', hwx, hwx', hxx', hT2m, hT2c⟩ := tri_at hT2 hT2l hw2
  have hy1 : y ∈ T1 := (hT1m y).2 (Or.inr (Or.inl rfl))
  have hz1 : z' ∈ T1 := (hT1m z').2 (Or.inr (Or.inr rfl))
  have hx2 : x ∈ T2 := (hT2m x).2 (Or.inr (Or.inl rfl))
  have hx'2 : x' ∈ T2 := (hT2m x').2 (Or.inr (Or.inr rfl))
  have hyT2 : y ∉ T2 := fun h => hwy (h12 y hy1 h).symm
  have hzT2 : z' ∉ T2 := fun h => hwz (h12 z' hz1 h).symm
  have hxT1 : x ∉ T1 := fun h => hwx (h12 x h hx2).symm
  have hyC : y ∉ C := fun h => hwy (h1C y hy1 h).symm
  have hzC : z' ∉ C := fun h => hwz (h1C z' hz1 h).symm
  have hxC : x ∉ C := fun h => hwx (h2C x hx2 h).symm
  have hx'C : x' ∉ C := fun h => hwx' (h2C x' hx'2 h).symm
  have hyx : y ≠ x := fun h => hyT2 (h ▸ hx2)
  have hyx' : y ≠ x' := fun h => hyT2 (h ▸ hx'2)
  have hzx : z' ≠ x := fun h => hzT2 (h ▸ hx2)
  rw [hT1c, hT2c] at hL
  have hT1' : IsCycleList [w, y, z'] := tri_isCycle hwy hwz hyz
  have hT2' : IsCycleList [w, x, x'] := tri_isCycle hwx hwx' hxx'
  -- the only leave edges at `x` are `x w` and `x x'`
  have hxL : ∀ u, s(x, u) ∈ evenLeave F P → u = w ∨ u = x' := by
    intro u h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd h (not_mem_cyc_of (fun h' => hxT1 ((hT1m x).2 (by simpa using h'))))
      · have h2 := ((mem_cyc_tri' hT2' rfl).1 h).2 u (Sym2.mem_mk_right _ _)
        have h3 := ((mem_cyc_tri' hT2' rfl).1 h).1
        rw [Sym2.mk_isDiag_iff] at h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · exact absurd h2.symm h3
        · exact Or.inr h2
    · exact absurd h (not_mem_cyc_of hxC)
  have hwx'L : s(w, x') ∈ evenLeave F P := by
    rw [hL]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
      rw [mem_cyc_tri, Sym2.eq_swap]; exact Or.inr (Or.inr rfl)))
  have hZ : InZ (evenLeave F P) w x y := by
    refine ⟨fun h => hwy h.symm, hyx, Or.inl ⟨?_, fun h => ?_⟩⟩
    · rw [hL]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [mem_cyc_tri]; exact Or.inl rfl))
    · rcases hxL y h with h | h
      · exact hwy h.symm
      · exact hyx' h
  obtain ⟨F', P', v, hP', hlen, hZv, hvy, hL', -, -⟩ := sw hP hwx hZ
  obtain ⟨hvw, hvx, hxor⟩ := hZv
  have hc' := card_eq hP hP' hlen
  rcases hxor with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  swap
  · rcases hxL v h1 with h | h
    · exact absurd h hvw
    · exact absurd (h ▸ hwx'L) h1'
  rw [hL] at h1
  rcases Finset.mem_union.1 h1 with h1 | h1
  · rcases Finset.mem_union.1 h1 with h1 | h1
    · -- terminus `z'`: `(x, y, z')`, `T₂`, `C` is a chain; Lemma 33
      have hv : v = z' := by
        have h2 := ((mem_cyc_tri' hT1' rfl).1 h1).2 v (Sym2.mem_mk_right _ _)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2
        · exact absurd h2 hvw
        · exact absurd h2 hvy
        · exact h2
      subst hv
      have hN : IsCycleList [x, y, v] := tri_isCycle hyx.symm hzx.symm hyz
      have hsub : evenLeave F' P' ⊆ cycs [[x, y, v], [w, x, x'], C] := by
        intro e he
        rw [hL', mem_symmDiff4, hL] at he
        rw [cycs3']
        simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
          pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        try simp only [Sym2.eq_swap] at he
        try simp only [Sym2.eq_swap]
        leave_close
      obtain ⟨hL2, -⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] <;> omega)
      rw [cycs3'] at hL2
      have hcard' : (evenLeave F' P').card = C.length + 6 := by rw [hc', hcard]
      refine (l33 hP' hN rfl hT2' rfl hC hL2 hcard' (x := x) (y := w) (by simp) (by simp) (by simp)
        hwC (fun q hq hq2 => ?_) (fun q hq hqC => ?_) (fun q hq hqC => ?_)).of hlen
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hq2
        rcases hq with rfl | rfl | rfl
        · rfl
        · exact absurd ((hT2m q).2 hq2) hyT2
        · exact absurd ((hT2m q).2 hq2) hzT2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact h2C q ((hT2m q).2 (Or.inl rfl)) hqC
        · exact absurd hqC hxC
        · exact absurd hqC hx'C
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hxC hqC
        · exact hyC hqC
        · exact hzC hqC
    · have h2 := ((mem_cyc_tri' hT2' rfl).1 h1).2 v (Sym2.mem_mk_right _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2
      · exact absurd h2 hvw
      · exact absurd h2 hvx
      · exact absurd (h2 ▸ (show s(x, x') ∈ evenLeave F P by
          rw [hL]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
            rw [mem_cyc_tri]; exact Or.inr (Or.inl rfl))))) h1'
  · -- terminus a neighbour `v` of `w` on `C`: leave `T₂` and `v x y z' w r m`
    obtain ⟨r, m, hC2, hC2c, hC2p⟩ := cyc_edge hC (show s(v, w) ∈ cyc C by rw [Sym2.eq_swap]; exact h1)
    have hC2m : ∀ u, u ∈ v :: w :: r :: m ↔ u ∈ C := fun u => hC2p.mem_iff
    have hxC2 : x ∉ v :: w :: r :: m := fun h => hxC ((hC2m x).1 h)
    have hyC2 : y ∉ v :: w :: r :: m := fun h => hyC ((hC2m y).1 h)
    have hzC2 : z' ∉ v :: w :: r :: m := fun h => hzC ((hC2m z').1 h)
    have hCn := hC2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hCn hxC2 hyC2 hzC2
    obtain ⟨⟨hvw', hvr, hvm⟩, ⟨hwr, hwm⟩, hrm, hmn⟩ := hCn
    rw [← hC2c] at hL
    have hB : IsCycleList (v :: x :: y :: z' :: w :: r :: m) := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun h => hxC2.1 h.symm, fun h => hyC2.1 h.symm, fun h => hzC2.1 h.symm, hvw', hvr,
        hvm⟩, ⟨fun h => hyx h.symm, fun h => hzx h.symm, fun h => hwx h.symm, hxC2.2.2.1,
        hxC2.2.2.2⟩, ⟨hyz, fun h => hwy h.symm, hyC2.2.2.1, hyC2.2.2.2⟩,
        ⟨fun h => hwz h.symm, hzC2.2.2.1, hzC2.2.2.2⟩, ⟨hwr, hwm⟩, hrm, hmn⟩
    have hsub : evenLeave F' P' ⊆ cycs [[w, x, x'], v :: x :: y :: z' :: w :: r :: m] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    have hlenC : C.length = m.length + 3 := by rw [← hC2p.length_eq]; simp
    obtain ⟨hL2, hnd⟩ := new_leave hP hP' hlen hsub (by simp only [List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] <;> omega)
    have h := fin2 hP' hT2' hB (A31.disj_of_nodup2 hnd) (by rw [hL2, cycs2])
    exact (h.of hlen).congr rfl (by simp only [List.length_cons, List.length_nil] <;> omega)

/-- In V Lemma 34, Case 2, there is a vertex outside `T₁ ∪ T₂ ∪ C`. -/
theorem exists_iso3 {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3)
    (hT2 : IsCycleList T2) (hT2l : T2.length = 3) (hC : IsCycleList C) {w w₂ : V}
    (hw1 : w ∈ T1) (hwC : w ∈ C) (hw₂ : w₂ ∈ T2) (hw₂C : w₂ ∈ C)
    (hk : C.length + 4 ≤ Fintype.card V)
    (hkn : C.length + 4 = Fintype.card V → ∃ p, p ∈ T1 ∧ p ∈ T2 ∧ p ∉ C) :
    ∃ z, z ∉ T1 ∧ z ∉ T2 ∧ z ∉ C := by
  by_contra hno
  push_neg at hno
  set A := T1.toFinset ∪ C.toFinset with hA
  have hcA : A.card + (T1.toFinset ∩ C.toFinset).card = 3 + C.length := by
    rw [hA, Finset.card_union_add_card_inter, List.toFinset_card_of_nodup hT1.1,
      List.toFinset_card_of_nodup hC.1, hT1l]
  have hi1 : 1 ≤ (T1.toFinset ∩ C.toFinset).card :=
    Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨List.mem_toFinset.2 hw1, List.mem_toFinset.2 hwC⟩⟩
  have hcB : (A ∪ T2.toFinset).card + (A ∩ T2.toFinset).card = A.card + 3 := by
    rw [Finset.card_union_add_card_inter, List.toFinset_card_of_nodup hT2.1, hT2l]
  have hw₂A : w₂ ∈ A ∩ T2.toFinset :=
    Finset.mem_inter.2 ⟨Finset.mem_union_right _ (List.mem_toFinset.2 hw₂C), List.mem_toFinset.2 hw₂⟩
  have hi2 : 1 ≤ (A ∩ T2.toFinset).card := Finset.card_pos.2 ⟨w₂, hw₂A⟩
  have huniv : (Finset.univ : Finset V) ⊆ A ∪ T2.toFinset := by
    intro u _
    by_cases h1 : u ∈ T1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.2 h1))
    by_cases h2 : u ∈ T2
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 h2)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.2 (hno u h1 h2)))
  have hU := Finset.card_le_card huniv
  rw [Finset.card_univ] at hU
  by_cases he : C.length + 4 = Fintype.card V
  · obtain ⟨p, hp1, hp2, hpC⟩ := hkn he
    have hpw : p ≠ w₂ := fun h => hpC (h ▸ hw₂C)
    have hpA : p ∈ A ∩ T2.toFinset :=
      Finset.mem_inter.2 ⟨Finset.mem_union_left _ (List.mem_toFinset.2 hp1), List.mem_toFinset.2 hp2⟩
    have hi2' : 2 ≤ (A ∩ T2.toFinset).card := by
      have := Finset.card_le_card (show ({p, w₂} : Finset V) ⊆ A ∩ T2.toFinset by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hpA
        · exact hw₂A)
      rw [Finset.card_pair hpw] at this
      exact this
    omega
  · omega

/-- **V Lemma 34** (`Two3sAndAk`), either parity: the leave of `P` is two triangles `T₁`, `T₂` and a
`k`-cycle `C`, `|T₁ ∩ C|, |T₂ ∩ C| ≤ 1`, `k ≤ n - 4`, and `T₁ ∩ T₂ ≠ ∅` if `k = n - 4`. Then there
is an `(M, 3, k + 3)`-decomposition. -/
theorem l34 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {T1 T2 C : List V} (hT1 : IsCycleList T1) (hT1l : T1.length = 3) (hT2 : IsCycleList T2)
    (hT2l : T2.length = 3) (hC : IsCycleList C)
    (hL : evenLeave F P = cyc T1 ∪ cyc T2 ∪ cyc C) (hcard : (evenLeave F P).card = C.length + 6)
    (h1 : ∀ p q, p ∈ T1 → p ∈ C → q ∈ T1 → q ∈ C → p = q)
    (h2 : ∀ p q, p ∈ T2 → p ∈ C → q ∈ T2 → q ∈ C → p = q)
    (hk : C.length + 4 ≤ Fintype.card V)
    (hkn : C.length + 4 = Fintype.card V → ∃ p, p ∈ T1 ∧ p ∈ T2) : Gl b P 3 (C.length + 3) := by
  have hLc : evenLeave F P = cycs [T1, T2, C] := by rw [hL, cycs3']
  have hnd : (edgesOf [T1, T2, C]).Nodup :=
    (RG.eq_of_sub_card (L := evenLeave F P) (l := edgesOf [T1, T2, C])
      (by rw [hLc]; exact fun e he => he)
      (by rw [length_edgesOf, hcard]; simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hT1l, hT2l]; omega)).2
  have h12 := fun p q => share_le_one (p := p) (q := q) hT1 hT1l hT2 hT2l hnd
  have hcard' : (evenLeave F P).card = T1.length + T2.length + C.length := by
    rw [hcard, hT1l, hT2l]; omega
  by_cases I1 : ∃ p, p ∈ T1 ∧ p ∈ C <;> by_cases I2 : ∃ p, p ∈ T2 ∧ p ∈ C <;>
    by_cases I12 : ∃ p, p ∈ T1 ∧ p ∈ T2
  · -- all three pairs meet
    obtain ⟨w, hw1, hwC⟩ := I1
    obtain ⟨w₂, hw₂, hw₂C⟩ := I2
    by_cases hww : w = w₂
    · subst hww
      exact l34d hP hT1 hT1l hT2 hT2l hC hL hcard hw1 hw₂ hwC
        (fun p hp1 hp2 => h12 p w hp1 hp2 hw1 hw₂) (fun p hp hpC => h1 p w hp hpC hw1 hwC)
        (fun p hp hpC => h2 p w hp hpC hw₂ hwC)
    · obtain ⟨p, hp1, hp2⟩ := I12
      have hpC : p ∉ C := fun hpC => hww ((h1 w p hw1 hwC hp1 hpC).trans (h2 p w₂ hp2 hpC hw₂ hw₂C))
      have hwT2 : w ∉ T2 := fun h => hww (h2 w w₂ h hwC hw₂ hw₂C)
      obtain ⟨z, hz1, hz2, hzC⟩ := exists_iso3 hT1 hT1l hT2 hT2l hC hw1 hwC hw₂ hw₂C hk
        (fun _ => ⟨p, hp1, hp2, hpC⟩)
      exact l34c hP hT1 hT1l hT2 hT2l hC hL hcard h12 hw1 hwC
        (fun q hq hqC => h1 q w hq hqC hw1 hwC) hwT2 hw₂ hw₂C
        (fun q hq hqC => h2 q w₂ hq hqC hw₂ hw₂C) hz1 hz2 hzC
  · -- `T₁`, `T₂` meet `C` at different vertices and not each other: Case 2
    obtain ⟨w, hw1, hwC⟩ := I1
    obtain ⟨w₂, hw₂, hw₂C⟩ := I2
    have hwT2 : w ∉ T2 := fun h => I12 ⟨w, hw1, h⟩
    obtain ⟨z, hz1, hz2, hzC⟩ := exists_iso3 hT1 hT1l hT2 hT2l hC hw1 hwC hw₂ hw₂C hk
      (fun h => absurd (hkn h) I12)
    exact l34c hP hT1 hT1l hT2 hT2l hC hL hcard h12 hw1 hwC
      (fun q hq hqC => h1 q w hq hqC hw1 hwC) hwT2 hw₂ hw₂C
      (fun q hq hqC => h2 q w₂ hq hqC hw₂ hw₂C) hz1 hz2 hzC
  · -- chain `T₂ - T₁ - C`: Lemma 33 with the triangles swapped
    obtain ⟨w, hw1, hwC⟩ := I1
    obtain ⟨p, hp1, hp2⟩ := I12
    exact l33 hP hT2 hT2l hT1 hT1l hC (by rw [hL, Finset.union_comm (cyc T1)]) hcard hp2 hp1 hw1 hwC
      (fun q hq2 hq1 => h12 q p hq1 hq2 hp1 hp2) (fun q hq hqC => h1 q w hq hqC hw1 hwC)
      (fun q hq hqC => I2 ⟨q, hq, hqC⟩)
  · -- only `T₁ ∩ C = {w}`: Lemma 26, `T₂` apart
    obtain ⟨w, hw1, hwC⟩ := I1
    exact pair1 hP hT2 hT1 hC (by rw [hL, Finset.union_comm (cyc T1)])
      (by rw [hcard']; omega) (fun a ha ha1 => I12 ⟨a, ha1, ha⟩) (fun a ha haC => I2 ⟨a, ha, haC⟩)
      hw1 hwC (fun a ha haC => h1 a w ha haC hw1 hwC) le_rfl (by omega) (by rw [hT1l, hT2l]; omega)
  · -- chain `T₁ - T₂ - C`: Lemma 33
    obtain ⟨w₂, hw₂, hw₂C⟩ := I2
    obtain ⟨p, hp1, hp2⟩ := I12
    exact l33 hP hT1 hT1l hT2 hT2l hC hL hcard hp1 hp2 hw₂ hw₂C
      (fun q hq1 hq2 => h12 q p hq1 hq2 hp1 hp2) (fun q hq hqC => h2 q w₂ hq hqC hw₂ hw₂C)
      (fun q hq hqC => I1 ⟨q, hq, hqC⟩)
  · -- only `T₂ ∩ C`: Lemma 26, `T₁` apart
    obtain ⟨w₂, hw₂, hw₂C⟩ := I2
    exact pair1 hP hT1 hT2 hC hL (by rw [hcard']) (fun a ha ha2 => I12 ⟨a, ha, ha2⟩)
      (fun a ha haC => I1 ⟨a, ha, haC⟩) hw₂ hw₂C (fun a ha haC => h2 a w₂ ha haC hw₂ hw₂C) le_rfl
      (by omega) (by rw [hT1l, hT2l]; omega)
  · -- only `T₁ ∩ T₂`: Lemma 26, `C` apart
    obtain ⟨p, hp1, hp2⟩ := I12
    exact pair1 hP hC hT1 hT2 (by rw [hL, Finset.union_comm, ← Finset.union_assoc])
      (by rw [hcard']; omega) (fun a ha ha1 => I1 ⟨a, ha1, ha⟩) (fun a ha ha2 => I2 ⟨a, ha2, ha⟩)
      hp1 hp2 (fun a ha1 ha2 => h12 a p ha1 ha2 hp1 hp2) le_rfl (by omega)
      (by rw [hT1l, hT2l]; omega)
  · -- pairwise vertex-disjoint: Asym 3.1 Case 1
    have h := case1G hP hT2 hT1 hC (by rw [hL, Finset.union_comm (cyc T1)])
      (by rw [hcard']; omega) (fun a ha ha1 => I12 ⟨a, ha1, ha⟩) (fun a ha haC => I2 ⟨a, ha, haC⟩)
      (fun a ha haC => I1 ⟨a, ha, haC⟩)
    exact h.congr hT2l (by rw [hT1l]; omega)

end L34

end O3K

end Alspach
