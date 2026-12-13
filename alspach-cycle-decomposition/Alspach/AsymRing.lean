module

public import Alspach.AsymTwoDeg4

@[expose] public section

/-!
# Asym Lemma 2.12: the U-local chain case and its ring induction, `n` odd

Bryant-Horsley 2010, Lemma 2.12 (p. 1264): if `s ≥ 3`, `e ≤ n + 1`, `e = m₁ + m₂`, `m₁, m₂ ≥ s`,
and an `(M)*`-packing of `K_n` has a leave of size `e` whose only non-trivial component is an
`s`-chain or an `s`-ring, then there is an `(M, m₁, m₂)*`-decomposition of `K_n`.

The formalized chain case is U-local (for V Lemma 26 = local Asym 2.14, whose proof calls 2.12): the leave lies in `U`
(`LeaveIn U P`) and `e ≤ |U| + 1`; the decomposition is equivalent to `P` off `U`. The proof's
switches are on leave vertices and on one isolated vertex of `U` per ring step (the count
`e ≤ |U| + 1` supplies it, exactly as `e ≤ n + 1` does in the paper).

## Explicit forms (internal)
A *ladder* from `b` is a list of steps `(rᵢ, xᵢ)`: the backbone `b, x₁, …, x_k` (`bbT`), the rail
`b, r₁, x₁, r₂, x₂, …, x_k` (`rlT`), each `rᵢ ≠ []`; its cycles are `x_{i-1} rᵢ xᵢ` closed by the
backbone edge `xᵢ x_{i-1}`. An `(k+2)`-chain is a ladder plus end-cycles `b :: p` and `l :: q`
(`l` the last junction) (`IsC`); a `(k+1)`-ring is a ladder plus the closing cycle
`b :: c1 ++ l :: c2` (`IsR`). For `k = 1` the "ring" is two cycles sharing `b`, `l`: a
`(1, a, b, c)`-diamond, finished by 2.11's diamond lemmas.

## Route (the paper's, induction on `s`)
* Chain (Case 1): Lemma 2.3 (`CL.asym_2_3_loc`) on the path `y, b, x₁, …, l, z`. Terminus `l`: a
  ring with the same ladder (one cycle fewer). Otherwise two cycles sharing `b` and `l`, the short
  one of length `s`: Lemma 2.2 (`finish_pair_local`).
* Ring (Case 2): the `(b, y)`-switch with origin `z` (`y` isolated, `z` a neighbour of `b` on the
  closing cycle). Terminus the other closing neighbour: an `s`-chain; terminus a ladder neighbour of
  `b`: an `(s - 1)`-ring.
* New leaves are identified by `eq_of_sub_card`: the new leave lies in the new edge list, and both
  have `e` elements (the switch keeps the cycle lengths, so the leave size).

Main result: `asym_2_12_local`.
-/

namespace Alspach

namespace RG

open Finset

section Lists

variable {V : Type*} [DecidableEq V]

/-- The rail of a ladder after its first vertex. -/
def rlT (st : List (List V × V)) : List V := st.flatMap (fun p => p.1 ++ [p.2])

/-- The backbone of a ladder after its first vertex (the junctions). -/
def bbT (st : List (List V × V)) : List V := st.map Prod.snd

@[simp] theorem rlT_nil : rlT ([] : List (List V × V)) = [] := rfl

@[simp] theorem rlT_cons (r : List V) (x : V) (t : List (List V × V)) :
    rlT ((r, x) :: t) = r ++ x :: rlT t := by
  simp [rlT]

@[simp] theorem bbT_nil : bbT ([] : List (List V × V)) = [] := rfl

@[simp] theorem bbT_cons (r : List V) (x : V) (t : List (List V × V)) :
    bbT ((r, x) :: t) = x :: bbT t := rfl

theorem length_bbT (st : List (List V × V)) : (bbT st).length = st.length := by
  simp [bbT]

theorem bbT_sublist : ∀ st : List (List V × V), (bbT st).Sublist (rlT st)
  | [] => List.Sublist.slnil
  | (r, x) :: t => by
    rw [bbT_cons, rlT_cons]
    exact ((bbT_sublist t).cons₂ x).trans (List.sublist_append_right r _)

theorem bbT_sub (st : List (List V × V)) (v : V) (h : v ∈ bbT st) : v ∈ rlT st :=
  (bbT_sublist st).subset h

theorem lastOr_cons' (d x : V) (r : List V) : lastOr d (x :: r) = lastOr x r := by
  cases r with
  | nil => rfl
  | cons y t => exact lastOr_cons_irrel d x y t

theorem lastOr_append_cons (d : V) (r : List V) (x : V) (t : List V) :
    lastOr d (r ++ x :: t) = lastOr x t := by
  induction r generalizing d with
  | nil => exact lastOr_cons' d x t
  | cons a r ih => rw [List.cons_append, lastOr_cons', ih]

theorem lastOr_rlT (b : V) : ∀ st : List (List V × V), lastOr b (rlT st) = lastOr b (bbT st)
  | [] => rfl
  | (r, x) :: t => by
    rw [rlT_cons, bbT_cons, lastOr_append_cons, lastOr_cons', lastOr_rlT x t]

theorem lastOr_mem' (d : V) (r : List V) : lastOr d r ∈ d :: r := by
  cases r with
  | nil => exact List.mem_cons_self
  | cons x t => exact List.mem_cons_of_mem _ (lastOr_mem d x t)

theorem cons_eq_init_lastOr (x : V) (r : List V) : ∃ i, x :: r = i ++ [lastOr x r] := by
  induction r generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y r ih =>
    obtain ⟨i, hi⟩ := ih y
    exact ⟨x :: i, by rw [lastOr_cons', hi]; rfl⟩

theorem pe_cons_append (a : V) (r t : List V) :
    pe (a :: (r ++ t)) = pe (a :: r) ++ pe (lastOr a r :: t) := by
  induction r generalizing a with
  | nil => simp [lastOr]
  | cons x r ih => simp only [List.cons_append, pe_cons_cons, ih, lastOr_cons']

theorem pe_snoc' (x : V) (r : List V) (h : V) :
    pe (x :: (r ++ [h])) = pe (x :: r) ++ [s(lastOr x r, h)] := by
  rw [pe_cons_append]; rfl

/-- The edge list of a set: `L ⊆ l` and `|l| ≤ |L|` give `L = l` and `l` duplicate-free. -/
theorem eq_of_sub_card {L : Finset (Sym2 V)} {l : List (Sym2 V)} (hs : L ⊆ l.toFinset)
    (hc : l.length ≤ L.card) : L = l.toFinset ∧ l.Nodup := by
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le l
  exact ⟨Finset.eq_of_subset_of_card_le hs (by omega), CL.nodup_of_length_le_card (by omega)⟩

theorem symmDiff_sub {L N : Finset (Sym2 V)} {a b c d : Sym2 V}
    (h1 : ∀ e ∈ L, e ≠ a → e ≠ b → e ≠ c → e ≠ d → e ∈ N)
    (h2 : ∀ e, e ∉ L → (e = a ∨ e = b ∨ e = c ∨ e = d) → e ∈ N) :
    symmDiff L {a, b, c, d} ⊆ N := by
  intro e he
  rcases mem_symmDiff4.1 he with ⟨h, n1, n2, n3, n4⟩ | ⟨h, h'⟩
  · exact h1 e h n1 n2 n3 n4
  · exact h2 e h h'

/-- A neighbour of `a` on the cycle `a :: t` is the first or the last entry of `t`. -/
theorem nbr_split {a b : V} {t : List V} (hnd : (a :: t).Nodup) (ht : t ≠ [])
    (h : s(a, b) ∈ cycleEdges (a :: t)) : (∃ r, t = b :: r) ∨ (∃ r, t = r ++ [b]) := by
  rw [cycleEdges_cons] at h
  obtain ⟨t1, t', rfl⟩ : ∃ t1 t', t = t1 :: t' := by
    rcases t with _ | ⟨t1, t'⟩
    · exact absurd rfl ht
    · exact ⟨t1, t', rfl⟩
  rw [List.cons_append, pe_cons_cons, List.mem_cons] at h
  rcases h with h | h
  · exact Or.inl ⟨t', by rw [Sym2.congr_right.1 h]⟩
  · rw [pe_snoc', List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left a b)) (List.nodup_cons.1 hnd).1
    · rw [@Sym2.eq_swap _ (lastOr t1 t') a] at h
      have hb := Sym2.congr_right.1 h
      obtain ⟨i, hi⟩ := cons_eq_init_lastOr t1 t'
      exact Or.inr ⟨i, by rw [hi, hb]⟩

end Lists

/-! ## Explicit chains and rings -/

section Shapes

variable {V : Type*} [DecidableEq V]

/-- The edges of the explicit ring: backbone, rail, and the closing cycle `b :: c1 ++ l :: c2`. -/
def ringE (b : V) (st : List (List V × V)) (l : V) (c1 c2 : List V) : List (Sym2 V) :=
  pe (b :: bbT st) ++ pe (b :: rlT st) ++ pe (b :: (c1 ++ [l])) ++ pe (l :: (c2 ++ [b]))

/-- The edges of the explicit chain: backbone, rail, and the end-cycles `b :: p`, `l :: q`. -/
def chainE (b : V) (st : List (List V × V)) (l : V) (p q : List V) : List (Sym2 V) :=
  pe (b :: bbT st) ++ pe (b :: rlT st) ++ cycleEdges (b :: p) ++ cycleEdges (l :: q)

/-- `L` is the explicit ring with ladder `(b, st)` (last junction `l`) and closing cycle
`b :: c1 ++ l :: c2`: an `(|st| + 1)`-ring when `|st| ≥ 2`. -/
structure IsR (L : Finset (Sym2 V)) (b : V) (st : List (List V × V)) (l : V)
    (c1 c2 : List V) : Prop where
  ne : ∀ pr ∈ st, pr.1 ≠ []
  last : lastOr b (bbT st) = l
  vnd : (b :: (rlT st ++ (c1 ++ c2))).Nodup
  enodup : (ringE b st l c1 c2).Nodup
  eq : L = (ringE b st l c1 c2).toFinset

/-- `L` is the explicit `(|st| + 2)`-chain with ladder `(b, st)` and end-cycles `b :: p`,
`l :: q`. -/
structure IsC (L : Finset (Sym2 V)) (b : V) (st : List (List V × V)) (l : V)
    (p q : List V) : Prop where
  ne : ∀ pr ∈ st, pr.1 ≠ []
  last : lastOr b (bbT st) = l
  hp : 2 ≤ p.length
  hq : 2 ≤ q.length
  vnd : (b :: (rlT st ++ (p ++ q))).Nodup
  enodup : (chainE b st l p q).Nodup
  eq : L = (chainE b st l p q).toFinset

theorem IsR.mem_edge {L : Finset (Sym2 V)} {b l : V} {st : List (List V × V)} {c1 c2 : List V}
    (hR : IsR L b st l c1 c2) {v : V} (hv : v ∈ b :: (rlT st ++ (c1 ++ c2))) :
    ∃ e ∈ L, v ∈ e := by
  have hsub : ∀ e, e ∈ ringE b st l c1 c2 → e ∈ L := fun e he => by
    rw [hR.eq]; exact List.mem_toFinset.2 he
  have h2 : ∀ (x : V) (m : List V) (y : V), 2 ≤ (x :: (m ++ [y])).length := fun x m y => by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  simp only [List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | hv | hv | hv
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (v :: (c1 ++ [l])) (h2 _ _ _) List.mem_cons_self
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_right _ he)), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (b :: rlT st)
      (by simp only [List.length_cons]; have := List.length_pos_of_mem hv; omega)
      (List.mem_cons_of_mem _ hv)
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ he))), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (b :: (c1 ++ [l])) (h2 _ _ _)
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_right _ he)), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (l :: (c2 ++ [b])) (h2 _ _ _)
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    exact ⟨e, hsub e (List.mem_append_right _ he), hve⟩

theorem IsC.mem_edge {L : Finset (Sym2 V)} {b l : V} {st : List (List V × V)} {p q : List V}
    (hC : IsC L b st l p q) {v : V} (hv : v ∈ b :: (rlT st ++ (p ++ q))) :
    ∃ e ∈ L, v ∈ e := by
  have hsub : ∀ e, e ∈ chainE b st l p q → e ∈ L := fun e he => by
    rw [hC.eq]; exact List.mem_toFinset.2 he
  have h2 : ∀ (x : V) (m : List V) (y : V), 2 ≤ (x :: (m ++ [y])).length := fun x m y => by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  simp only [List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | hv | hv | hv
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (v :: (p ++ [v])) (h2 _ _ _) List.mem_cons_self
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_right _
      (by rw [cycleEdges_cons]; exact he))), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (b :: rlT st)
      (by simp only [List.length_cons]; have := List.length_pos_of_mem hv; omega)
      (List.mem_cons_of_mem _ hv)
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ he))), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (b :: (p ++ [b])) (h2 _ _ _)
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    exact ⟨e, hsub e (List.mem_append_left _ (List.mem_append_right _
      (by rw [cycleEdges_cons]; exact he))), hve⟩
  · obtain ⟨e, he, hve⟩ := exists_pe_of_mem (l :: (q ++ [l])) (h2 _ _ _)
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    exact ⟨e, hsub e (List.mem_append_right _ (by rw [cycleEdges_cons]; exact he)), hve⟩

/-- The closing cycle of a ring has at least one interior vertex. -/
theorem IsR.c_ne {L : Finset (Sym2 V)} {b l : V} {st : List (List V × V)} {c1 c2 : List V}
    (hR : IsR L b st l c1 c2) : c1 ≠ [] ∨ c2 ≠ [] := by
  by_contra h
  push_neg at h
  obtain ⟨rfl, rfl⟩ := h
  have hend := hR.enodup
  rw [ringE] at hend
  have := (List.nodup_append.1 hend).2.2 (s(b, l)) (by simp) (s(l, b)) (by simp)
  exact this Sym2.eq_swap

/-- An isolated vertex of `U`: the ring's vertex list is `e - |st| - 1 < |U|` long. -/
theorem IsR.exists_iso {U : Finset V} {L : Finset (Sym2 V)} (hLU : ∀ e ∈ L, ∀ x ∈ e, x ∈ U)
    {b l : V} {st : List (List V × V)} {c1 c2 : List V} (hR : IsR L b st l c1 c2)
    (hst : st ≠ []) (hc : L.card ≤ U.card + 1) : ∃ y ∈ U, ∀ e ∈ L, y ∉ e := by
  have hWU : (b :: (rlT st ++ (c1 ++ c2))).toFinset ⊆ U := fun v hv => by
    obtain ⟨e, he, hve⟩ := hR.mem_edge (List.mem_toFinset.1 hv)
    exact hLU e he v hve
  have hcardL : L.card = (ringE b st l c1 c2).length := by
    rw [hR.eq, List.toFinset_card_of_nodup hR.enodup]
  have hlen : (ringE b st l c1 c2).length =
      (b :: (rlT st ++ (c1 ++ c2))).length + st.length + 1 := by
    simp only [ringE, List.length_append, length_pe, List.length_cons, length_bbT,
      List.length_nil]
    omega
  have hst1 : 1 ≤ st.length := List.length_pos_iff.2 hst
  have hlt : (b :: (rlT st ++ (c1 ++ c2))).toFinset.card < U.card := by
    rw [List.toFinset_card_of_nodup hR.vnd]; omega
  obtain ⟨y, hyU, hyW⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, hyU, fun e he hye => ?_⟩
  rw [hR.eq, List.mem_toFinset] at he
  apply hyW
  rw [List.mem_toFinset]
  have hl : l ∈ b :: (rlT st ++ (c1 ++ c2)) := by
    have := lastOr_mem' b (bbT st)
    rw [hR.last] at this
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (bbT_sub st l h))
  simp only [ringE, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · have := mem_of_mem_pe he hye
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (bbT_sub st y h))
  · have := mem_of_mem_pe he hye
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  · have := mem_of_mem_pe he hye
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at this
    rcases this with h | h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h))
    · rw [h]; exact hl
  · have := mem_of_mem_pe he hye
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at this
    rcases this with h | h | h
    · rw [h]; exact hl
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))
    · rw [h]; exact List.mem_cons_self

end Shapes

/-! ## The steps -/

section Steps

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem card_leave_eq {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hl : P'.map List.length = P.map List.length) :
    (leave (completeEdges V) P').card = (leave (completeEdges V) P).card := by
  have h1 := hP.sum_add_card_leave
  have h2 := hP'.sum_add_card_leave
  rw [hl] at h2
  omega

set_option maxHeartbeats 1000000 in
/-- **Case 1 of Asym 2.12** (a chain): Lemma 2.3 on the path `p₁, b, x₁, …, l, q₁`. Either the
decomposition (Lemma 2.2 on the two cycles, which share `b` and `l`), or a ring with the same
ladder and closing cycle `b :: q ++ l :: p`. -/
theorem chain_step (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {b l : V} {st : List (List V × V)} {p q : List V}
    (hC : IsC (leave (completeEdges V) P) b st l p q) (hst : st ≠ []) {m₁ m₂ : ℕ}
    (h1 : st.length + 2 ≤ m₁) (h2 : st.length + 2 ≤ m₂)
    (hm : (leave (completeEdges V) P).card = m₁ + m₂) :
    DecLoc U P m₁ m₂ ∨ ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ LeaveIn U P' ∧ EquivOff U P P' ∧
      IsR (leave (completeEdges V) P') b st l q p := by
  obtain ⟨hne, hlast, hp, hq, hvnd, hend, heq⟩ := hC
  obtain ⟨p1, p2, p'', rfl⟩ : ∃ p1 p2 p'', p = p1 :: p2 :: p'' := by
    rcases p with _ | ⟨p1, _ | ⟨p2, p''⟩⟩
    · simp at hp
    · simp at hp
    · exact ⟨p1, p2, p'', rfl⟩
  obtain ⟨q1, q2, q'', rfl⟩ : ∃ q1 q2 q'', q = q1 :: q2 :: q'' := by
    rcases q with _ | ⟨q1, _ | ⟨q2, q''⟩⟩
    · simp at hq
    · simp at hq
    · exact ⟨q1, q2, q'', rfl⟩
  have hbne : bbT st ≠ [] := by simpa [bbT] using hst
  obtain ⟨am, hbb⟩ : ∃ am, bbT st = am ++ [l] := by
    refine ⟨(bbT st).dropLast, ?_⟩
    have h := (List.dropLast_append_getLast hbne).symm
    rw [h, lastOr_append_single] at hlast
    rw [← hlast]
    exact h
  have hrl : lastOr b (rlT st) = l := by rw [lastOr_rlT, hlast]
  set L := leave (completeEdges V) P with hLdef
  -- vertices
  have hW : (b :: (rlT st ++ ((p1 :: p2 :: p'') ++ (q1 :: q2 :: q'')))).Nodup := hvnd
  have hWb : (b :: ((am ++ [l]) ++ ((p1 :: p2 :: p'') ++ (q1 :: q2 :: q'')))).Nodup := by
    rw [← hbb]
    exact List.Nodup.sublist (((bbT_sublist st).append_right _).cons₂ b) hW
  have hX : (p1 :: b :: (am ++ [l, q1])).Nodup := nodup_of_count_le hWb (by count_tac)
  have hY : (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1])).Nodup :=
    nodup_of_count_le hW (by count_tac)
  have hx1 : b ≠ q2 := ne_of_count_le hW (by count_tac)
  have hbl : b ≠ l := ne_of_count_le hX (by count_tac)
  have hlrl : l ∈ rlT st := bbT_sub st l (by rw [hbb]; simp)
  -- edges
  have hcp : cycleEdges (b :: p1 :: p2 :: p'') = s(b, p1) :: pe (p1 :: p2 :: (p'' ++ [b])) := by
    rw [cycleEdges_cons]; rfl
  have hcq : cycleEdges (l :: q1 :: q2 :: q'') = s(l, q1) :: pe (q1 :: q2 :: (q'' ++ [l])) := by
    rw [cycleEdges_cons]; rfl
  have hpeX : pe (p1 :: b :: (am ++ [l, q1])) = s(b, p1) :: (pe (b :: bbT st) ++ [s(l, q1)]) := by
    rw [pe_cons_cons, show am ++ [l, q1] = (am ++ [l]) ++ [q1] by simp, pe_snoc',
      lastOr_append_single, ← hbb, show s(p1, b) = s(b, p1) from Sym2.eq_swap]
  have hrev : pe (l :: (q''.reverse ++ [q2, q1])) = (pe (q1 :: q2 :: (q'' ++ [l]))).reverse := by
    rw [← pe_reverse]; congr 1; simp
  have hpeY : pe (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1])) =
      pe (p1 :: p2 :: (p'' ++ [b])) ++ pe (b :: rlT st) ++
        (pe (q1 :: q2 :: (q'' ++ [l]))).reverse := by
    have e1 : p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1]) =
        (p1 :: p2 :: p'') ++ b :: (rlT st ++ (q''.reverse ++ [q2, q1])) := by simp
    rw [e1, pe_append, pe_cons_append, hrl, hrev]
    simp
  have hperm : (pe (p1 :: b :: (am ++ [l, q1])) ++
      pe (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1]))).Perm
      (chainE b st l (p1 :: p2 :: p'') (q1 :: q2 :: q'')) := by
    rw [hpeX, hpeY, chainE, hcp, hcq, List.perm_iff_count]
    count_tac
  have hE := hperm.nodup_iff.2 hend
  have hL : L = (pe (p1 :: b :: (am ++ [l, q1])) ++
      pe (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1]))).toFinset := by
    rw [heq]; exact (List.toFinset_eq_of_perm _ _ hperm).symm
  have hcardL : L.card = (chainE b st l (p1 :: p2 :: p'') (q1 :: q2 :: q'')).length := by
    rw [heq, List.toFinset_card_of_nodup hend]
  have hlenst : am.length + 1 = st.length := by
    have := congrArg List.length hbb
    rw [length_bbT] at this
    simp at this
    omega
  obtain ⟨P', ⟨hP', hlen, -, hL', -, hcase⟩, hU', hE'⟩ := CL.asym_2_3_loc U hU hP hX hY hE hL hx1
  have hcard' : (leave (completeEdges V) P').card = L.card := card_leave_eq hP hP' hlen
  rcases hcase with ht | ⟨-, hL'', hdj⟩ | ⟨-, hL'', hdj⟩
  · -- terminus `l`: a ring
    right
    rw [ht] at hL'
    have hbp1L : s(p1, b) ∈ L := by
      rw [heq, List.mem_toFinset, chainE, hcp, show s(p1, b) = s(b, p1) from Sym2.eq_swap]
      simp
    have hlq1L : s(q1, l) ∈ L := by
      rw [heq, List.mem_toFinset, chainE, hcq, show s(q1, l) = s(l, q1) from Sym2.eq_swap]
      simp
    have hs : leave (completeEdges V) P' ⊆
        (ringE b st l (q1 :: q2 :: q'') (p1 :: p2 :: p'')).toFinset := by
      rw [hL']
      apply symmDiff_sub
      · intro e he n1 n2 n3 n4
        have he' : e ∈ L := he
        rw [heq, List.mem_toFinset, chainE, hcp, hcq] at he'
        rw [List.mem_toFinset, ringE]
        rw [@Sym2.eq_swap _ p1 b] at n1
        rw [@Sym2.eq_swap _ q1 l] at n4
        simp only [List.cons_append, pe_cons_cons, List.mem_append, List.mem_cons] at he' ⊢
        tauto
      · intro e hn he
        rw [List.mem_toFinset, ringE]
        rcases he with rfl | rfl | rfl | rfl
        · exact absurd hbp1L hn
        · rw [@Sym2.eq_swap _ q1 b]; simp
        · rw [@Sym2.eq_swap _ p1 l]; simp
        · exact absurd hlq1L hn
    have hc : (ringE b st l (q1 :: q2 :: q'') (p1 :: p2 :: p'')).length ≤
        (leave (completeEdges V) P').card := by
      rw [hcard', hcardL]
      simp only [ringE, chainE, List.length_append, length_cycleEdges, length_pe,
        List.length_cons, List.length_nil]
      omega
    obtain ⟨heq', hnd'⟩ := eq_of_sub_card hs hc
    exact ⟨P', hP', hlen, hU', hE', ⟨hne, hlast, nodup_of_count_le hW (by count_tac), hnd',
      heq'⟩⟩
  · -- terminus `p₂`: the cycles `(b, …, l, q₁)` and `(p₂, …, q₂, q₁)`
    left
    have hc1 : IsCycleList (b :: (am ++ [l, q1])) := ⟨(List.nodup_cons.1 hX).2, by len_tac⟩
    have hc2 : IsCycleList (p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1])) :=
      ⟨(List.nodup_cons.1 hY).2, by len_tac⟩
    have hsh := two_le_inter hbl (c := b :: (am ++ [l, q1]))
      (d := p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1])) (by simp) (by simp)
      (by simp) (by simp [hlrl])
    have hcE : (pe (p1 :: b :: (am ++ [l, q1])) ++
        pe (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1]))).length =
        m₁ + m₂ := by
      rw [← hm, hL, List.toFinset_card_of_nodup hE]
    simp only [List.length_append, length_pe, List.length_cons, List.length_reverse,
      List.length_nil] at hcE
    exact decLoc_step hlen hE' (finish_pair_local U hP' hU' hc1 hc2 hdj hL'' hsh
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_append, List.length_reverse,
        List.length_nil]; omega))
  · -- terminus `q₂`: the cycles `(b, …, l, q₁)` and `(p₁, p₂, …, q₂)`
    left
    have hc1 : IsCycleList (b :: (am ++ [l, q1])) := ⟨(List.nodup_cons.1 hX).2, by len_tac⟩
    have hc2 : IsCycleList (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2])) :=
      ⟨nodup_of_count_le hY (by count_tac), by len_tac⟩
    have hsh := two_le_inter hbl (c := b :: (am ++ [l, q1]))
      (d := p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2])) (by simp) (by simp)
      (by simp) (by simp [hlrl])
    have hcE : (pe (p1 :: b :: (am ++ [l, q1])) ++
        pe (p1 :: p2 :: ((p'' ++ b :: rlT st ++ q''.reverse) ++ [q2, q1]))).length =
        m₁ + m₂ := by
      rw [← hm, hL, List.toFinset_card_of_nodup hE]
    simp only [List.length_append, length_pe, List.length_cons, List.length_reverse,
      List.length_nil] at hcE
    exact decLoc_step hlen hE' (finish_pair_local U hP' hU' hc1 hc2 hdj hL'' hsh
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_append, List.length_reverse,
        List.length_nil]; omega))

set_option maxHeartbeats 2000000 in
/-- **Case 2 of Asym 2.12** (a ring with at least three cycles): the `(b, y)`-switch with origin
`z`, the first vertex after `b` on the closing cycle, `y` isolated. Terminus `zd` (the other
closing neighbour of `b`): a chain on the ladder from `b₁`; terminus `b₁` or `w` (the ladder
neighbours of `b`): a ring on the ladder from `b₁`. -/
theorem ring_step (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {b b1 l : V} {r0 : List V} {st : List (List V × V)} {c1 c2 : List V}
    (hR : IsR (leave (completeEdges V) P) b ((r0, b1) :: st) l c1 c2)
    {y : V} (hyU : y ∈ U) (hy0 : ∀ e ∈ leave (completeEdges V) P, y ∉ e) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ LeaveIn U P' ∧ EquivOff U P P' ∧
      (IsC (leave (completeEdges V) P') b1 st l (b :: r0) (c2 ++ y :: c1) ∨
        IsR (leave (completeEdges V) P') b1 st l (y :: c1) (c2 ++ b :: r0) ∨
        IsR (leave (completeEdges V) P') b1 st l (r0.reverse ++ y :: c1) (c2 ++ [b])) := by
  have hc12 := hR.c_ne
  have hyV : y ∉ b :: (rlT ((r0, b1) :: st) ++ (c1 ++ c2)) := fun h => by
    obtain ⟨e, he, hye⟩ := hR.mem_edge h
    exact hy0 e he hye
  obtain ⟨hne, hlast, hvnd, hend, heq⟩ := hR
  set L := leave (completeEdges V) P with hLdef
  obtain ⟨w, r0', rfl⟩ : ∃ w r0', r0 = w :: r0' := by
    rcases r0 with _ | ⟨w, r0'⟩
    · exact absurd rfl (hne ([], b1) List.mem_cons_self)
    · exact ⟨w, r0', rfl⟩
  obtain ⟨z, c1t, hz⟩ : ∃ z c1t, c1 ++ [l] = z :: c1t := by
    rcases c1 with _ | ⟨a, t⟩
    · exact ⟨l, [], rfl⟩
    · exact ⟨a, t ++ [l], rfl⟩
  set zd := lastOr l c2 with hzd
  have hlast' : lastOr b1 (bbT st) = l := by rw [bbT_cons, lastOr_cons'] at hlast; exact hlast
  have hne' : ∀ pr ∈ st, pr.1 ≠ [] := fun pr h => hne pr (List.mem_cons_of_mem _ h)
  -- vertices
  have hV : (b :: ((w :: r0') ++ b1 :: rlT st ++ (c1 ++ c2))).Nodup := by
    rw [rlT_cons] at hvnd; exact hvnd
  have hyV' : y ∉ b :: ((w :: r0') ++ b1 :: rlT st ++ (c1 ++ c2)) := by
    rw [rlT_cons] at hyV; exact hyV
  have hV1 : (y :: b :: ((w :: r0') ++ b1 :: rlT st ++ (c1 ++ c2))).Nodup :=
    List.nodup_cons.2 ⟨hyV', hV⟩
  have hl1 : l ∈ b1 :: rlT st := by
    have := lastOr_mem' b1 (bbT st)
    rw [hlast'] at this
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (bbT_sub st l h)
  have nb_rl : b ∉ b1 :: rlT st := not_mem_of_count_le hV (by count_tac)
  have nb_bb : b ∉ b1 :: bbT st := fun h => by
    rcases List.mem_cons.1 h with h | h
    · exact nb_rl (by rw [h]; exact List.mem_cons_self)
    · exact nb_rl (List.mem_cons_of_mem _ (bbT_sub st b h))
  have hbl : b ≠ l := fun h => nb_rl (h ▸ hl1)
  have nb_r : b ∉ w :: (r0' ++ [b1]) := not_mem_of_count_le hV (by count_tac)
  have nb_c1 : b ∉ z :: c1t := by
    rw [← hz]
    intro h
    rcases List.mem_append.1 h with h | h
    · exact not_mem_of_count_le (l := c1) hV (by count_tac) h
    · exact hbl (List.mem_singleton.1 h)
  have nb_c2 : b ∉ l :: c2 := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hbl h
    · exact not_mem_of_count_le (l := c2) hV (by count_tac) h
  -- edges
  have h_bb : pe (b :: bbT ((w :: r0', b1) :: st)) = s(b, b1) :: pe (b1 :: bbT st) := by
    rw [bbT_cons, pe_cons_cons]
  have h_rl : pe (b :: rlT ((w :: r0', b1) :: st)) =
      s(b, w) :: (pe (w :: (r0' ++ [b1])) ++ pe (b1 :: rlT st)) := by
    rw [rlT_cons, List.cons_append, pe_cons_cons]
    have := pe_append (w :: r0') b1 (rlT st)
    simp only [List.cons_append] at this
    rw [this]
  have h_c1 : pe (b :: (c1 ++ [l])) = s(b, z) :: pe (z :: c1t) := by rw [hz, pe_cons_cons]
  have h_c2 : pe (l :: (c2 ++ [b])) = pe (l :: c2) ++ [s(zd, b)] := pe_snoc' l c2 b
  have hold : ringE b ((w :: r0', b1) :: st) l c1 c2 =
      (s(b, b1) :: pe (b1 :: bbT st)) ++ (s(b, w) :: (pe (w :: (r0' ++ [b1])) ++
        pe (b1 :: rlT st))) ++ (s(b, z) :: pe (z :: c1t)) ++ (pe (l :: c2) ++ [s(zd, b)]) := by
    rw [ringE, h_bb, h_rl, h_c1, h_c2]
  have hmemL : ∀ e, e ∈ L ↔ e = s(b, b1) ∨ e ∈ pe (b1 :: bbT st) ∨ e = s(b, w) ∨
      e ∈ pe (w :: (r0' ++ [b1])) ∨ e ∈ pe (b1 :: rlT st) ∨ e = s(b, z) ∨ e ∈ pe (z :: c1t) ∨
      e ∈ pe (l :: c2) ∨ e = s(zd, b) := by
    intro e
    rw [heq, List.mem_toFinset, hold]
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      or_assoc]
  have hnb : ∀ t, s(b, t) ∈ L → t = b1 ∨ t = w ∨ t = z ∨ t = zd := by
    intro t ht
    rcases (hmemL _).1 ht with h | h | h | h | h | h | h | h | h
    · exact Or.inl (Sym2.congr_right.1 h)
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left b t)) nb_bb
    · exact Or.inr (Or.inl (Sym2.congr_right.1 h))
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left b t)) nb_r
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left b t)) nb_rl
    · exact Or.inr (Or.inr (Or.inl (Sym2.congr_right.1 h)))
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left b t)) nb_c1
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left b t)) nb_c2
    · rw [@Sym2.eq_swap _ zd b] at h
      exact Or.inr (Or.inr (Or.inr (Sym2.congr_right.1 h)))
  have hbzL : s(b, z) ∈ L := (hmemL _).2 (by tauto)
  have hyb : y ≠ b := fun h => hy0 _ hbzL (by rw [h]; exact Sym2.mem_mk_left _ _)
  have hyz : y ≠ z := fun h => hy0 _ hbzL (by rw [h]; exact Sym2.mem_mk_right _ _)
  have hbz : b ≠ z := fun h => nb_c1 (by rw [h]; exact List.mem_cons_self)
  have hZ0 : InZ L b y z :=
    ⟨Ne.symm hbz, Ne.symm hyz, Or.inl ⟨hbzL, fun h => hy0 _ h (Sym2.mem_mk_left _ _)⟩⟩
  obtain ⟨P', hP', hlen, heqv, hZt, htz, hL', -⟩ := switch_spec (Ne.symm hyb) hP hZ0
  revert hZt htz hL'
  generalize pairZ b y P z = t
  intro hZt htz hL'
  have hbtL : s(b, t) ∈ L := by
    rcases hZt.2.2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (fun h' => hy0 _ h' (Sym2.mem_mk_left _ _))
  have huU : b ∈ U := hU _ hbzL b (Sym2.mem_mk_left _ _)
  have hzU : z ∈ U := hU _ hbzL z (Sym2.mem_mk_right _ _)
  have htU : t ∈ U := hU _ hbtL t (Sym2.mem_mk_right _ _)
  have hUP' : LeaveIn U P' := fun e he => by
    rw [hL'] at he
    exact Loc.leaveIn_symmDiff hU (Loc.four_in huU hyU hzU htU) e he
  have hEqU : EquivOff U P P' := Loc.equivOff_of_switch huU hyU heqv
  have hcard' : (leave (completeEdges V) P').card = L.card := card_leave_eq hP hP' hlen
  have hcardL : L.card = (ringE b ((w :: r0', b1) :: st) l c1 c2).length := by
    rw [heq, List.toFinset_card_of_nodup hend]
  have hyE : ∀ x, s(y, x) ∉ L := fun x h => hy0 _ h (Sym2.mem_mk_left _ _)
  have hlenold : (ringE b ((w :: r0', b1) :: st) l c1 c2).length =
      (pe (b1 :: bbT st)).length + (pe (w :: (r0' ++ [b1]))).length +
        (pe (b1 :: rlT st)).length + (pe (z :: c1t)).length + (pe (l :: c2)).length + 4 := by
    rw [hold]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨P', hP', hlen, hUP', hEqU, ?_⟩
  rcases hnb t hbtL with ht | ht | ht | ht
  · -- terminus `b₁`: the ring `b₁ :: y :: c1 ++ l :: c2 ++ b :: r0`
    subst t
    right; left
    have hnew : ringE b1 st l (y :: c1) (c2 ++ b :: w :: r0') =
        pe (b1 :: bbT st) ++ pe (b1 :: rlT st) ++ (s(b1, y) :: s(y, z) :: pe (z :: c1t)) ++
          ((pe (l :: c2) ++ [s(zd, b)]) ++ (s(b, w) :: pe (w :: (r0' ++ [b1])))) := by
      rw [ringE]
      congr 1
      · rw [List.cons_append, pe_cons_cons, hz, pe_cons_cons]
      · have e1 : l :: ((c2 ++ b :: w :: r0') ++ [b1]) = (l :: c2) ++ b :: (w :: (r0' ++ [b1])) := by
          simp
        rw [e1, pe_append, List.cons_append, pe_snoc', pe_cons_cons]
    have hs : leave (completeEdges V) P' ⊆ (ringE b1 st l (y :: c1) (c2 ++ b :: w :: r0')).toFinset := by
      rw [hL']
      apply symmDiff_sub
      · intro e he n1 n2 n3 n4
        have he' : e ∈ L := he
        rw [hmemL] at he'
        rw [List.mem_toFinset, hnew]
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false]
        tauto
      · intro e hn he
        rw [List.mem_toFinset, hnew]
        rcases he with rfl | rfl | rfl | rfl
        · exact absurd hbzL hn
        · simp
        · exact absurd hbtL hn
        · rw [@Sym2.eq_swap _ y b1]; simp
    have hc : (ringE b1 st l (y :: c1) (c2 ++ b :: w :: r0')).length ≤
        (leave (completeEdges V) P').card := by
      rw [hcard', hcardL, hlenold, hnew]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨heq', hnd'⟩ := eq_of_sub_card hs hc
    exact ⟨hne', hlast', nodup_of_count_le hV1 (by count_tac), hnd', heq'⟩
  · -- terminus `w`: the ring `b₁ :: r0.reverse ++ y :: c1 ++ l :: c2 ++ [b]`
    subst t
    right; right
    have hnew : ringE b1 st l ((w :: r0').reverse ++ y :: c1) (c2 ++ [b]) =
        pe (b1 :: bbT st) ++ pe (b1 :: rlT st) ++
          ((pe (w :: (r0' ++ [b1]))).reverse ++ [s(w, y)] ++ (s(y, z) :: pe (z :: c1t))) ++
          (pe (l :: c2) ++ [s(zd, b)] ++ [s(b, b1)]) := by
      rw [ringE]
      congr 1
      · congr 1
        have e1 : b1 :: (((w :: r0').reverse ++ y :: c1) ++ [l]) =
            (b1 :: (r0'.reverse ++ [w])) ++ y :: (c1 ++ [l]) := by simp
        rw [e1, pe_append, hz, pe_cons_cons, List.cons_append, pe_snoc',
          lastOr_append_single]
        congr 2
        rw [← pe_reverse]
        congr 1
        simp
      · have e1 : l :: ((c2 ++ [b]) ++ [b1]) = (l :: c2) ++ b :: [b1] := by simp
        rw [e1, pe_append, List.cons_append, pe_snoc', pe_cons_cons, pe_single]
    have hs : leave (completeEdges V) P' ⊆
        (ringE b1 st l ((w :: r0').reverse ++ y :: c1) (c2 ++ [b])).toFinset := by
      rw [hL']
      apply symmDiff_sub
      · intro e he n1 n2 n3 n4
        have he' : e ∈ L := he
        rw [hmemL] at he'
        rw [List.mem_toFinset, hnew]
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false, List.mem_reverse]
        tauto
      · intro e hn he
        rw [List.mem_toFinset, hnew]
        rcases he with rfl | rfl | rfl | rfl
        · exact absurd hbzL hn
        · simp
        · exact absurd hbtL hn
        · rw [@Sym2.eq_swap _ y w]; simp
    have hc : (ringE b1 st l ((w :: r0').reverse ++ y :: c1) (c2 ++ [b])).length ≤
        (leave (completeEdges V) P').card := by
      rw [hcard', hcardL, hlenold, hnew]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
      omega
    obtain ⟨heq', hnd'⟩ := eq_of_sub_card hs hc
    exact ⟨hne', hlast', nodup_of_count_le hV1 (by count_tac), hnd', heq'⟩
  · exact absurd ht htz
  · -- terminus `zd`: the chain `(b₁, b, r0) · … · (l, c2, y, c1)`
    subst t
    left
    have hnew : chainE b1 st l (b :: w :: r0') (c2 ++ y :: c1) =
        pe (b1 :: bbT st) ++ pe (b1 :: rlT st) ++
          (s(b, b1) :: s(b, w) :: pe (w :: (r0' ++ [b1]))) ++
          ((pe (l :: c2) ++ [s(zd, y)]) ++ (s(y, z) :: pe (z :: c1t))) := by
      rw [chainE]
      congr 1
      · congr 1
        rw [cycleEdges_cons, show s(b, b1) = s(b1, b) from Sym2.eq_swap]
        rfl
      · rw [cycleEdges_cons]
        have e1 : l :: ((c2 ++ y :: c1) ++ [l]) = (l :: c2) ++ y :: (c1 ++ [l]) := by simp
        rw [e1, pe_append, List.cons_append, pe_snoc', hz, pe_cons_cons]
    have hq2 : 2 ≤ (c2 ++ y :: c1).length := by
      rcases hc12 with h | h
      · have := List.length_pos_iff.2 h
        simp only [List.length_append, List.length_cons]; omega
      · have := List.length_pos_iff.2 h
        simp only [List.length_append, List.length_cons]; omega
    have hs : leave (completeEdges V) P' ⊆
        (chainE b1 st l (b :: w :: r0') (c2 ++ y :: c1)).toFinset := by
      rw [hL']
      apply symmDiff_sub
      · intro e he n1 n2 n3 n4
        have he' : e ∈ L := he
        rw [hmemL] at he'
        rw [List.mem_toFinset, hnew]
        rw [@Sym2.eq_swap _ b zd] at n3
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false]
        tauto
      · intro e hn he
        rw [List.mem_toFinset, hnew]
        rcases he with rfl | rfl | rfl | rfl
        · exact absurd hbzL hn
        · simp
        · exact absurd hbtL hn
        · rw [@Sym2.eq_swap _ y zd]; simp
    have hc : (chainE b1 st l (b :: w :: r0') (c2 ++ y :: c1)).length ≤
        (leave (completeEdges V) P').card := by
      rw [hcard', hcardL, hlenold, hnew]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨heq', hnd'⟩ := eq_of_sub_card hs hc
    exact ⟨hne', hlast', by simp, hq2, nodup_of_count_le hV1 (by count_tac), hnd', heq'⟩

/-- The smallest ring (`|st| = 1`): two cycles sharing `b`, `b₁` with `b b₁` an edge, i.e. a
`(1, a, b, c)`-diamond; 2.11's diamond lemmas finish (2.9/2.10 alternately, or the switch through
an isolated vertex and 2.8 when `3 ∈ {m₁, m₂}`). -/
theorem ring_base (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {b b1 l : V} {r0 c1 c2 : List V}
    (hR : IsR (leave (completeEdges V) P) b [(r0, b1)] l c1 c2) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁)
    (hm₂ : 3 ≤ m₂) (hm : (leave (completeEdges V) P).card = m₁ + m₂)
    (hy : m₁ = 3 ∨ m₂ = 3 → ∃ y ∈ U, ∀ e ∈ leave (completeEdges V) P, y ∉ e) :
    DecLoc U P m₁ m₂ := by
  obtain ⟨hne, hlast, hvnd, hend, heq⟩ := hR
  have hl : l = b1 := hlast.symm
  subst hl
  rw [rlT_cons, rlT_nil] at hvnd
  have hr0 : r0 ≠ [] := hne _ List.mem_cons_self
  have hE : ringE b [(r0, l)] l c1 c2 = pe (b :: ([] ++ [l])) ++ pe (b :: (r0 ++ [l])) ++
      pe (b :: (c1 ++ [l])) ++ pe (l :: (c2 ++ [b])) := by
    simp [ringE]
  rw [hE] at hend heq
  have hc1 : c1 ≠ [] := by
    rintro rfl
    have := (List.nodup_append.1 (List.nodup_append.1 hend).1).2.2 (s(b, l)) (by simp)
      (s(b, l)) (by simp)
    exact this rfl
  have hc2 : c2 ≠ [] := by
    rintro rfl
    have := (List.nodup_append.1 hend).2.2 (s(b, l)) (by simp) (s(l, b)) (by simp)
    exact this Sym2.eq_swap
  have hrev : pe (b :: (c2.reverse ++ [l])) = (pe (l :: (c2 ++ [b]))).reverse := by
    rw [← pe_reverse]; congr 1; simp
  have hperm : (diamondEdges b l [] r0 c1 c2.reverse).Perm
      (pe (b :: ([] ++ [l])) ++ pe (b :: (r0 ++ [l])) ++ pe (b :: (c1 ++ [l])) ++
        pe (l :: (c2 ++ [b]))) := by
    rw [diamondEdges, hrev]
    exact List.Perm.append_left _ (List.reverse_perm _)
  have hD : IsDiamond (leave (completeEdges V) P) 1 (r0.length + 1) (c1.length + 1)
      (c2.length + 1) := by
    refine ⟨b, l, [], r0, c1, c2.reverse, rfl, rfl, rfl, by simp,
      nodup_of_count_le hvnd (by count_tac), hperm.nodup_iff.2 hend, ?_⟩
    rw [heq]; exact (List.toFinset_eq_of_perm _ _ hperm).symm
  have hcard : (leave (completeEdges V) P).card = r0.length + 1 + (c1.length + 1) +
      (c2.length + 1) + 1 := by
    rw [heq, List.toFinset_card_of_nodup hend]
    simp only [List.length_append, length_pe, List.length_cons, List.length_nil]
    omega
  have ha := List.length_pos_iff.2 hr0
  have hb := List.length_pos_iff.2 hc1
  have hc := List.length_pos_iff.2 hc2
  by_cases h4 : 4 ≤ m₁ ∧ 4 ≤ m₂
  · exact diamond_loop U h4.1 h4.2 _ P _ _ hP hU hD (by omega) (by omega) (by omega)
      (by omega)
  · have h3 : m₁ = 3 ∨ m₂ = 3 := by omega
    obtain ⟨y, hyU, hy0⟩ := hy h3
    exact case1a_diamond U hP hU hyU hy0 hD (by omega) (by omega) (by omega) (by omega) hm₁ hm₂
      h3

end Steps

/-! ## The induction on `s` -/

section Induction

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Rings with `|st| = n + 1` (`(n + 2)`-rings; `n = 0` the diamond case). -/
def RingOK (U : Finset V) (m₁ m₂ n : ℕ) : Prop :=
  ∀ (P : List (List V)) (b l : V) (st : List (List V × V)) (c1 c2 : List V),
    IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
    IsR (leave (completeEdges V) P) b st l c1 c2 → st.length = n + 1 →
    n + 2 ≤ m₁ → n + 2 ≤ m₂ → (leave (completeEdges V) P).card = m₁ + m₂ →
    m₁ + m₂ ≤ U.card + 1 → DecLoc (↑U : Set V) P m₁ m₂

/-- Chains with `|st| = n + 1` (`(n + 3)`-chains). -/
def ChainOK (U : Finset V) (m₁ m₂ n : ℕ) : Prop :=
  ∀ (P : List (List V)) (b l : V) (st : List (List V × V)) (p q : List V),
    IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
    IsC (leave (completeEdges V) P) b st l p q → st.length = n + 1 →
    n + 3 ≤ m₁ → n + 3 ≤ m₂ → (leave (completeEdges V) P).card = m₁ + m₂ →
    m₁ + m₂ ≤ U.card + 1 → DecLoc (↑U : Set V) P m₁ m₂

theorem chainOK_of_ringOK (U : Finset V) {m₁ m₂ n : ℕ} (hR : RingOK U m₁ m₂ n) :
    ChainOK U m₁ m₂ n := by
  intro P b l st p q hP hU hC hlen h1 h2 hc he
  have hst : st ≠ [] := by rintro rfl; simp at hlen
  rcases chain_step (↑U : Set V) hP hU hC hst (by omega) (by omega) hc with hd |
    ⟨P', hP', hl, hU', hE', hR'⟩
  · exact hd
  · exact decLoc_step hl hE' (hR P' b l st q p hP' hU' hR' hlen (by omega) (by omega)
      (by rw [card_leave_eq hP hP' hl]; exact hc) he)

theorem ringOK_zero (U : Finset V) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) :
    RingOK U m₁ m₂ 0 := by
  intro P b l st c1 c2 hP hU hR hlen _ _ hc he
  obtain ⟨⟨r0, b1⟩, rfl⟩ : ∃ pr, st = [pr] := List.length_eq_one_iff.1 hlen
  refine ring_base (↑U : Set V) hP hU hR hm₁ hm₂ hc fun _ => ?_
  obtain ⟨y, hyU, hy0⟩ := hR.exists_iso (U := U) (fun e he x hx => hU e he x hx) (by simp)
    (by omega)
  exact ⟨y, hyU, hy0⟩

theorem ringOK_succ (U : Finset V) {m₁ m₂ n : ℕ} (hR : RingOK U m₁ m₂ n)
    (hC : ChainOK U m₁ m₂ n) : RingOK U m₁ m₂ (n + 1) := by
  intro P b l st c1 c2 hP hU hRP hlen h1 h2 hc he
  obtain ⟨⟨r0, b1⟩, st', rfl⟩ : ∃ pr st', st = pr :: st' := by
    rcases st with _ | ⟨pr, st'⟩
    · simp at hlen
    · exact ⟨pr, st', rfl⟩
  have hlen' : st'.length = n + 1 := by simpa using hlen
  obtain ⟨y, hyU, hy0⟩ := hRP.exists_iso (U := U) (fun e he x hx => hU e he x hx) (by simp)
    (by omega)
  obtain ⟨P', hP', hl, hU', hE', hcase⟩ := ring_step (↑U : Set V) hP hU hRP hyU hy0
  have hc' : (leave (completeEdges V) P').card = m₁ + m₂ := by
    rw [card_leave_eq hP hP' hl]; exact hc
  refine decLoc_step hl hE' ?_
  rcases hcase with h | h | h
  · exact hC P' b1 l st' _ _ hP' hU' h hlen' (by omega) (by omega) hc' he
  · exact hR P' b1 l st' _ _ hP' hU' h hlen' (by omega) (by omega) hc' he
  · exact hR P' b1 l st' _ _ hP' hU' h hlen' (by omega) (by omega) hc' he

theorem ringOK_chainOK (U : Finset V) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) :
    ∀ n, RingOK U m₁ m₂ n ∧ ChainOK U m₁ m₂ n := by
  intro n
  induction n with
  | zero =>
    have h := ringOK_zero U hm₁ hm₂
    exact ⟨h, chainOK_of_ringOK U h⟩
  | succ n ih =>
    have h := ringOK_succ U ih.1 ih.2
    exact ⟨h, chainOK_of_ringOK U h⟩

end Induction

/-! ## From `IsChain` to the explicit form -/

section Conv

variable {V : Type*} [DecidableEq V]

/-- Dropping the first cycle of a chain with at least three cycles leaves a chain. -/
theorem IsChainSeq.drop1 {c : List V} {A : List (List V)} {x0 : V} {x : List V}
    (h : IsChainSeq (c :: A) (x0 :: x)) (hA : 2 ≤ A.length) : IsChainSeq A x where
  two_le := hA
  isCycle := fun d hd => h.isCycle d (List.mem_cons_of_mem _ hd)
  length_x := by have := h.length_x; simp at this; omega
  meet := fun i hi y => by
    have := h.meet (i + 1) (by simp; omega) y
    simpa using this
  apart := fun i j hj hij y hy => by
    have := h.apart (i + 1) (j + 1) (by simp; omega) (by omega) y (by simpa using hy)
    simpa using this
  adj := fun i hi => by
    have hlx := h.length_x
    simp only [List.length_cons] at hlx
    have hx := h.adj (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at hx
    rw [cycs_cons, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exfalso
      have hm := ((h.meet (i + 1) (by simp; omega) x[i]).2 (by simp)).2
      have hxc : x[i] ∈ c := mem_of_mem_cycleEdges (mem_cyc.1 hx) (Sym2.mem_mk_left _ _)
      exact h.apart 0 (i + 2) (by simp; omega) (by omega) x[i] (by simpa using hxc) hm
    · exact hx

theorem mem_rot {l : List V} {k : ℕ} {a : V} {t : List V} (h : l.rotate k = a :: t) {v : V}
    (hv : v ∈ t) : v ∈ l := by
  have : v ∈ l.rotate k := by rw [h]; exact List.mem_cons_of_mem _ hv
  exact List.mem_rotate.1 this

theorem cycleEdges_rot {l : List V} {k : ℕ} {a : V} {t : List V} (h : l.rotate k = a :: t)
    {e : Sym2 V} : e ∈ cycleEdges l ↔ e ∈ cycleEdges (a :: t) := by
  rw [← h]; exact (cycleEdges_rotate l k).mem_iff.symm

set_option maxHeartbeats 2000000 in
/-- Every chain `c :: A` with junctions `x0 :: x` is an explicit chain with ladder from `x0`:
the first cycle is `c` (rotated), the last is the last cycle (rotated), `l` the last junction. -/
theorem chain_expl : ∀ (A : List (List V)) (c : List V) (x0 : V) (x : List V),
    IsChainSeq (c :: A) (x0 :: x) → ∃ (st : List (List V × V)) (l : V) (p q : List V) (k k' : ℕ),
      IsC (cycs (c :: A)) x0 st l p q ∧ st.length + 1 = A.length ∧ c.rotate k = x0 :: p ∧
      l = (x0 :: x).getLast (by simp) ∧ ((c :: A).getLast (by simp)).rotate k' = l :: q := by
  intro A
  induction A with
  | nil => intro c x0 x h; have := h.two_le; simp at this
  | cons d A ih =>
    intro c x0 x h
    have hlx := h.length_x
    simp only [List.length_cons] at hlx
    have hcc := h.isCycle c List.mem_cons_self
    have hnde := h.nodup_edgesOf
    rcases A with _ | ⟨d', A'⟩
    · -- two cycles
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.length_nil] at hlx; omega)
      have hdc := h.isCycle d (by simp)
      have hx0 : x0 ∈ c ∧ x0 ∈ d := by simpa using (h.meet 0 (by simp) x0).2 (by simp)
      have hcd : ∀ v, v ∈ c → v ∈ d → v = x0 := fun v h1 h2 => by
        simpa using (h.meet 0 (by simp) v).1 ⟨by simpa using h1, by simpa using h2⟩
      obtain ⟨k, p, hk⟩ := exists_rotate_eq_cons hx0.1
      obtain ⟨k', q, hk'⟩ := exists_rotate_eq_cons hx0.2
      have hpn : (x0 :: p).Nodup := by rw [← hk]; exact List.nodup_rotate.2 hcc.1
      have hqn : (x0 :: q).Nodup := by rw [← hk']; exact List.nodup_rotate.2 hdc.1
      have hpl : p.length + 1 = c.length := by
        have := congrArg List.length hk; simp at this; omega
      have hql : q.length + 1 = d.length := by
        have := congrArg List.length hk'; simp at this; omega
      have hc3 := hcc.2
      have hd3 := hdc.2
      have hvnd : (x0 :: (rlT ([] : List (List V × V)) ++ (p ++ q))).Nodup := by
        rw [rlT_nil, List.nil_append, List.nodup_cons]
        refine ⟨?_, List.nodup_append.2 ⟨(List.nodup_cons.1 hpn).2, (List.nodup_cons.1 hqn).2,
          fun a ha b hb hab => ?_⟩⟩
        · intro h'
          rcases List.mem_append.1 h' with h' | h'
          · exact (List.nodup_cons.1 hpn).1 h'
          · exact (List.nodup_cons.1 hqn).1 h'
        · subst hab
          have := hcd a (mem_rot hk ha) (mem_rot hk' hb)
          subst this
          exact (List.nodup_cons.1 hpn).1 ha
      have hs : cycs [c, d] ⊆ (chainE x0 [] x0 p q).toFinset := by
        intro e he
        rw [List.mem_toFinset, chainE]
        obtain ⟨c', hc', hec⟩ := mem_cycs.1 he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ ((cycleEdges_rot hk).1 hec))
        · exact List.mem_append_right _ ((cycleEdges_rot hk').1 hec)
      have hc : (chainE x0 [] x0 p q).length ≤ (cycs [c, d]).card := by
        rw [card_cycs hnde]
        simp only [chainE, bbT_nil, rlT_nil, List.length_append, length_cycleEdges,
          List.length_cons, pe_single, List.length_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        omega
      obtain ⟨heq, hend⟩ := eq_of_sub_card hs hc
      exact ⟨[], x0, p, q, k, k', ⟨by simp, rfl, by omega, by omega, hvnd, hend, heq⟩, rfl, hk,
        rfl, by simpa using hk'⟩
    · -- at least three cycles: peel `c`
      obtain ⟨x1, x', rfl⟩ : ∃ x1 x', x = x1 :: x' := by
        rcases x with _ | ⟨x1, x'⟩
        · simp at hlx
        · exact ⟨x1, x', rfl⟩
      have h' := IsChainSeq.drop1 h (by simp)
      obtain ⟨st', l, p', q', k1, k1', hC, hlen, hk1, hl, hk1'⟩ := ih d x1 x' h'
      have hdc := h.isCycle d (by simp)
      have hx0 : x0 ∈ c ∧ x0 ∈ d := by simpa using (h.meet 0 (by simp) x0).2 (by simp)
      have hcd : ∀ v, v ∈ c → v ∈ d → v = x0 := fun v h1 h2 => by
        simpa using (h.meet 0 (by simp) v).1 ⟨by simpa using h1, by simpa using h2⟩
      have hx1' := (h.meet 1 (by simp) x1).2 (by simp)
      have hx1 : x1 ∈ d ∧ x1 ∈ d' := ⟨hx1'.1, hx1'.2⟩
      -- `c` meets the rest only in `x0`
      have hcrest : ∀ a ∈ c, ∀ e ∈ cycs (d :: d' :: A'), a ∈ e → a = x0 := by
        intro a ha e he hae
        obtain ⟨c', hc', hec⟩ := mem_cycs.1 he
        have hac' := mem_of_mem_cycleEdges hec hae
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        rcases j with _ | j
        · exact hcd a ha (by simpa using hac')
        · exfalso
          exact h.apart 0 (j + 2) (by simp at hj ⊢; omega) (by omega) a (by simpa using ha)
            (by simpa using hac')
      -- the edge `x0 x1` lies in `d`
      have hadj := h.adj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj
      have hed : s(x1, x0) ∈ cycleEdges (x1 :: p') := by
        rw [cycs_cons, Finset.mem_union] at hadj
        rcases hadj with hadj | hadj
        · exfalso
          have hx1c := mem_of_mem_cycleEdges (mem_cyc.1 hadj) (Sym2.mem_mk_right x0 x1)
          exact h.apart 0 2 (by simp) (by omega) x1 (by simpa using hx1c) (by simpa using hx1.2)
        · rw [cycs_cons, Finset.mem_union] at hadj
          rcases hadj with hadj | hadj
          · rw [← cycleEdges_rot hk1, Sym2.eq_swap]; exact mem_cyc.1 hadj
          · exfalso
            obtain ⟨c', hc', hec⟩ := mem_cycs.1 hadj
            have hx0c' := mem_of_mem_cycleEdges hec (Sym2.mem_mk_left x0 x1)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
            exact h.apart 0 (j + 2) (by simp at hj ⊢; omega) (by omega) x0
              (by simpa using hx0.1) (by simpa using hx0c')
      have hp'n : (x1 :: p').Nodup := by rw [← hk1]; exact List.nodup_rotate.2 hdc.1
      obtain ⟨hne, hlast, hp, hq, hvnd, hend, heq⟩ := hC
      have hp'ne : p' ≠ [] := by rintro rfl; simp at hp
      -- the new first step
      obtain ⟨r, hr, hrp, hrE, hrl⟩ : ∃ r : List V, r ≠ [] ∧
          (∀ e, (x0 :: (r ++ (x1 :: rlT st' ++ q'))).count e =
            (x1 :: (rlT st' ++ (p' ++ q'))).count e) ∧
          (∀ e ∈ cycleEdges (x1 :: p'), e = s(x0, x1) ∨ e ∈ pe (x0 :: (r ++ [x1]))) ∧
          r.length + 1 = p'.length := by
        rcases nbr_split hp'n hp'ne hed with ⟨r, rfl⟩ | ⟨r', rfl⟩
        · refine ⟨r, ?_, by count_tac, ?_, by simp⟩
          · rintro rfl; simp at hp
          · intro e he
            rw [cycleEdges_cons, List.cons_append, pe_cons_cons, List.mem_cons] at he
            rcases he with rfl | he
            · exact Or.inl (by first | rfl | exact Sym2.eq_swap)
            · exact Or.inr he
        · refine ⟨r'.reverse, ?_, by count_tac, ?_, by simp⟩
          · intro h0; rw [List.reverse_eq_nil_iff] at h0; subst h0; simp at hp
          · intro e he
            rw [cycleEdges_cons, pe_snoc', List.mem_append, List.mem_singleton,
              lastOr_append_single] at he
            rcases he with he | rfl
            · right
              rw [show x0 :: (r'.reverse ++ [x1]) = (x1 :: (r' ++ [x0])).reverse by simp,
                pe_reverse, List.mem_reverse]
              exact he
            · exact Or.inl (by first | rfl | exact Sym2.eq_swap)
      obtain ⟨k, pc, hk⟩ := exists_rotate_eq_cons hx0.1
      have hpcn : (x0 :: pc).Nodup := by rw [← hk]; exact List.nodup_rotate.2 hcc.1
      have hpcl : pc.length + 1 = c.length := by
        have := congrArg List.length hk; simp at this; omega
      have hc3 := hcc.2
      have hold := nodup_of_count_le hvnd (fun e => (hrp e).le)
      have hvnd' : (x0 :: (rlT ((r, x1) :: st') ++ (pc ++ q'))).Nodup := by
        have hdis : ∀ a ∈ pc, a ∉ x0 :: (r ++ (x1 :: rlT st' ++ q')) := by
          intro a ha ha'
          have hac := mem_rot hk ha
          have hold' : a ∈ x1 :: (rlT st' ++ (p' ++ q')) := by
            rw [← List.count_pos_iff, ← hrp]; exact List.count_pos_iff.2 ha'
          obtain ⟨e, he, hae⟩ := IsC.mem_edge ⟨hne, hlast, hp, hq, hvnd, hend, heq⟩ hold'
          have := hcrest a hac e he hae
          subst this
          exact (List.nodup_cons.1 hpcn).1 ha
        have hall : (pc ++ x0 :: (r ++ (x1 :: rlT st' ++ q'))).Nodup :=
          List.nodup_append.2 ⟨(List.nodup_cons.1 hpcn).2, hold,
            fun a ha b hb hab => hdis a ha (hab ▸ hb)⟩
        rw [rlT_cons]
        exact nodup_of_count_le hall (by count_tac)
      have hs : cycs (c :: d :: d' :: A') ⊆ (chainE x0 ((r, x1) :: st') l pc q').toFinset := by
        intro e he
        rw [List.mem_toFinset, chainE, bbT_cons, rlT_cons, pe_cons_cons]
        have hrail := pe_append (x0 :: r) x1 (rlT st')
        simp only [List.cons_append] at hrail
        rw [hrail]
        rw [cycs_cons, Finset.mem_union] at he
        rcases he with he | he
        · exact List.mem_append_left _ (List.mem_append_right _ ((cycleEdges_rot hk).1
            (mem_cyc.1 he)))
        · rw [heq, List.mem_toFinset, chainE] at he
          simp only [List.mem_append, List.mem_cons] at he ⊢
          rcases he with ((he | he) | he) | he
          · exact Or.inl (Or.inl (Or.inl (Or.inr he)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr he)))
          · rcases hrE e he with h1 | h1
            · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
            · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
          · exact Or.inr he
      have hc : (chainE x0 ((r, x1) :: st') l pc q').length ≤ (cycs (c :: d :: d' :: A')).card := by
        have hcard := card_cycs hnde
        have hcard' : (cycs (d :: d' :: A')).card = (chainE x1 st' l p' q').length := by
          rw [heq, List.toFinset_card_of_nodup hend]
        have hsplit : (cycs (c :: d :: d' :: A')).card =
            c.length + (cycs (d :: d' :: A')).card := by
          rw [hcard, card_cycs h'.nodup_edgesOf]
          simp
        rw [hsplit, hcard']
        simp only [chainE, bbT_cons, rlT_cons, List.length_append, length_cycleEdges, length_pe,
          List.length_cons]
        omega
      obtain ⟨heq', hend'⟩ := eq_of_sub_card hs hc
      refine ⟨(r, x1) :: st', l, pc, q', k, k1', ⟨?_, ?_, by omega, hq, hvnd', hend', heq'⟩,
        by simp at hlen ⊢; omega, hk, by rw [hl]; simp, by simpa using hk1'⟩
      · intro pr hpr
        rcases List.mem_cons.1 hpr with rfl | hpr
        · exact hr
        · exact hne pr hpr
      · rw [bbT_cons, lastOr_cons', hlast]

end Conv

/-! ## Asym Lemma 2.12 -/

section Main

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An `s`-chain leave (`s ≥ 3`) is an explicit chain with `s - 2` ladder steps. -/
theorem isC_of_isSChain {L : Finset (Sym2 V)} {s : ℕ} (hs : 3 ≤ s) (h : IsSChain L s) :
    ∃ (b l : V) (st : List (List V × V)) (p q : List V), IsC L b st l p q ∧
      st.length + 2 = s := by
  obtain ⟨as, has, A, x, hA, hmap, rfl⟩ := h
  have hAl : A.length = s := by rw [← has, ← hmap, List.length_map]
  obtain ⟨c, A', rfl⟩ : ∃ c A', A = c :: A' := by
    rcases A with _ | ⟨c, A'⟩
    · simp at hAl; omega
    · exact ⟨c, A', rfl⟩
  obtain ⟨x0, x', rfl⟩ : ∃ x0 x', x = x0 :: x' := by
    have := hA.length_x
    rcases x with _ | ⟨x0, x'⟩
    · simp only [List.length_cons, List.length_nil] at this hAl; omega
    · exact ⟨x0, x', rfl⟩
  obtain ⟨st, l, p, q, -, -, hC, hlen, -⟩ := chain_expl A' c x0 x' hA
  exact ⟨x0, l, st, p, q, hC, by simp at hAl; omega⟩

/-- **Asym Lemma 2.12, chain case, `U`-local** (the form 2.14 and V Lemma 26 use): if the leave
of an `(M)*`-packing lies in `U`, is an `s`-chain (`s ≥ 3`) with `e = m₁ + m₂` edges, `m₁, m₂ ≥ s`
and `e ≤ |U| + 1`, then there is an `(M, m₁, m₂)*`-decomposition whose new cycles lie in `U` and
which agrees with `P` off `U`. -/
theorem asym_2_12_local (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {s m₁ m₂ : ℕ} (hs : 3 ≤ s) (h1 : s ≤ m₁) (h2 : s ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂) (he : m₁ + m₂ ≤ U.card + 1)
    (hH : IsSChain (leave (completeEdges V) P) s) : DecLoc (↑U : Set V) P m₁ m₂ := by
  obtain ⟨b, l, st, p, q, hC, hlen⟩ := isC_of_isSChain hs hH
  exact (ringOK_chainOK U (by omega) (by omega) (s - 3)).2 P b l st p q hP hU hC (by omega)
    (by omega) (by omega) hcard he

end Main

end RG

end Alspach
