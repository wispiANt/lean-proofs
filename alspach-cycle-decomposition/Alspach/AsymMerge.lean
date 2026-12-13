module

public import Alspach.AsymPath

@[expose] public section

/-!
# Asym Lemma 2.13 (chain + cycle merge), `n` odd

Bryant-Horsley 2010, Lemma 2.13 (p. 1265): the leave `L` has a component `H` which is an
`(a1, …, as)`-chain and another component `C` which is a `c`-cycle. Then a switch gives a packing
whose leave is `(L \ (H ∪ C)) ∪ H'`, `H'` an `(a1, …, as, c)`-chain or an
`(a1, …, a_{s-1}, a_s + c)`-chain with `V(H') ⊆ V(H) ∪ V(C)`.

Lean form. `L = cycs A ∪ cyc c ∪ R` with `IsChainSeq A x` (the chain `H`), `c` a cycle, and `H`,
`C` components: `c` meets no cycle of `A`, and no edge of `R` (the rest of the leave) touches a
vertex of `H` or `C`. The switch is the paper's: `u` a vertex of `C` (we take the head of `c`),
`y` a neighbour, in the end-cycle `A_s`, of the degree-4 vertex `x_{s-1}` of `A_s`, origin `z` a
neighbour of `u` in `C`. Terminus `z†` (other neighbour of `u`): `H' = A ++ [C']`,
`C' = (y, z, …, z†)`. Terminus a neighbour of `y` in `A_s` (`x_{s-1}` or the other one):
`H' = A_0 ++ [D]`, `D` the merged `(a_s + c)`-cycle.

Helpers: `IsChainSeq.last_junction`, `IsChainSeq.not_mem_init`, `IsChainSeq.snoc` (add an
end-cycle), `IsChainSeq.replaceLast` (replace the end-cycle). Main result: `asym_2_13`.
-/

namespace Alspach

open Finset

section ChainOps

variable {V : Type*} [DecidableEq V]

theorem getElem_snoc_lt {α : Type*} {l : List α} {a : α} {i : ℕ} (h : i < l.length)
    {h' : i < (l ++ [a]).length} : (l ++ [a])[i] = l[i] := List.getElem_append_left h

theorem getElem_snoc_eq {α : Type*} {l : List α} {a : α} {i : ℕ} (h : i = l.length)
    {h' : i < (l ++ [a]).length} : (l ++ [a])[i] = a := by
  subst h; simp

/-- The last junction `x_{s-1}` lies on the end-cycle `A_s`. -/
theorem IsChainSeq.last_junction {A0 : List (List V)} {As x0 : List V} {w : V}
    (hA : IsChainSeq (A0 ++ [As]) (x0 ++ [w])) : A0.length = x0.length + 1 ∧ w ∈ As := by
  have hl : A0.length = x0.length + 1 := by
    have := hA.length_x
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine ⟨hl, ?_⟩
  have hL1 : (A0 ++ [As]).length = A0.length + 1 := by simp
  have h := (hA.meet x0.length (by omega) w).2
    (getElem_snoc_eq (l := x0) (a := w) (i := x0.length) rfl).symm
  have h2 := h.2
  rwa [getElem_snoc_eq (l := A0) (a := As) (i := x0.length + 1) (by omega)] at h2

/-- A vertex of the end-cycle other than `x_{s-1}` lies on no other cycle of the chain. -/
theorem IsChainSeq.not_mem_init {A0 : List (List V)} {As x0 : List V} {w a : V}
    (hA : IsChainSeq (A0 ++ [As]) (x0 ++ [w])) (ha : a ∈ As) (haw : a ≠ w) :
    ∀ B ∈ A0, a ∉ B := by
  obtain ⟨hl, -⟩ := hA.last_junction
  have hL1 : (A0 ++ [As]).length = A0.length + 1 := by simp
  intro B hB haB
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  by_cases hix : i = x0.length
  · subst hix
    have h := (hA.meet x0.length (by omega) a).1
      ⟨by rw [getElem_snoc_lt (l := A0) (a := As) (i := x0.length) (by omega)]; exact haB,
       by rw [getElem_snoc_eq (l := A0) (a := As) (i := x0.length + 1) (by omega)]; exact ha⟩
    rw [getElem_snoc_eq (l := x0) (a := w) (i := x0.length) rfl] at h
    exact haw h
  · have h := hA.apart i A0.length (by omega) (by omega) a
      (by rw [getElem_snoc_lt (l := A0) (a := As) (i := i) hi]; exact haB)
    rw [getElem_snoc_eq (l := A0) (a := As) (i := A0.length) rfl] at h
    exact h ha

/-- Adding an end-cycle `C` at a vertex `y ≠ x_{s-1}` of `A_s` adjacent to `x_{s-1}`. -/
theorem IsChainSeq.snoc {A0 : List (List V)} {As C x0 : List V} {w y : V}
    (hA : IsChainSeq (A0 ++ [As]) (x0 ++ [w])) (hC : IsCycleList C) (hyAs : y ∈ As)
    (hyw : y ≠ w) (hyC : y ∈ C) (hCo : ∀ a ∈ C, a ≠ y → ∀ B ∈ A0 ++ [As], a ∉ B)
    (hwy : s(w, y) ∈ cyc As) :
    IsChainSeq (A0 ++ [As] ++ [C]) (x0 ++ [w] ++ [y]) := by
  obtain ⟨hl, -⟩ := hA.last_junction
  have hyo := hA.not_mem_init hyAs hyw
  have hL1 : (A0 ++ [As]).length = A0.length + 1 := by simp
  have hL2 : (A0 ++ [As] ++ [C]).length = A0.length + 2 := by simp
  have hX1 : (x0 ++ [w]).length = x0.length + 1 := by simp
  have hX2 : (x0 ++ [w] ++ [y]).length = x0.length + 2 := by simp
  refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩
  · intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · exact hA.isCycle B hB
    · rw [List.mem_singleton] at hB; subst hB; exact hC
  · intro i hi z
    by_cases hlt : i + 1 < (A0 ++ [As]).length
    · rw [getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := i) (by omega),
        getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := i + 1) hlt,
        getElem_snoc_lt (l := x0 ++ [w]) (a := y) (i := i) (by omega)]
      exact hA.meet i hlt z
    · rw [getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := i) (by omega),
        getElem_snoc_eq (l := A0 ++ [As]) (a := C) (i := i + 1) (by omega),
        getElem_snoc_eq (l := x0 ++ [w]) (a := y) (i := i) (by omega),
        getElem_snoc_eq (l := A0) (a := As) (i := i) (by omega)]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hne
        exact hCo z h2 hne As (by simp) h1
      · rintro rfl
        exact ⟨hyAs, hyC⟩
  · intro i j hj hij z hz
    by_cases hjl : j < (A0 ++ [As]).length
    · rw [getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := j) hjl]
      rw [getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := i) (by omega)] at hz
      exact hA.apart i j hjl hij z hz
    · rw [getElem_snoc_eq (l := A0 ++ [As]) (a := C) (i := j) (by omega)]
      rw [getElem_snoc_lt (l := A0 ++ [As]) (a := C) (i := i) (by omega),
        getElem_snoc_lt (l := A0) (a := As) (i := i) (by omega)] at hz
      have hiA0 : i < A0.length := by omega
      intro hzC
      by_cases hzy : z = y
      · subst hzy
        exact hyo _ (List.getElem_mem hiA0) hz
      · exact hCo z hzC hzy _ (List.mem_append_left _ (List.getElem_mem hiA0)) hz
  · intro i hi
    rw [cycs_append]
    by_cases hlt : i + 1 < (x0 ++ [w]).length
    · rw [getElem_snoc_lt (l := x0 ++ [w]) (a := y) (i := i) (by omega),
        getElem_snoc_lt (l := x0 ++ [w]) (a := y) (i := i + 1) hlt]
      exact Finset.mem_union_left _ (hA.adj i hlt)
    · rw [getElem_snoc_lt (l := x0 ++ [w]) (a := y) (i := i) (by omega),
        getElem_snoc_eq (l := x0 ++ [w]) (a := y) (i := i + 1) (by omega),
        getElem_snoc_eq (l := x0) (a := w) (i := i) (by omega)]
      exact Finset.mem_union_left _ (cyc_subset_cycs (by simp) hwy)

/-- Replacing the end-cycle `A_s` by a cycle `D` through `x_{s-1}` whose other vertices are on
`A_s` or on no cycle of `A_1, …, A_{s-1}`. -/
theorem IsChainSeq.replaceLast {A0 : List (List V)} {As D x0 : List V} {w : V}
    (hA : IsChainSeq (A0 ++ [As]) (x0 ++ [w])) (hD : IsCycleList D) (hwD : w ∈ D)
    (hDv : ∀ a ∈ D, a ∈ As ∨ ∀ B ∈ A0, a ∉ B) : IsChainSeq (A0 ++ [D]) (x0 ++ [w]) := by
  obtain ⟨hl, -⟩ := hA.last_junction
  have hL1 : (A0 ++ [As]).length = A0.length + 1 := by simp
  have hL2 : (A0 ++ [D]).length = A0.length + 1 := by simp
  have hX1 : (x0 ++ [w]).length = x0.length + 1 := by simp
  refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩
  · intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · exact hA.isCycle B (List.mem_append_left _ hB)
    · rw [List.mem_singleton] at hB; subst hB; exact hD
  · intro i hi z
    by_cases hlt : i + 1 < A0.length
    · rw [getElem_snoc_lt (l := A0) (a := D) (i := i) (by omega),
        getElem_snoc_lt (l := A0) (a := D) (i := i + 1) hlt]
      have h := hA.meet i (by omega) z
      rwa [getElem_snoc_lt (l := A0) (a := As) (i := i) (by omega),
        getElem_snoc_lt (l := A0) (a := As) (i := i + 1) hlt] at h
    · rw [getElem_snoc_lt (l := A0) (a := D) (i := i) (by omega),
        getElem_snoc_eq (l := A0) (a := D) (i := i + 1) (by omega),
        getElem_snoc_eq (l := x0) (a := w) (i := i) (by omega)]
      have h := hA.meet i (by omega) z
      rw [getElem_snoc_lt (l := A0) (a := As) (i := i) (by omega),
        getElem_snoc_eq (l := A0) (a := As) (i := i + 1) (by omega),
        getElem_snoc_eq (l := x0) (a := w) (i := i) (by omega)] at h
      constructor
      · rintro ⟨h1, h2⟩
        rcases hDv z h2 with h3 | h3
        · exact h.1 ⟨h1, h3⟩
        · exact absurd h1 (h3 _ (List.getElem_mem _))
      · rintro rfl
        exact ⟨(h.2 rfl).1, hwD⟩
  · intro i j hj hij z hz
    by_cases hjl : j < A0.length
    · rw [getElem_snoc_lt (l := A0) (a := D) (i := j) hjl]
      rw [getElem_snoc_lt (l := A0) (a := D) (i := i) (by omega)] at hz
      have h := hA.apart i j (by omega) hij z
        (by rw [getElem_snoc_lt (l := A0) (a := As) (i := i) (by omega)]; exact hz)
      rwa [getElem_snoc_lt (l := A0) (a := As) (i := j) hjl] at h
    · rw [getElem_snoc_eq (l := A0) (a := D) (i := j) (by omega)]
      rw [getElem_snoc_lt (l := A0) (a := D) (i := i) (by omega)] at hz
      intro hzD
      rcases hDv z hzD with h3 | h3
      · have h := hA.apart i j (by omega) hij z
          (by rw [getElem_snoc_lt (l := A0) (a := As) (i := i) (by omega)]; exact hz)
        rw [getElem_snoc_eq (l := A0) (a := As) (i := j) (by omega)] at h
        exact h h3
      · exact h3 _ (List.getElem_mem _) hz
  · intro i hi
    have h := hA.adj i hi
    rw [cycs_append] at h ⊢
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union_left _ h
    · exfalso
      simp only [cycs_cons, cycs_nil, Finset.union_empty] at h
      have hxi : (x0 ++ [w])[i] ∈ As :=
        mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)
      have hm := (hA.meet i (by omega) ((x0 ++ [w])[i])).2 rfl
      have h2 := hA.apart i A0.length (by omega) (by omega) _ hm.1
      rw [getElem_snoc_eq (l := A0) (a := As) (i := A0.length) rfl] at h2
      exact h2 hxi

end ChainOps

section CycleEdges

variable {V : Type*} [DecidableEq V]

theorem cycleEdges_snoc {a b : V} {t : List V} :
    cycleEdges (a :: (t ++ [b])) = pe (a :: (t ++ [b])) ++ [s(b, a)] := by
  rw [cycleEdges_cons, show a :: (t ++ [b] ++ [a]) = (a :: t) ++ b :: [a] by simp, pe_append]
  simp

/-- The closing edge of a cycle is not on its path. -/
theorem closing_not_mem_pe {a b : V} {t : List V} (h : IsCycleList (a :: (t ++ [b]))) :
    s(b, a) ∉ pe (a :: (t ++ [b])) := by
  have hn := nodup_cycleEdges h
  rw [cycleEdges_snoc] at hn
  intro hm
  exact List.disjoint_of_nodup_append hn hm (List.mem_singleton_self _)

theorem mem_cyc_cons3 {a b d : V} {r : List V} {e : Sym2 V} :
    e ∈ cyc (a :: b :: (r ++ [d])) ↔ e = s(a, b) ∨ e ∈ pe (b :: (r ++ [d])) ∨ e = s(d, a) := by
  have h := @mem_cyc_snoc V _ a d (b :: r) e
  simp only [List.cons_append, pe_cons_cons, List.mem_cons] at h
  rw [h, or_assoc]

/-- The edges of the cycle made of the path `[a, …, b]` and the path `[c, …, d]`. -/
theorem mem_cyc_join {a b c d : V} {p q : List V} {e : Sym2 V} :
    e ∈ cyc ((a :: (p ++ [b])) ++ (c :: (q ++ [d]))) ↔
      e ∈ pe (a :: (p ++ [b])) ∨ e = s(b, c) ∨ e ∈ pe (c :: (q ++ [d])) ∨ e = s(d, a) := by
  have h1 : (a :: (p ++ [b])) ++ (c :: (q ++ [d])) = a :: ((p ++ b :: c :: q) ++ [d]) := by simp
  have h2 : a :: ((p ++ b :: c :: q) ++ [d]) = (a :: p) ++ b :: (c :: (q ++ [d])) := by simp
  rw [h1, mem_cyc_snoc, h2, pe_append, pe_cons_cons, List.mem_append, List.mem_cons,
    List.cons_append]
  simp only [or_assoc]

end CycleEdges

section Props

theorem prop_a213_app {L E1 E2 E3 E4 A0 As C R Pz Ezu Ezy U : Prop}
    (hL : L ↔ ((A0 ∨ As) ∨ C) ∨ R) (hC : C ↔ E1 ∨ Pz ∨ Ezu) (f2 : E2 → ¬ L) (f4 : E4 → ¬ L)
    (s3 : E3 ↔ Ezu) (s4 : E4 ↔ Ezy) (u1 : E1 → U) (u3 : E3 → U) (uA0 : A0 → ¬ U)
    (uAs : As → ¬ U) (uPz : Pz → ¬ U) (uR : R → ¬ U) :
    ((L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) ∨ (¬ L ∧ (E1 ∨ E2 ∨ E3 ∨ E4))) ↔
      ((A0 ∨ As) ∨ (E2 ∨ Pz ∨ Ezy)) ∨ R := by
  have key : L → ¬ U → (L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) := fun hl hu =>
    ⟨hl, fun h => hu (u1 h), fun h => f2 h hl, fun h => hu (u3 h), fun h => f4 h hl⟩
  have inC : C → L := fun h => hL.2 (Or.inl (Or.inr h))
  constructor
  · rintro (⟨hl, h1, -, h3, -⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · rcases hC.1 h with h | h | h
        · exact absurd h h1
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact absurd (s3.2 h) h3
      · exact Or.inr h
    · exact absurd (inC (hC.2 (Or.inl h))) hl
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd (inC (hC.2 (Or.inr (Or.inr (s3.1 h))))) hl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (s4.1 h))))
  · rintro (((h | h) | (h | h | h)) | h)
    · exact Or.inl (key (hL.2 (Or.inl (Or.inl (Or.inl h)))) (uA0 h))
    · exact Or.inl (key (hL.2 (Or.inl (Or.inl (Or.inr h)))) (uAs h))
    · exact Or.inr ⟨f2 h, Or.inr (Or.inl h)⟩
    · exact Or.inl (key (inC (hC.2 (Or.inr (Or.inl h)))) (uPz h))
    · exact Or.inr ⟨f4 (s4.2 h), Or.inr (Or.inr (Or.inr (s4.2 h)))⟩
    · exact Or.inl (key (hL.2 (Or.inr h)) (uR h))

theorem prop_a213_t1 {L E1 E2 E3 E4 A0 As C R D Pt Ewy Pz Ezu U Y : Prop}
    (hL : L ↔ ((A0 ∨ As) ∨ C) ∨ R) (hAs : As ↔ E4 ∨ Pt ∨ Ewy) (hC : C ↔ E1 ∨ Pz ∨ Ezu)
    (hD : D ↔ (E3 ∨ Pt) ∨ Ewy ∨ (E2 ∨ Pz) ∨ Ezu)
    (f2 : E2 → ¬ L) (f3 : E3 → ¬ L) (u1 : E1 → U) (y4 : E4 → Y)
    (a0u : A0 → ¬ U) (a0y : A0 → ¬ Y) (ptu : Pt → ¬ U) (pty : Pt → ¬ Y) (wu : Ewy → ¬ U)
    (w4 : Ewy → ¬ E4) (pzu : Pz → ¬ U) (pzy : Pz → ¬ Y) (z1 : Ezu → ¬ E1) (zy : Ezu → ¬ Y)
    (ru : R → ¬ U) (ry : R → ¬ Y) :
    ((L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) ∨ (¬ L ∧ (E1 ∨ E2 ∨ E3 ∨ E4))) ↔ (A0 ∨ D) ∨ R := by
  have key : L → ¬ E1 → ¬ E4 → (L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) := fun hl n1 n4 =>
    ⟨hl, n1, fun h => f2 h hl, fun h => f3 h hl, n4⟩
  have nU : ¬ U → ¬ E1 := fun hu h => hu (u1 h)
  have nY : ¬ Y → ¬ E4 := fun hy h => hy (y4 h)
  have inAs : As → L := fun h => hL.2 (Or.inl (Or.inl (Or.inr h)))
  have inC : C → L := fun h => hL.2 (Or.inl (Or.inr h))
  constructor
  · rintro (⟨hl, h1, -, -, h4⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with ((h | h) | h) | h
      · exact Or.inl (Or.inl h)
      · rcases hAs.1 h with h | h | h
        · exact absurd h h4
        · exact Or.inl (Or.inr (hD.2 (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inl h))))
      · rcases hC.1 h with h | h | h
        · exact absurd h h1
        · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr h
    · exact absurd (inC (hC.2 (Or.inl h))) hl
    · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inl (Or.inl h))))))
    · exact Or.inl (Or.inr (hD.2 (Or.inl (Or.inl h))))
    · exact absurd (inAs (hAs.2 (Or.inl h))) hl
  · rintro ((h | h) | h)
    · exact Or.inl (key (hL.2 (Or.inl (Or.inl (Or.inl h)))) (nU (a0u h)) (nY (a0y h)))
    · rcases hD.1 h with (h | h) | h | (h | h) | h
      · exact Or.inr ⟨f3 h, Or.inr (Or.inr (Or.inl h))⟩
      · exact Or.inl (key (inAs (hAs.2 (Or.inr (Or.inl h)))) (nU (ptu h)) (nY (pty h)))
      · exact Or.inl (key (inAs (hAs.2 (Or.inr (Or.inr h)))) (nU (wu h)) (w4 h))
      · exact Or.inr ⟨f2 h, Or.inr (Or.inl h)⟩
      · exact Or.inl (key (inC (hC.2 (Or.inr (Or.inl h)))) (nU (pzu h)) (nY (pzy h)))
      · exact Or.inl (key (inC (hC.2 (Or.inr (Or.inr h)))) (z1 h) (nY (zy h)))
    · exact Or.inl (key (hL.2 (Or.inr h)) (nU (ru h)) (nY (ry h)))

theorem prop_a213_w {L E1 E2 E3 E4 A0 As C R D Ey1 Pt Ewy Pz Ezu Ewu Euz Pz' Ezy U Y : Prop}
    (hL : L ↔ ((A0 ∨ As) ∨ C) ∨ R) (hAs : As ↔ Ey1 ∨ Pt ∨ Ewy) (hC : C ↔ E1 ∨ Pz ∨ Ezu)
    (hD : D ↔ (Ey1 ∨ Pt) ∨ Ewu ∨ (Euz ∨ Pz') ∨ Ezy)
    (s1 : Ewu ↔ E3) (s2 : Ezy ↔ E2) (s3 : Ewy ↔ E4) (s4 : Euz ↔ Ezu) (sP : Pz' ↔ Pz)
    (f2 : E2 → ¬ L) (f3 : E3 → ¬ L) (u1 : E1 → U) (y4 : E4 → Y) (a0u : A0 → ¬ U)
    (a0y : A0 → ¬ Y) (y1u : Ey1 → ¬ U) (y1w : Ey1 → ¬ Ewy) (ptu : Pt → ¬ U)
    (ptw : Pt → ¬ Ewy) (pzu : Pz → ¬ U) (pzy : Pz → ¬ Y) (z1 : Ezu → ¬ E1) (zy : Ezu → ¬ Y)
    (ru : R → ¬ U) (ry : R → ¬ Y) :
    ((L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) ∨ (¬ L ∧ (E1 ∨ E2 ∨ E3 ∨ E4))) ↔ (A0 ∨ D) ∨ R := by
  have key : L → ¬ E1 → ¬ E4 → (L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) := fun hl n1 n4 =>
    ⟨hl, n1, fun h => f2 h hl, fun h => f3 h hl, n4⟩
  have nU : ¬ U → ¬ E1 := fun hu h => hu (u1 h)
  have nY : ¬ Y → ¬ E4 := fun hy h => hy (y4 h)
  have inAs : As → L := fun h => hL.2 (Or.inl (Or.inl (Or.inr h)))
  have inC : C → L := fun h => hL.2 (Or.inl (Or.inr h))
  constructor
  · rintro (⟨hl, h1, -, -, h4⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with ((h | h) | h) | h
      · exact Or.inl (Or.inl h)
      · rcases hAs.1 h with h | h | h
        · exact Or.inl (Or.inr (hD.2 (Or.inl (Or.inl h))))
        · exact Or.inl (Or.inr (hD.2 (Or.inl (Or.inr h))))
        · exact absurd (s3.1 h) h4
      · rcases hC.1 h with h | h | h
        · exact absurd h h1
        · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inl (Or.inr (sP.2 h)))))))
        · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inl (Or.inl (s4.2 h)))))))
      · exact Or.inr h
    · exact absurd (inC (hC.2 (Or.inl h))) hl
    · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inr (Or.inr (s2.2 h))))))
    · exact Or.inl (Or.inr (hD.2 (Or.inr (Or.inl (s1.2 h)))))
    · exact absurd (inAs (hAs.2 (Or.inr (Or.inr (s3.2 h))))) hl
  · rintro ((h | h) | h)
    · exact Or.inl (key (hL.2 (Or.inl (Or.inl (Or.inl h)))) (nU (a0u h)) (nY (a0y h)))
    · rcases hD.1 h with (h | h) | h | (h | h) | h
      · exact Or.inl (key (inAs (hAs.2 (Or.inl h))) (nU (y1u h)) (fun h4 => y1w h (s3.2 h4)))
      · exact Or.inl (key (inAs (hAs.2 (Or.inr (Or.inl h)))) (nU (ptu h))
          (fun h4 => ptw h (s3.2 h4)))
      · exact Or.inr ⟨f3 (s1.1 h), Or.inr (Or.inr (Or.inl (s1.1 h)))⟩
      · have hz := s4.1 h
        exact Or.inl (key (inC (hC.2 (Or.inr (Or.inr hz)))) (z1 hz) (nY (zy hz)))
      · have hz := sP.1 h
        exact Or.inl (key (inC (hC.2 (Or.inr (Or.inl hz)))) (nU (pzu hz)) (nY (pzy hz)))
      · exact Or.inr ⟨f2 (s2.1 h), Or.inr (Or.inl (s2.1 h))⟩
    · exact Or.inl (key (hL.2 (Or.inr h)) (nU (ru h)) (nY (ry h)))

end Props

section A213

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.13** (`n` odd). The leave is `cycs A ∪ cyc c ∪ R`: `A` an
`(a1, …, as)`-chain (`A = A0 ++ [As]`), `c` a cycle, both components (`c` meets no cycle of
`A`; no edge of `R` touches them). The `(u, y)`-switch of the paper (`u ∈ c`, `y ∈ As`) gives
`P'` with the same lengths, equivalent to `P` off `{u, y}`, whose leave is `cycs A' ∪ R`, `A'` a
chain on `V(A) ∪ V(c)` with lengths `(a1, …, as, c)` or `(a1, …, a_{s-1}, a_s + c)`. -/
theorem asym_2_13 {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    {A : List (List V)} {x : List V} (hA : IsChainSeq A x) {c : List V} (hc : IsCycleList c)
    {R : Finset (Sym2 V)} (hL : leave (completeEdges V) P = cycs A ∪ cyc c ∪ R)
    (hcA : ∀ a ∈ c, ∀ B ∈ A, a ∉ B) (hR : ∀ e ∈ R, ∀ a ∈ e, a ∉ c ∧ ∀ B ∈ A, a ∉ B) :
    ∃ A0 As, A = A0 ++ [As] ∧ ∃ (P' A' : List (List V)) (x' : List V) (u y : V),
      u ∈ c ∧ y ∈ As ∧ IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {z | z ≠ u ∧ z ≠ y} P P' ∧
      IsChainSeq A' x' ∧ leave (completeEdges V) P' = cycs A' ∪ R ∧
      (∀ B ∈ A', ∀ a ∈ B, a ∈ c ∨ ∃ B0 ∈ A, a ∈ B0) ∧
      (A'.map List.length = A.map List.length ++ [c.length] ∨
        A'.map List.length = A0.map List.length ++ [As.length + c.length]) := by
  have hAne : A ≠ [] := by
    rintro rfl
    have := hA.two_le
    simp at this
  obtain ⟨A0, As, rfl⟩ : ∃ A0 As, A = A0 ++ [As] :=
    ⟨_, _, (List.dropLast_append_getLast hAne).symm⟩
  have hxne : x ≠ [] := by
    rintro rfl
    have h1 := hA.length_x
    have h2 := hA.two_le
    simp only [List.length_nil, List.length_append, List.length_singleton] at h1 h2
    omega
  obtain ⟨x0, w, rfl⟩ : ∃ x0 w, x = x0 ++ [w] :=
    ⟨_, _, (List.dropLast_append_getLast hxne).symm⟩
  obtain ⟨-, hwAs⟩ := hA.last_junction
  have hAsC : IsCycleList As := hA.isCycle As (by simp)
  refine ⟨A0, As, rfl, ?_⟩
  -- read `A_s` from `x_{s-1} = w`: `w, y, t1, …`
  obtain ⟨k, rest, hk⟩ := exists_rotate_eq_cons hwAs
  have hrot : IsCycleList (w :: rest) := hk ▸ (isCycleList_rotate k).2 hAsC
  rcases rest with _ | ⟨y, _ | ⟨t1, t2⟩⟩
  · exact absurd hrot.2 (by simp)
  · exact absurd hrot.2 (by simp)
  -- read `c` from `u`: `u, z, …, z†`
  obtain ⟨u, z, r, z', rfl⟩ : ∃ u z r z', c = u :: z :: (r ++ [z']) := by
    rcases c with _ | ⟨u, _ | ⟨z, r2⟩⟩
    · exact absurd hc.2 (by simp)
    · exact absurd hc.2 (by simp)
    · by_cases h0 : r2 = []
      · subst h0; exact absurd hc.2 (by simp)
      · exact ⟨u, z, r2.dropLast, r2.getLast h0, by rw [List.dropLast_append_getLast h0]⟩
  have hAsN : (w :: y :: t1 :: t2).Nodup := hrot.1
  have hmemAs : ∀ a, a ∈ As ↔ a ∈ w :: y :: t1 :: t2 := fun a => by
    rw [← hk, List.mem_rotate]
  have hlenAs : As.length = t2.length + 3 := by
    have := congrArg List.length hk
    simp only [List.length_rotate, List.length_cons] at this
    omega
  have hAsrot : IsCycleList (y :: t1 :: (t2 ++ [w])) := by
    have h := (isCycleList_rotate 1).2 hrot
    rwa [rotate_one_cons] at h
  have hcycAs : cyc As = cyc (y :: t1 :: (t2 ++ [w])) := by
    rw [← cyc_rotate As k, hk, ← cyc_rotate (w :: y :: t1 :: t2) 1, rotate_one_cons]
    rfl
  have hAsm : ∀ e, e ∈ cyc As ↔
      e = s(y, t1) ∨ e ∈ pe (t1 :: (t2 ++ [w])) ∨ e = s(w, y) := fun e => by
    rw [hcycAs, mem_cyc_cons3]
  have hcm : ∀ e, e ∈ cyc (u :: z :: (r ++ [z'])) ↔
      e = s(u, z) ∨ e ∈ pe (z :: (r ++ [z'])) ∨ e = s(z', u) := fun e => mem_cyc_cons3
  have hcN : (u :: z :: (r ++ [z'])).Nodup := hc.1
  have hcAs : ∀ a ∈ u :: z :: (r ++ [z']), a ∉ As := fun a ha => hcA a ha As (by simp)
  have hyAs : y ∈ As := (hmemAs y).2 (by simp)
  have hwny : w ∉ y :: t1 :: t2 := (List.nodup_cons.1 hAsN).1
  have hyw : y ≠ w := fun h => hwny (by simp [h])
  have hyt12 : y ∉ t1 :: t2 := (List.nodup_cons.1 (List.nodup_cons.1 hAsN).2).1
  have hyt : y ∉ t1 :: (t2 ++ [w]) := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hyt12 (by simp [h])
    · rcases List.mem_append.1 h with h | h
      · exact hyt12 (List.mem_cons_of_mem _ h)
      · exact hyw (List.mem_singleton.1 h)
  have hut : u ∉ t1 :: (t2 ++ [w]) := fun h => hcAs u (by simp) ((hmemAs u).2 (by
    rcases List.mem_cons.1 h with h | h
    · simp [h]
    · rcases List.mem_append.1 h with h | h
      · simp [h]
      · simp [List.mem_singleton.1 h]))
  have hyo : ∀ B ∈ A0, y ∉ B := hA.not_mem_init hyAs hyw
  have hLm : ∀ e, e ∈ leave (completeEdges V) P ↔
      ((e ∈ cycs A0 ∨ e ∈ cyc As) ∨ e ∈ cyc (u :: z :: (r ++ [z']))) ∨ e ∈ R := by
    intro e
    rw [hL, cycs_append]
    simp only [Finset.mem_union, cycs_cons, cycs_nil, Finset.union_empty]
  have hA0v : ∀ e ∈ cycs A0, ∀ a ∈ e, ∃ B ∈ A0, a ∈ B := fun e he a ha => by
    obtain ⟨B, hB, he⟩ := mem_cycs.1 he
    exact ⟨B, hB, mem_of_mem_cycleEdges he ha⟩
  have huA0 : ∀ e ∈ cycs A0, u ∉ e := fun e he hu => by
    obtain ⟨B, hB, hb⟩ := hA0v e he u hu
    exact hcA u (by simp) B (List.mem_append_left _ hB) hb
  have hyA0 : ∀ e ∈ cycs A0, y ∉ e := fun e he hy => by
    obtain ⟨B, hB, hb⟩ := hA0v e he y hy
    exact hyo B hB hb
  have huAs : ∀ e ∈ cyc As, u ∉ e := fun e he hu =>
    hcAs u (by simp) (mem_of_mem_cycleEdges (mem_cyc.1 he) hu)
  have hyc : ∀ e ∈ cyc (u :: z :: (r ++ [z'])), y ∉ e := fun e he hy =>
    hcAs y (mem_of_mem_cycleEdges (mem_cyc.1 he) hy) hyAs
  have huR : ∀ e ∈ R, u ∉ e := fun e he hu => (hR e he u hu).1 (by simp)
  have hyR : ∀ e ∈ R, y ∉ e := fun e he hy => (hR e he y hy).2 As (by simp) hyAs
  have hzr : u ∉ z :: (r ++ [z']) := (List.nodup_cons.1 hcN).1
  have hyzr : y ∉ z :: (r ++ [z']) := fun h => hcAs y (List.mem_cons_of_mem _ h) hyAs
  have hNu : ∀ e ∈ leave (completeEdges V) P, u ∈ e → e = s(u, z) ∨ e = s(z', u) := by
    intro e he hu
    rcases (hLm e).1 he with ((h | h) | h) | h
    · exact absurd hu (huA0 e h)
    · exact absurd hu (huAs e h)
    · rcases (hcm e).1 h with h | h | h
      · exact Or.inl h
      · exact absurd (mem_of_mem_pe h hu) hzr
      · exact Or.inr h
    · exact absurd hu (huR e h)
  have hNy : ∀ e ∈ leave (completeEdges V) P, y ∈ e → e = s(y, t1) ∨ e = s(w, y) := by
    intro e he hy
    rcases (hLm e).1 he with ((h | h) | h) | h
    · exact absurd hy (hyA0 e h)
    · rcases (hAsm e).1 h with h | h | h
      · exact Or.inl h
      · exact absurd (mem_of_mem_pe h hy) hyt
      · exact Or.inr h
    · exact absurd hy (hyc e h)
    · exact absurd hy (hyR e h)
  have hcross : ∀ a ∈ u :: z :: (r ++ [z']), ∀ b ∈ As,
      s(a, b) ∉ leave (completeEdges V) P := by
    intro a ha b hb he
    rcases (hLm _).1 he with ((h | h) | h) | h
    · obtain ⟨B, hB, haB⟩ := hA0v _ h a (Sym2.mem_mk_left _ _)
      exact hcA a ha B (List.mem_append_left _ hB) haB
    · exact hcAs a ha (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _))
    · exact hcAs b (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_right _ _)) hb
    · exact (hR _ h a (Sym2.mem_mk_left _ _)).1 ha
  have huy : u ≠ y := fun h => hcAs u (by simp) (h ▸ hyAs)
  have hzu : z ≠ u := fun h => hzr (by simp [h])
  have hzy : z ≠ y := fun h => hcAs z (by simp) (h ▸ hyAs)
  have huzL : s(u, z) ∈ leave (completeEdges V) P :=
    (hLm _).2 (Or.inl (Or.inr ((hcm _).2 (Or.inl rfl))))
  have hyzL : s(y, z) ∉ leave (completeEdges V) P := by
    rw [Sym2.eq_swap]; exact hcross z (by simp) y hyAs
  have hZ : InZ (leave (completeEdges V) P) u y z := ⟨hzu, hzy, Or.inl ⟨huzL, hyzL⟩⟩
  obtain ⟨P', hP', hlenP, heq, hZv, hvne, hL', -⟩ := switch_spec huy hP hZ
  obtain ⟨v, hv⟩ : ∃ v, pairZ u y P z = v := ⟨_, rfl⟩
  rw [hv] at hZv hvne hL'
  obtain ⟨hvu, hvy, hxor⟩ := hZv
  -- common facts
  have hzc : IsCycleList (u :: z :: (r ++ [z'])) := hc
  have hz'u_uz : s(z', u) ≠ s(u, z) := fun h =>
    closing_not_mem_pe (a := u) (b := z') (t := z :: r) hzc (by rw [h]; simp)
  have hwy_yt1 : s(w, y) ≠ s(y, t1) := fun h =>
    closing_not_mem_pe (a := y) (b := w) (t := t1 :: t2) hAsrot (by rw [h]; simp)
  have hwy_pt : s(w, y) ∉ pe (t1 :: (t2 ++ [w])) := fun h =>
    closing_not_mem_pe (a := y) (b := w) (t := t1 :: t2) hAsrot
      (by rw [List.cons_append, pe_cons_cons]; exact List.mem_cons_of_mem _ h)
  have hlenc : (u :: z :: (r ++ [z'])).length = r.length + 3 := by simp
  have hyTn : (y :: t1 :: (t2 ++ [w])).Nodup := hAsrot.1
  have hyTm : ∀ a ∈ y :: t1 :: (t2 ++ [w]), a ∈ As := fun a ha => by
    have hr : (w :: y :: t1 :: t2).rotate 1 = y :: t1 :: (t2 ++ [w]) := rotate_one_cons _ _
    rw [← hr, List.mem_rotate] at ha
    exact (hmemAs a).2 ha
  rcases hxor with ⟨huv, hyv⟩ | ⟨hyv, huv⟩
  · ---------------- terminus z†: append the cycle (y, z, …, z†)
    have hvz : v = z' := by
      rcases hNu _ huv (Sym2.mem_mk_left _ _) with h | h
      · exact absurd (Sym2.congr_right.1 h) hvne
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h hvu
        · exact h
    rw [hvz] at hyv hL'
    have hC' : IsCycleList (y :: z :: (r ++ [z'])) :=
      ⟨List.nodup_cons.2 ⟨hyzr, (List.nodup_cons.1 hcN).2⟩,
        (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]; omega)⟩
    refine ⟨P', A0 ++ [As] ++ [y :: z :: (r ++ [z'])], x0 ++ [w] ++ [y], u, y, by simp, hyAs,
      hP', hlenP, heq, ?_, ?_, ?_, ?_⟩
    · refine hA.snoc hC' hyAs hyw (by simp) ?_ ((hAsm _).2 (Or.inr (Or.inr rfl)))
      intro a ha hay B hB
      rcases List.mem_cons.1 ha with h | h
      · exact absurd h hay
      · exact hcA a (List.mem_cons_of_mem _ h) B hB
    · rw [hL']
      ext e
      have hLe := hLm e
      have hce := hcm e
      have hC'e : e ∈ cyc (y :: z :: (r ++ [z'])) ↔
          e = s(y, z) ∨ e ∈ pe (z :: (r ++ [z'])) ∨ e = s(z', y) := mem_cyc_cons3
      have f2 : e = s(y, z) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hyzL
      have f4 : e = s(y, z') → e ∉ leave (completeEdges V) P := by rintro rfl; exact hyv
      have f3 : e = s(u, z') ↔ e = s(z', u) := by rw [Sym2.eq_swap]
      have f4' : e = s(y, z') ↔ e = s(z', y) := by rw [Sym2.eq_swap]
      have fu1 : e = s(u, z) → u ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
      have fu3 : e = s(u, z') → u ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
      have fuA0 : e ∈ cycs A0 → u ∉ e := huA0 e
      have fuAs : e ∈ cyc As → u ∉ e := huAs e
      have fuPz : e ∈ pe (z :: (r ++ [z'])) → u ∉ e := fun h => not_mem_of_mem_pe h hzr
      have fuR : e ∈ R → u ∉ e := huR e
      have hR' : e ∈ cycs (A0 ++ [As] ++ [y :: z :: (r ++ [z'])]) ∪ R ↔
          ((e ∈ cycs A0 ∨ e ∈ cyc As) ∨ e ∈ cyc (y :: z :: (r ++ [z']))) ∨ e ∈ R := by
        simp only [Finset.mem_union, cycs_append, cycs_cons, cycs_nil, Finset.union_empty, or_assoc]
      rw [mem_symmDiff4, hR', hC'e]
      exact prop_a213_app hLe hce f2 f4 f3 f4' fu1 fu3 fuA0 fuAs fuPz fuR
    · intro B hB a ha
      rcases List.mem_append.1 hB with hB | hB
      · exact Or.inr ⟨B, hB, ha⟩
      · rw [List.mem_singleton] at hB
        subst hB
        rcases List.mem_cons.1 ha with h | h
        · exact Or.inr ⟨As, by simp, h ▸ hyAs⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
    · left
      simp
  · rcases hNy _ hyv (Sym2.mem_mk_left _ _) with h | h
    · ---------------- terminus t1 (the other neighbour of y in A_s)
      have hvt : v = t1 := Sym2.congr_right.1 h
      rw [hvt] at huv hL'
      -- D = (u, t1, …, w, y, z, …, z†)
      have hperm : ((u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z']))).Perm
          ((y :: t1 :: (t2 ++ [w])) ++ (u :: z :: (r ++ [z']))) := by
        have h1 : (u :: ((t1 :: t2) ++ [w] ++ y :: ((z :: r) ++ [z']))).Perm
            (u :: y :: ((t1 :: t2) ++ [w] ++ ((z :: r) ++ [z']))) :=
          List.Perm.cons u List.perm_middle
        have h2 : ((y :: t1 :: (t2 ++ [w])) ++ (u :: z :: (r ++ [z']))).Perm
            (u :: ((y :: t1 :: (t2 ++ [w])) ++ (z :: (r ++ [z'])))) := List.perm_middle
        refine h1.trans (List.Perm.trans ?_ h2.symm)
        simp
      have hND : ((y :: t1 :: (t2 ++ [w])) ++ (u :: z :: (r ++ [z']))).Nodup :=
        hyTn.append hcN (fun a ha hb => hcAs a hb (hyTm a ha))
      have hD : IsCycleList ((u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z']))) :=
        ⟨hperm.nodup_iff.2 hND,
          (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]; omega)⟩
      refine ⟨P', A0 ++ [(u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z']))], x0 ++ [w],
        u, y, by simp, hyAs, hP', hlenP, heq, ?_, ?_, ?_, ?_⟩
      · refine hA.replaceLast hD (by simp) fun a ha => ?_
        rcases List.mem_append.1 (hperm.mem_iff.1 ha) with h | h
        · exact Or.inl (hyTm a h)
        · exact Or.inr fun B hB => hcA a h B (List.mem_append_left _ hB)
      · rw [hL']
        ext e
        have hLe := hLm e
        have hce := hcm e
        have hAse := hAsm e
        have hDe : e ∈ cyc ((u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z']))) ↔
            (e = s(u, t1) ∨ e ∈ pe (t1 :: (t2 ++ [w]))) ∨ e = s(w, y) ∨
              (e = s(y, z) ∨ e ∈ pe (z :: (r ++ [z']))) ∨ e = s(z', u) := by
          rw [mem_cyc_join]
          simp only [List.cons_append, pe_cons_cons, List.mem_cons]
        have f2 : e = s(y, z) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hyzL
        have f3 : e = s(u, t1) → e ∉ leave (completeEdges V) P := by rintro rfl; exact huv
        have fu1 : e = s(u, z) → u ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
        have fy4 : e = s(y, t1) → y ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
        have fA0u : e ∈ cycs A0 → u ∉ e := huA0 e
        have fA0y : e ∈ cycs A0 → y ∉ e := hyA0 e
        have fPtu : e ∈ pe (t1 :: (t2 ++ [w])) → u ∉ e := fun h => not_mem_of_mem_pe h hut
        have fPty : e ∈ pe (t1 :: (t2 ++ [w])) → y ∉ e := fun h => not_mem_of_mem_pe h hyt
        have fWu : e = s(w, y) → u ∉ e := by
          rintro rfl hu
          rw [Sym2.mem_iff] at hu
          rcases hu with hu | hu
          · exact hcAs u (by simp) (hu ▸ hwAs)
          · exact huy hu
        have fW4 : e = s(w, y) → ¬ e = s(y, t1) := by rintro rfl; exact hwy_yt1
        have fPzu : e ∈ pe (z :: (r ++ [z'])) → u ∉ e := fun h => not_mem_of_mem_pe h hzr
        have fPzy : e ∈ pe (z :: (r ++ [z'])) → y ∉ e := fun h => not_mem_of_mem_pe h hyzr
        have fZ1 : e = s(z', u) → ¬ e = s(u, z) := by rintro rfl; exact hz'u_uz
        have fZy : e = s(z', u) → y ∉ e := fun h => hyc e (by rw [hce]; exact Or.inr (Or.inr h))
        have fRu : e ∈ R → u ∉ e := huR e
        have fRy : e ∈ R → y ∉ e := hyR e
        have hR' : e ∈ cycs (A0 ++ [(u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z']))]) ∪ R ↔
            (e ∈ cycs A0 ∨ e ∈ cyc ((u :: ((t1 :: t2) ++ [w])) ++ (y :: ((z :: r) ++ [z'])))) ∨
              e ∈ R := by
          simp only [Finset.mem_union, cycs_append, cycs_cons, cycs_nil, Finset.union_empty, or_assoc]
        rw [mem_symmDiff4, hR']
        exact prop_a213_t1 hLe hAse hce hDe f2 f3 fu1 fy4 fA0u fA0y fPtu fPty fWu fW4 fPzu fPzy
          fZ1 fZy fRu fRy
      · intro B hB a ha
        rcases List.mem_append.1 hB with hB | hB
        · exact Or.inr ⟨B, List.mem_append_left _ hB, ha⟩
        · rw [List.mem_singleton] at hB
          subst hB
          rcases List.mem_append.1 (hperm.mem_iff.1 ha) with h | h
          · exact Or.inr ⟨As, by simp, hyTm a h⟩
          · exact Or.inl h
      · right
        simp only [List.map_append, List.map_cons, List.map_nil]
        congr 2
        simp only [List.length_append, List.length_cons, List.length_nil, hlenAs, hlenc]
    · ---------------- terminus w = x_{s-1}
      have hvw : v = w := by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h hvy
        · exact h
      rw [hvw] at huv hL'
      -- D = (y, t1, …, w, u, z†, …, z)
      have hrev : z' :: (r.reverse ++ [z]) = (z :: (r ++ [z'])).reverse := by simp
      have hcperm : (u :: ((z' :: r.reverse) ++ [z])).Perm (u :: z :: (r ++ [z'])) := by
        refine List.Perm.cons u ?_
        rw [List.cons_append, hrev]
        exact List.reverse_perm _
      have hD : IsCycleList ((y :: ((t1 :: t2) ++ [w])) ++ (u :: ((z' :: r.reverse) ++ [z]))) :=
        ⟨hyTn.append (hcperm.nodup_iff.2 hcN)
          (fun a ha hb => hcAs a (hcperm.mem_iff.1 hb) (hyTm a ha)),
          (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]; omega)⟩
      refine ⟨P', A0 ++ [(y :: ((t1 :: t2) ++ [w])) ++ (u :: ((z' :: r.reverse) ++ [z]))],
        x0 ++ [w], u, y, by simp, hyAs, hP', hlenP, heq, ?_, ?_, ?_, ?_⟩
      · refine hA.replaceLast hD (by simp) fun a ha => ?_
        rcases List.mem_append.1 ha with h | h
        · exact Or.inl (hyTm a h)
        · exact Or.inr fun B hB => hcA a (hcperm.mem_iff.1 h) B (List.mem_append_left _ hB)
      · rw [hL']
        ext e
        have hLe := hLm e
        have hce := hcm e
        have hAse := hAsm e
        have hPzr : e ∈ pe (z' :: (r.reverse ++ [z])) ↔ e ∈ pe (z :: (r ++ [z'])) := by
          rw [hrev, pe_reverse, List.mem_reverse]
        have hDe : e ∈ cyc ((y :: ((t1 :: t2) ++ [w])) ++ (u :: ((z' :: r.reverse) ++ [z]))) ↔
            (e = s(y, t1) ∨ e ∈ pe (t1 :: (t2 ++ [w]))) ∨ e = s(w, u) ∨
              (e = s(u, z') ∨ e ∈ pe (z' :: (r.reverse ++ [z]))) ∨ e = s(z, y) := by
          rw [mem_cyc_join]
          simp only [List.cons_append, pe_cons_cons, List.mem_cons]
        have s1 : e = s(w, u) ↔ e = s(u, w) := by rw [Sym2.eq_swap]
        have s2 : e = s(z, y) ↔ e = s(y, z) := by rw [Sym2.eq_swap]
        have s3 : e = s(w, y) ↔ e = s(y, w) := by rw [Sym2.eq_swap]
        have s4 : e = s(u, z') ↔ e = s(z', u) := by rw [Sym2.eq_swap]
        have f2 : e = s(y, z) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hyzL
        have f3 : e = s(u, w) → e ∉ leave (completeEdges V) P := by rintro rfl; exact huv
        have fu1 : e = s(u, z) → u ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
        have fy4 : e = s(y, w) → y ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
        have fA0u : e ∈ cycs A0 → u ∉ e := huA0 e
        have fA0y : e ∈ cycs A0 → y ∉ e := hyA0 e
        have fY1u : e = s(y, t1) → u ∉ e := fun h => huAs e (by rw [hAse]; exact Or.inl h)
        have fY1W : e = s(y, t1) → ¬ e = s(w, y) := by rintro rfl h; exact hwy_yt1 h.symm
        have fPtu : e ∈ pe (t1 :: (t2 ++ [w])) → u ∉ e := fun h => not_mem_of_mem_pe h hut
        have fPtW : e ∈ pe (t1 :: (t2 ++ [w])) → ¬ e = s(w, y) := by
          rintro h rfl; exact hwy_pt h
        have fPzu : e ∈ pe (z :: (r ++ [z'])) → u ∉ e := fun h => not_mem_of_mem_pe h hzr
        have fPzy : e ∈ pe (z :: (r ++ [z'])) → y ∉ e := fun h => not_mem_of_mem_pe h hyzr
        have fZ1 : e = s(z', u) → ¬ e = s(u, z) := by rintro rfl; exact hz'u_uz
        have fZy : e = s(z', u) → y ∉ e := fun h => hyc e (by rw [hce]; exact Or.inr (Or.inr h))
        have fRu : e ∈ R → u ∉ e := huR e
        have fRy : e ∈ R → y ∉ e := hyR e
        have hR' : e ∈ cycs (A0 ++ [(y :: ((t1 :: t2) ++ [w])) ++ (u :: ((z' :: r.reverse) ++ [z]))])
            ∪ R ↔ (e ∈ cycs A0 ∨
              e ∈ cyc ((y :: ((t1 :: t2) ++ [w])) ++ (u :: ((z' :: r.reverse) ++ [z])))) ∨
              e ∈ R := by
          simp only [Finset.mem_union, cycs_append, cycs_cons, cycs_nil, Finset.union_empty, or_assoc]
        rw [mem_symmDiff4, hR']
        exact prop_a213_w hLe hAse hce hDe s1 s2 s3 s4 hPzr f2 f3 fu1 fy4 fA0u fA0y fY1u fY1W
          fPtu fPtW fPzu fPzy fZ1 fZy fRu fRy
      · intro B hB a ha
        rcases List.mem_append.1 hB with hB | hB
        · exact Or.inr ⟨B, List.mem_append_left _ hB, ha⟩
        · rw [List.mem_singleton] at hB
          subst hB
          rcases List.mem_append.1 ha with h | h
          · exact Or.inr ⟨As, by simp, hyTm a h⟩
          · exact Or.inl (hcperm.mem_iff.1 h)
      · right
        simp only [List.map_append, List.map_cons, List.map_nil]
        congr 2
        simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil, hlenAs, hlenc]

end A213

end Alspach
