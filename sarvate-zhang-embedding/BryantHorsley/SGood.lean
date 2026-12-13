module

public import BryantHorsley.AHM
public import BryantHorsley.Moves

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Bryant–Horsley Definition 6.4 (S-good embeddings) and Lemma 6.5

## Statements

**Definition 6.4.** A PSTS `(U, A)` of order `u` with leave `L` embedded in a PSTS `(U ∪ W, B)` of
order `u + w` with leave `G`, and `S ⊆ U`. Write `d×(x) = deg_{G(U,W)}(x)`, `dU(x) = deg_{G(U)}(x)`,
`f(x) = d×(x) - dU(x)` (an integer). The embedding is `S`-good when
(1) `Δ(L) ≤ u - 3`; (2) `ε(L) ≤ 3u - 21`; (3) `⌈(u+1)/2⌉ ≤ w ≤ u - 2`; (4) `|S| ≥ u - 5`;
(5) `E(G(U)) = E(L) \ E(L(S))`; (6) `G(U \ S)` is empty; (7) `G(W)` is empty;
(8) `d×(x) = w` on `U \ S`; (9) `ε(G(U,W)) = w(u+1-w) + 2 ε(G(U))`; (10) `f ≤ u+1-w` on `S`;
(11) `1 ≤ f` on `S`; (12) `|{x ∈ S : f(x) = u+1-w}| ≤ w`; (13) `dU(x) ≥ w - 1` on `U \ S`.

Lean: `BryantHorsley.SGood A e U B S`. Points of `B` are a Fintype `X`; `e : V ↪ X` places the
points of `A` (so `u = |V|`), `U = e(V)` (field `hU`), `W = Uᶜ`, `w = |Uᶜ|`. Field `cK` is
condition (K). Degrees: `SG.dX G U x` (= `d×`), `SG.dU G U x` (= `dU`), `SG.fv G U x` (= `f`, in
`ℤ`). Condition (5) is stated pointwise on `e`-images, (6) and (7) as no leave edge inside
`U \ S`, resp. `Uᶜ`. (2), (3) use truncated subtraction, which is harmless for `u ≥ 9`.
The bound in (12) is `u+1-w`: the printed proof of 6.5 once writes `u-1-w` (typo).
Interface lemmas: `SGood.repack` (a repacking of an `S`-good embedding is `S`-good, the remark
after Definition 6.4), `SGood.sum_form` (condition (9) as `∑_U d× = w(u+1-w) + ∑_U dU`),
`SG.dU_add_dX`, `SG.sum_dX`, `SG.sum_dU`, `SG.induced_zero_iff`, `SG.repack_dX`,
`SG.repack_dU`, `SG.repack_fv`, `SG.repack_inducedW`; and the insertion step `SG.step`
(repack, then add one `U₁`-type triple through `a`: `d×(a)` drops by 2, nothing else in `U` moves,
`ε(G(W))` drops by 1), which Lemmas 6.7 and 6.8 can reuse.

**Lemma 6.5.** `(U, A)` maximal of order `u ≥ 9`, `u ≡ 0, 1 (mod 3)`, leave `L` with
`⌈(u+1)/2⌉ ≤ Δ(L) ≤ u - 3` and `ε(L) ≤ 3u - 21`. Then `(U, A)` has an `S`-good embedding of order
`u + w`, `w = ⌈(u+1)/2⌉`, `S = {x : deg_L(x) ≤ w - 1}`.
Lean: `BryantHorsley.lemma_6_5`, points `V ⊕ Fin w` (`w = (u+2)/2`), `U = AHM.Ucol V w`,
`e = Function.Embedding.inl`.

## Paper proof (settled here; it follows BH pp. 76–80, reorganised for the formalization)

Notation: `u = |U|`, `w = ⌈(u+1)/2⌉` (so `u = 2w-1` or `u = 2w-2`; `w ≥ 5`), `M = u+1-w`
(`M = w` for odd `u`, `M = w-1` for even `u`), `S = {deg_L ≤ w-1}`, `R = U \ S`, `s = |S|`.

1. *Independence of `R`.* If `xy ∈ L` with `x, y ∈ R`, maximality of `A` makes the
   neighbourhoods of `x` and `y` in `L` disjoint (a common neighbour gives a triangle of `L`, i.e.
   a triple could be added), so `2w ≤ deg x + deg y ≤ u`, but `2w ≥ u+1`.
2. *`1 ≤ |R| ≤ 5`.* A vertex of degree `Δ(L) ≥ w` lies in `R`. As `R` is independent,
   `w|R| ≤ ∑_R deg_L ≤ ε(L) ≤ 3u-21`, and `6w ≥ 3u+3`. So `u-5 ≤ s ≤ u-1`, `s ≥ 4`.
3. *Parity.* Leave degrees are `≡ u-1 (mod 2)`; for even `u` every `deg_L(x) ≥ 1`.
4. *Capacity.* `3 | ε(L)` (from `ε(L) + 3|A| = C(u,2)` and `u ≡ 0,1 mod 3`) and
   `ε(L)/3 ≤ u-7 ≤ 2w-8`. A PSTS of order `w` with at least `2w-8` triples exists: for `w ≥ 11`
   take the triples `{a,b,c} ⊆ ℤ_w` with `a+b+c = 0` (a pair determines the third point, so this is
   a PSTS; an unused pair `{a,b}` has `b = -2a` or `a = -2b`, so at most `w` pairs are unused and
   `3·#triples ≥ C(w,2) - w ≥ 6w - 24`); for `5 ≤ w ≤ 10` explicit systems (orders 5, 6, 7 (Fano),
   8 (`AG(2,3)` minus a point), 9 (`AG(2,3)`), and 9 placed in 10). Drop triples to get exactly
   `ε(L)/3`: the system `B*`.
5. *The start `B₀`.* `L(S)` has maximum degree `≤ w-1`; Vizing (`Colouring.vizing_aux`) colours it
   with the `w` points of `W`. `B₀ = A ∪ B* ∪ {{x, y, γ(xy)} : xy ∈ L(S)}` (pairwise disjoint
   pair sets). Its leave `G₀`: on `U` it is `L - L(S)`; at `x ∈ U` the cross degree is
   `w - deg_{L(S)}(x)`; on `W` it is the leave of `B*`, with `ε := C(w,2) - ε(L)` edges. Hence
   `dU₀(x) = deg_L(x) - deg_{L(S)}(x)`, `f₀(x) = w - deg_L(x)` for all `x`, in particular
   `1 ≤ f₀ ≤ M` on `S` (`M ≥ w-1`, and `M = w` or `deg_L ≥ 1` by parity), `f₀ ≤ 0` on `R`,
   `d×₀ = w` on `R`, and `∑_U f₀ = uw - 2ε(L) = wM + 2ε`.
6. *Iteration (`SG.iterate`).* Invariant after `k ≤ ε` steps (`B_k`, leave `G_k`): same blocks
   inside `U`, same leave inside `U` (so `dU_k = dU₀`), `d×_k ≤ d×₀` with equality off `S`,
   `∑_U d×_k + 2k = ∑_U d×₀`, `ε(G_k(W)) + k = ε`, `f_k ≥ 1` on `S`, and with
   `N_k = |{x ∈ S : f_k(x) = M}|`: `N_k ≤ 3` or `N_k + k ≤ N₀`.
   Step `k → k+1` for `k < ε`: `G_k(W)` has an edge. `∑_S f_k ≥ ∑_U f_k` (`f_k = f₀ ≤ 0` on `R`)
   `= ∑_U f₀ - 2k ≥ wM + 2`. Let `Q` be four points of `S` with the largest `f_k` (exists as a
   maximiser of the sum over 4-subsets). Then `s ∑_Q f_k ≥ 4 ∑_S f_k ≥ 4(wM+2) > (2w+1)s`
   (arithmetic A1: `4(wM+2) > (2w+1)(u-1)`), so `∑_Q d×_k ≥ ∑_Q f_k ≥ 2w+2`, and Lemma 6.3
   (`lemma6_3`) repacks and inserts a `U₁` triple through some `a ∈ Q`. Effect (`SG.step`):
   `d×(a)` drops by 2, all other `d×`, `dU` and the leave inside `U` are unchanged, `ε(G(W))`
   drops by 1. Positivity: if `f_k(a) ≤ 2` then every `y ∈ S \ Q` has `f_k(y) ≤ 2` and
   `∑_S f_k ≤ 3M + 2 + 2(s-4)`, contradicting arithmetic A2: `3M + 2(s-3) < wM + 2`; so
   `f_{k+1}(a) = f_k(a) - 2 ≥ 1`. Saturation: values never increase and stay `≤ M`, so
   `N_{k+1} ≤ N_k`; if `N_k ≥ 4` then all of `Q` has value `M` (otherwise the `M`-points lie in
   `Q \ {a}`, at most 3), so `a` leaves the `M`-set and `N_{k+1} = N_k - 1`.
   A1, A2 by cases: odd `u` (`M = w`, `s ≤ 2w-2`): `(2w+1)(2w-2) < 4w²+8` and
   `7w-10 < w²+2` (`(w-3)(w-4) > 0`); even `u` (`M = w-1`, `s ≤ 2w-3`):
   `(2w+1)(2w-3) < 4w²-4w+8` and `7w-15 < w²-w+2` (`(w-4)²+1 > 0`).
7. *`B := B_ε` is S-good.* (1),(2),(3),(4) from the hypotheses and step 2; (5) leave inside `U`
   is `L - L(S)`; (6) step 1; (7) `ε(G(W)) = 0`; (8) `d× = d×₀ = w` on `R`; (9) `∑_U d× =
   ∑_U d×₀ - 2ε = ∑_U dU + wM`, with `∑_U d× = ε(G(U,W))`, `∑_U dU = 2ε(G(U))`; (10) `f ≤ f₀ ≤
   M`; (11) invariant; (13) `dU = deg_L ≥ w` on `R`.
   (12): `N_ε ≤ 3 < w`, or `N_ε ≤ N₀ - ε`. Odd `u`: `f₀(x) = M = w` forces `deg_L(x) = 0`; such
   points avoid the `≥ w` neighbours of a maximum-degree vertex, so `N₀ ≤ u - w ≤ w`. Even `u`:
   `N₀ ≤ s ≤ 2w-3` and `ε = C(w,2) - ε(L) ≥ C(w,2) - 6w + 27`; `2w-3-ε ≤ w` reduces to
   `w² - 15w + 60 ≥ 0`, true as `4(w²-15w+60) = (2w-15)² + 15` (the printed
   `(u²-26u+184)/8 ≥ 0`). ∎
-/

namespace BryantHorsley

open Finset BryantHorsley.Graph

universe u v

namespace SG

section Defs

variable {X : Type v} [Fintype X] [DecidableEq X]

/-- `deg_{G(U,W)}(x)` with `W` the complement of `U`. -/
noncomputable def dX (G : SimpleGraph X) (U : Finset X) (x : X) : ℕ :=
  (neighborsWithin G Uᶜ x).card

/-- `deg_{G(U)}(x)`. -/
noncomputable def dU (G : SimpleGraph X) (U : Finset X) (x : X) : ℕ :=
  (neighborsWithin G U x).card

/-- `f_G(x) = deg_{G(U,W)}(x) - deg_{G(U)}(x)`. -/
noncomputable def fv (G : SimpleGraph X) (U : Finset X) (x : X) : ℤ :=
  (dX G U x : ℤ) - (dU G U x : ℤ)

theorem dU_add_dX (G : SimpleGraph X) (U : Finset X) (x : X) :
    dU G U x + dX G U x = degree G x := by
  unfold dU dX Graph.degree
  rw [← card_union_of_disjoint]
  · congr 1
    ext y
    simp only [mem_union, mem_neighborsWithin, mem_compl, mem_univ, true_and]
    by_cases hy : y ∈ U <;> simp [hy]
  · rw [disjoint_left]
    intro y h1 h2
    exact (mem_compl.mp (mem_neighborsWithin.mp h2).1) (mem_neighborsWithin.mp h1).1

theorem degree_cross_eq (G : SimpleGraph X) {U : Finset X} {x : X} (hx : x ∈ U) :
    degree (cross G U) x = dX G U x := by
  unfold Graph.degree dX
  congr 1
  ext y
  simp only [mem_neighborsWithin, mem_univ, true_and, mem_compl]
  change (G.Adj x y ∧ ((x ∈ U) ↔ (y ∉ U))) ↔ _
  simp [hx, and_comm]

theorem sum_dX (G : SimpleGraph X) (U : Finset X) :
    ∑ x ∈ U, dX G U x = edgeCount (cross G U) := by
  rw [cross_count]
  exact sum_congr rfl fun x hx => (degree_cross_eq G hx).symm

theorem sum_dU (G : SimpleGraph X) (U : Finset X) :
    ∑ x ∈ U, dU G U x = 2 * edgeCount (induced G U) :=
  (induced_count G U).symm

theorem induced_zero_iff {G : SimpleGraph X} {W : Finset X} :
    edgeCount (induced G W) = 0 ↔ ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
  classical
  constructor
  · intro h x hx y hy hxy
    rw [edgeCount_eq_natCard] at h
    haveI : Nonempty (induced G W).edgeSet :=
      ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), (SimpleGraph.mem_edgeSet _).mpr hxy⟩⟩
    have := Nat.card_pos (α := (induced G W).edgeSet)
    omega
  · intro h
    rw [edgeCount_eq_natCard]
    haveI : IsEmpty (induced G W).edgeSet := ⟨fun ⟨e, he⟩ => by
      induction e using Sym2.ind with
      | h a b => exact h a.1 a.2 b.1 b.2 ((SimpleGraph.mem_edgeSet _).mp he)⟩
    exact Nat.card_of_isEmpty

theorem exists_adj_of_pos {G : SimpleGraph X} {W : Finset X}
    (h : 0 < edgeCount (induced G W)) : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y := by
  by_contra hno
  push_neg at hno
  have := induced_zero_iff.mpr hno
  omega

/-! ### Repacking preserves the degrees used in Definition 6.4 -/

variable {U : Finset X} {B C : PSTS X}

theorem repack_dU (r : Repacking U B C) {x : X} (hx : x ∈ U) :
    dU C.leave U x = dU B.leave U x := by
  unfold dU
  rw [r.neighbors_inside hx]

theorem repack_dX (r : Repacking U B C) {x : X} (hx : x ∈ U) :
    dX C.leave U x = dX B.leave U x := by
  have h1 := dU_add_dX C.leave U x
  have h2 := dU_add_dX B.leave U x
  rw [repack_dU r hx, r.degree_inside hx] at h1
  omega

theorem repack_fv (r : Repacking U B C) {x : X} (hx : x ∈ U) :
    fv C.leave U x = fv B.leave U x := by
  unfold fv
  rw [repack_dU r hx, repack_dX r hx]

theorem repack_inducedW (r : Repacking U B C) :
    edgeCount (induced C.leave Uᶜ) = edgeCount (induced B.leave Uᶜ) := by
  have hb := B.leave_edge_add
  have hc := C.leave_edge_add
  have hB := edge_split B.leave U
  have hC := edge_split C.leave U
  obtain ⟨-, hi, hx⟩ := r.edge_counts
  rw [r.card_blocks] at hc
  omega

end Defs

end SG

open SG

/-! ## Definition 6.4 -/

section Definition

variable {V : Type u} [Fintype V] [DecidableEq V] {X : Type v} [Fintype X] [DecidableEq X]

/-- **Definition 6.4** (`S`-good embedding). `A` on `V` (order `u = |V|`) is placed by `e` onto
`U` inside `B` on `X`; `W = Uᶜ`, `w = |W|`. Field `cK` is condition (K) of the paper. -/
structure SGood (A : PSTS V) (e : V ↪ X) (U : Finset X) (B : PSTS X) (S : Finset X) : Prop where
  hU : U = univ.map e
  emb : ∀ t ∈ A.blocks, t.map e ∈ B.blocks
  hS : S ⊆ U
  c1 : maxDegree A.leave ≤ Fintype.card V - 3
  c2 : edgeCount A.leave ≤ 3 * Fintype.card V - 21
  c3 : (Fintype.card V + 2) / 2 ≤ Uᶜ.card ∧ Uᶜ.card ≤ Fintype.card V - 2
  c4 : Fintype.card V - 5 ≤ S.card
  c5 : ∀ a b, B.leave.Adj (e a) (e b) ↔ A.leave.Adj a b ∧ ¬ (e a ∈ S ∧ e b ∈ S)
  c6 : ∀ x ∈ U, ∀ y ∈ U, x ∉ S → y ∉ S → ¬ B.leave.Adj x y
  c7 : ∀ x, x ∉ U → ∀ y, y ∉ U → ¬ B.leave.Adj x y
  c8 : ∀ x ∈ U, x ∉ S → dX B.leave U x = Uᶜ.card
  c9 : edgeCount (cross B.leave U) =
    Uᶜ.card * (Fintype.card V + 1 - Uᶜ.card) + 2 * edgeCount (induced B.leave U)
  c10 : ∀ x ∈ S, fv B.leave U x ≤ (Fintype.card V : ℤ) + 1 - Uᶜ.card
  c11 : ∀ x ∈ S, 1 ≤ fv B.leave U x
  c12 : (S.filter (fun x => fv B.leave U x = (Fintype.card V : ℤ) + 1 - Uᶜ.card)).card ≤ Uᶜ.card
  c13 : ∀ x ∈ U, x ∉ S → Uᶜ.card - 1 ≤ dU B.leave U x

variable {A : PSTS V} {e : V ↪ X} {U : Finset X} {B C : PSTS X} {S : Finset X}

theorem SGood.mem_U (h : SGood A e U B S) (a : V) : e a ∈ U := by
  rw [h.hU]
  exact mem_map_of_mem e (mem_univ a)

/-- The remark after Definition 6.4: a repacking of an `S`-good embedding is `S`-good. -/
theorem SGood.repack (h : SGood A e U B S) (r : Repacking U B C) : SGood A e U C S := by
  have hsub : ∀ t : Finset V, t.map e ⊆ U := fun t => by
    rw [h.hU]
    exact map_subset_map.mpr (subset_univ t)
  refine
    { hU := h.hU, hS := h.hS, c1 := h.c1, c2 := h.c2, c3 := h.c3, c4 := h.c4,
      emb := fun t ht => (r.blocks_inside (hsub t)).mpr (h.emb t ht),
      c5 := fun a b => (r.leave_inside (h.mem_U a) (h.mem_U b)).trans (h.c5 a b),
      c6 := fun x hx y hy hxS hyS => by
        rw [r.leave_inside hx hy]
        exact h.c6 x hx y hy hxS hyS,
      c7 := ?_, c8 := ?_, c9 := ?_, c10 := ?_, c11 := ?_, c12 := ?_, c13 := ?_ }
  · have h0 : edgeCount (induced B.leave Uᶜ) = 0 :=
      induced_zero_iff.mpr fun x hx y hy => h.c7 x (mem_compl.mp hx) y (mem_compl.mp hy)
    have h1 := (repack_inducedW r).trans h0
    intro x hx y hy
    exact induced_zero_iff.mp h1 x (mem_compl.mpr hx) y (mem_compl.mpr hy)
  · intro x hx hxS
    rw [repack_dX r hx]
    exact h.c8 x hx hxS
  · obtain ⟨-, hi, hx⟩ := r.edge_counts
    rw [hi, hx]
    exact h.c9
  · intro x hx
    rw [repack_fv r (h.hS hx)]
    exact h.c10 x hx
  · intro x hx
    rw [repack_fv r (h.hS hx)]
    exact h.c11 x hx
  · have he : S.filter (fun x => fv C.leave U x = (Fintype.card V : ℤ) + 1 - Uᶜ.card) =
        S.filter (fun x => fv B.leave U x = (Fintype.card V : ℤ) + 1 - Uᶜ.card) :=
      filter_congr fun x hx => by rw [repack_fv r (h.hS hx)]
    rw [he]
    exact h.c12
  · intro x hx hxS
    rw [repack_dU r hx]
    exact h.c13 x hx hxS

/-- Condition (9) in degree-sum form. -/
theorem SGood.sum_form (h : SGood A e U B S) :
    ∑ x ∈ U, dX B.leave U x =
      Uᶜ.card * (Fintype.card V + 1 - Uᶜ.card) + ∑ x ∈ U, dU B.leave U x := by
  rw [sum_dX, sum_dU]
  exact h.c9

end Definition

namespace SG

/-! ## Capacity: PSTS of order `w` with a given number of triples -/

section Capacity

/-- The sub-PSTS on a subfamily of blocks. -/
def subPSTS {Y : Type*} (P : PSTS Y) (T : Finset (Finset Y)) (hT : T ⊆ P.blocks) : PSTS Y where
  blocks := T
  triple := by
    intro t ht
    exact P.triple (hT ht)
  pair_unique := by
    intro s t x y hs ht
    exact P.pair_unique (hT hs) (hT ht)

theorem exists_card_of_le {Y : Type*} (P : PSTS Y) {t : ℕ} (ht : t ≤ P.blocks.card) :
    ∃ Q : PSTS Y, Q.blocks.card = t := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq ht
  exact ⟨subPSTS P T hT, hc⟩

theorem mapPSTS_card {Y Z : Type*} (P : PSTS Y) (f : Y ↪ Z) :
    (AHM.mapPSTS P f).blocks.card = P.blocks.card :=
  card_map _

theorem eq_of_three {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) {x y : α}
    (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) : ∃ z, z ≠ x ∧ z ≠ y ∧ t = {x, y, z} := by
  have h2 : ((t.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, ht]
  obtain ⟨z, hz⟩ := card_eq_one.mp h2
  have hzm : z ∈ (t.erase x).erase y := by
    rw [hz]
    exact mem_singleton_self z
  obtain ⟨hzy, hzx, hzt⟩ : z ≠ y ∧ z ≠ x ∧ z ∈ t := by
    simp only [mem_erase] at hzm
    exact ⟨hzm.1, hzm.2.1, hzm.2.2⟩
  refine ⟨z, hzx, hzy, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hzt
  · rw [ht]
    simp [hxy, hzx.symm, hzy.symm]

theorem edgeCount_le_of_cover {Y α : Type*} [Fintype Y] [Fintype α] (G : SimpleGraph Y)
    (φ : α → Sym2 Y) (h : ∀ x y, G.Adj x y → ∃ a, φ a = s(x, y)) :
    edgeCount G ≤ Fintype.card α := by
  classical
  unfold edgeCount
  calc _ ≤ (univ.image φ).card := card_le_card (fun e he => by
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | h x y =>
            obtain ⟨a, ha⟩ := h x y ((SimpleGraph.mem_edgeSet _).mp he)
            exact mem_image.mpr ⟨a, mem_univ _, ha⟩)
    _ ≤ univ.card := card_image_le
    _ = Fintype.card α := card_univ

theorem sum_three {R : Type*} [AddCommMonoid R] [DecidableEq R] {x y z : R} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ∑ i ∈ ({x, y, z} : Finset R), i = x + (y + z) := by
  rw [sum_insert (show x ∉ ({y, z} : Finset R) by simp [hxy, hxz]),
    sum_insert (show y ∉ ({z} : Finset R) by simp [hyz]), sum_singleton]

section SumPSTS

variable (n : ℕ) [NeZero n]

/-- Triples of `ℤ_n` with sum zero. -/
def sumPSTS : PSTS (ZMod n) where
  blocks := univ.filter (fun t : Finset (ZMod n) => t.card = 3 ∧ ∑ x ∈ t, x = 0)
  triple := by
    intro t ht
    exact (mem_filter.mp ht).2.1
  pair_unique := by
    intro s t x y hs ht hxy hxs hys hxt hyt
    obtain ⟨-, hs3, hs0⟩ := mem_filter.mp hs
    obtain ⟨-, ht3, ht0⟩ := mem_filter.mp ht
    obtain ⟨z, hzx, hzy, rfl⟩ := eq_of_three hs3 hxy hxs hys
    obtain ⟨z', hzx', hzy', rfl⟩ := eq_of_three ht3 hxy hxt hyt
    rw [sum_three hxy hzx.symm hzy.symm] at hs0
    rw [sum_three hxy hzx'.symm hzy'.symm] at ht0
    have : z = z' := by linear_combination hs0 - ht0
    rw [this]

theorem sumPSTS_card (hn : 11 ≤ n) : 2 * n - 8 ≤ (sumPSTS n).blocks.card := by
  have h1 := (sumPSTS n).leave_edge_add
  rw [ZMod.card] at h1
  have h2 := edgeCount_le_of_cover (sumPSTS n).leave (fun a : ZMod n => s(a, -a - a)) (by
    intro x y hadj
    obtain ⟨hxy, hnc⟩ := hadj
    by_cases h1 : -x - y = x
    · refine ⟨x, ?_⟩
      have : y = -x - x := by linear_combination -h1
      rw [this]
    · by_cases h2 : -x - y = y
      · refine ⟨y, ?_⟩
        have : x = -y - y := by linear_combination -h2
        rw [this, Sym2.eq_swap]
      · exfalso
        apply hnc
        refine ⟨{x, y, -x - y}, ?_, by simp, by simp⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · simp [hxy, Ne.symm h1, Ne.symm h2]
        · rw [sum_three hxy (Ne.symm h1) (Ne.symm h2)]
          ring)
  rw [ZMod.card] at h2
  have h3 : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have h4 : k + 11 - 1 = k + 10 := by omega
  rw [h4] at h3
  have h5 : 2 * (k + 11) - 8 = 2 * k + 14 := by omega
  rw [h5]
  nlinarith [Nat.zero_le (k * k)]

end SumPSTS

/-- A PSTS on `Fin n` from an explicit list, checked by `decide`. -/
def ofList {n : ℕ} (bl : Finset (Finset (Fin n))) (h3 : ∀ t ∈ bl, t.card = 3)
    (hp : ∀ s ∈ bl, ∀ t ∈ bl, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ∈ t → y ∈ t → s = t) :
    PSTS (Fin n) where
  blocks := bl
  triple := by
    intro t ht
    exact h3 t ht
  pair_unique := by
    intro s t x y hs ht hxy hxs hys hxt hyt
    exact hp s hs t ht x hxs y hys hxy hxt hyt

def P5 : PSTS (Fin 5) := ofList {{0, 1, 2}, {0, 3, 4}} (by decide +kernel) (by decide +kernel)

def P6 : PSTS (Fin 6) :=
  ofList {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} (by decide +kernel) (by decide +kernel)

def P7 : PSTS (Fin 7) :=
  ofList {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {0, 4, 5}, {1, 5, 6}, {0, 2, 6}}
    (by decide +kernel) (by decide +kernel)

def P8 : PSTS (Fin 8) :=
  ofList {{0, 1, 2}, {3, 4, 5}, {0, 3, 6}, {1, 4, 7}, {1, 5, 6}, {2, 3, 7}, {0, 5, 7}, {2, 4, 6}}
    (by decide +kernel) (by decide +kernel)

def P9 : PSTS (Fin 9) :=
  ofList {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {1, 4, 7}, {2, 5, 8}, {0, 4, 8},
    {1, 5, 6}, {2, 3, 7}, {0, 5, 7}, {1, 3, 8}, {2, 4, 6}} (by decide +kernel) (by decide +kernel)

/-- **Capacity** (the case of Schönheim's theorem used in Lemmas 6.5 and 6.11). -/
theorem capacity {w t : ℕ} (hw : 5 ≤ w) (ht : t ≤ 2 * w - 8) :
    ∃ P : PSTS (Fin w), P.blocks.card = t := by
  suffices h : ∃ P : PSTS (Fin w), 2 * w - 8 ≤ P.blocks.card by
    obtain ⟨P, hP⟩ := h
    exact exists_card_of_le P (ht.trans hP)
  rcases Nat.lt_or_ge w 11 with hlt | hge
  · interval_cases w
    · exact ⟨P5, by decide +kernel⟩
    · exact ⟨P6, by decide +kernel⟩
    · exact ⟨P7, by decide +kernel⟩
    · exact ⟨P8, by decide +kernel⟩
    · exact ⟨P9, by decide +kernel⟩
    · refine ⟨AHM.mapPSTS P9 (Fin.castLEEmb (by norm_num)), ?_⟩
      rw [mapPSTS_card]
      decide +kernel
  · haveI : NeZero w := ⟨by omega⟩
    let e : ZMod w ≃ Fin w := Fintype.equivFinOfCardEq (ZMod.card w)
    refine ⟨AHM.mapPSTS (sumPSTS w) e.toEmbedding, ?_⟩
    rw [mapPSTS_card]
    exact sumPSTS_card w hge

end Capacity

/-! ## Choosing four points of largest value -/

section Top

theorem exists_top4 {α : Type*} [DecidableEq α] (S : Finset α) (hS : 4 ≤ S.card) (g : α → ℤ) :
    ∃ Q ⊆ S, Q.card = 4 ∧ ∀ x ∈ Q, ∀ y ∈ S, y ∉ Q → g y ≤ g x := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hS
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image (S.powersetCard 4) (fun Q => ∑ x ∈ Q, g x)
    ⟨T, mem_powersetCard.mpr ⟨hTS, hT⟩⟩
  obtain ⟨hQS, hQ4⟩ := mem_powersetCard.mp hQ
  refine ⟨Q, hQS, hQ4, fun x hx y hy hyQ => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hyE : y ∉ Q.erase x := fun h => hyQ (mem_of_mem_erase h)
  have hQ' : insert y (Q.erase x) ∈ S.powersetCard 4 := by
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hy
      · exact hQS (mem_of_mem_erase hz)
    · rw [card_insert_of_notMem hyE, card_erase_of_mem hx, hQ4]
  have h1 : ∑ z ∈ insert y (Q.erase x), g z ≤ ∑ z ∈ Q, g z := hmax _ hQ'
  rw [sum_insert hyE, ← add_sum_erase Q g hx] at h1
  linarith

theorem top4_avg {α : Type*} [DecidableEq α] {S Q : Finset α} (hQS : Q ⊆ S) (hQ : Q.card = 4)
    (g : α → ℤ) (htop : ∀ x ∈ Q, ∀ y ∈ S, y ∉ Q → g y ≤ g x) :
    4 * ∑ x ∈ S, g x ≤ (S.card : ℤ) * ∑ x ∈ Q, g x := by
  have hsplit := sum_sdiff hQS (f := g)
  have hcard := card_sdiff_add_card_eq_card hQS
  have key : ∑ x ∈ Q, ∑ y ∈ S \ Q, g y ≤ ∑ x ∈ Q, ∑ y ∈ S \ Q, g x :=
    sum_le_sum fun x hx => sum_le_sum fun y hy =>
      htop x hx y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  simp only [sum_const, nsmul_eq_mul, hQ, Nat.cast_ofNat] at key
  rw [← mul_sum] at key
  have hc : (S.card : ℤ) = (S \ Q).card + 4 := by
    rw [hQ] at hcard
    exact_mod_cast hcard.symm
  rw [hc, ← hsplit]
  linarith

end Top

/-! ## One insertion step: repack, then add a `U₁`-type triple -/

section Step

variable {X : Type v} [Fintype X] [DecidableEq X] {U : Finset X}

/-- What a repack-and-insert step through `a ∈ U` does to `B`. -/
structure StepOut (U : Finset X) (B D : PSTS X) (a : X) : Prop where
  blocks_U : ∀ t, t ⊆ U → t ∈ B.blocks → t ∈ D.blocks
  leave_U : ∀ x ∈ U, ∀ y ∈ U, (D.leave.Adj x y ↔ B.leave.Adj x y)
  dU_eq : ∀ x ∈ U, dU D.leave U x = dU B.leave U x
  dX_ne : ∀ x ∈ U, x ≠ a → dX D.leave U x = dX B.leave U x
  dX_a : dX D.leave U a + 2 = dX B.leave U a
  sumX : ∑ x ∈ U, dX D.leave U x + 2 = ∑ x ∈ U, dX B.leave U x
  inducedW : edgeCount (induced D.leave Uᶜ) + 1 = edgeCount (induced B.leave Uᶜ)

theorem step {B : PSTS X} {Q : Finset X} (hQU : Q ⊆ U) (h : RepackInsertOne U Q B) :
    ∃ D a, a ∈ Q ∧ StepOut U B D a := by
  obtain ⟨T, ⟨C, D, hr, hT, hDe⟩, htype, haQ⟩ := h
  obtain ⟨a, haTQ⟩ := haQ
  have haT : a ∈ T := (mem_inter.mp haTQ).1
  have haQ : a ∈ Q := (mem_inter.mp haTQ).2
  have haU : a ∈ U := hQU haQ
  have hmem : ∀ t, t ∈ D.blocks ↔ t = T ∨ t ∈ C.blocks := by
    intro t
    constructor
    · intro ht
      by_cases htT : t = T
      · exact Or.inl htT
      · right
        rw [← hDe]
        exact mem_erase.mpr ⟨htT, ht⟩
    · rintro (rfl | ht)
      · exact hT
      · rw [← hDe] at ht
        exact (mem_erase.mp ht).2
  have hTC : T ∉ C.blocks := by
    rw [← hDe]
    exact fun h => (mem_erase.mp h).1 rfl
  have hcov : ∀ p q, D.Covered p q ↔ C.Covered p q ∨ (p ∈ T ∧ q ∈ T) := by
    intro p q
    constructor
    · rintro ⟨t, ht, hp, hq⟩
      rcases (hmem t).mp ht with rfl | ht
      · exact Or.inr ⟨hp, hq⟩
      · exact Or.inl ⟨t, ht, hp, hq⟩
    · rintro (⟨t, ht, hp, hq⟩ | ⟨hp, hq⟩)
      · exact ⟨t, (hmem t).mpr (Or.inr ht), hp, hq⟩
      · exact ⟨T, hT, hp, hq⟩
  have hleave : ∀ p q, D.leave.Adj p q ↔ C.leave.Adj p q ∧ ¬ (p ∈ T ∧ q ∈ T) := by
    intro p q
    rw [PSTS.leave_adj, PSTS.leave_adj, hcov]
    tauto
  have htype' : (T ∩ U).card = 1 := by
    have h1 := htype
    unfold PSTS.blockType at h1
    convert h1
  have honeU : ∀ y ∈ T, y ∈ U → y = a := by
    intro y hyT hyU
    exact card_le_one.mp htype'.le y (mem_inter.mpr ⟨hyT, hyU⟩) a (mem_inter.mpr ⟨haT, haU⟩)
  have hTfree : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → C.leave.Adj p q := by
    intro p hp q hq hpq
    refine ⟨hpq, ?_⟩
    rintro ⟨s, hs, hps, hqs⟩
    have := D.pair_unique ((hmem s).mpr (Or.inr hs)) hT hpq hps hqs hp hq
    exact hTC (this ▸ hs)
  have hleaveU : ∀ x ∈ U, ∀ y ∈ U, (D.leave.Adj x y ↔ B.leave.Adj x y) := by
    intro x hx y hy
    rw [hleave, ← hr.leave_inside hx hy]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun hxy => ?_⟩
      exact h.ne ((honeU x hxy.1 hx).trans (honeU y hxy.2 hy).symm)
  have hdU : ∀ x ∈ U, dU D.leave U x = dU B.leave U x := by
    intro x hx
    unfold dU
    congr 1
    ext y
    simp only [mem_neighborsWithin]
    exact ⟨fun h => ⟨h.1, (hleaveU x hx y h.1).mp h.2⟩,
      fun h => ⟨h.1, (hleaveU x hx y h.1).mpr h.2⟩⟩
  have hdXC : ∀ x ∈ U, dX C.leave U x = dX B.leave U x := fun x hx => repack_dX hr hx
  have hdXne : ∀ x ∈ U, x ≠ a → dX D.leave U x = dX B.leave U x := by
    intro x hx hxa
    have hxT : x ∉ T := fun h => hxa (honeU x h hx)
    rw [← hdXC x hx]
    unfold dX
    congr 1
    ext y
    simp only [mem_neighborsWithin, hleave, hxT, false_and, not_false_eq_true, and_true]
  have hdXa : dX D.leave U a + 2 = dX B.leave U a := by
    rw [← hdXC a haU]
    unfold dX
    have hsub : T.erase a ⊆ neighborsWithin C.leave Uᶜ a := by
      intro y hy
      obtain ⟨hya, hyT⟩ := mem_erase.mp hy
      exact mem_neighborsWithin.mpr ⟨mem_compl.mpr (fun hyU => hya (honeU y hyT hyU)),
        hTfree a haT y hyT (Ne.symm hya)⟩
    have heq : neighborsWithin D.leave Uᶜ a = neighborsWithin C.leave Uᶜ a \ T.erase a := by
      ext y
      simp only [mem_neighborsWithin, mem_sdiff, mem_erase, hleave]
      constructor
      · rintro ⟨hy, hadj, hn⟩
        exact ⟨⟨hy, hadj⟩, fun h => hn ⟨haT, h.2⟩⟩
      · rintro ⟨⟨hy, hadj⟩, hn⟩
        exact ⟨hy, hadj, fun h => hn ⟨hadj.ne.symm, h.2⟩⟩
    have hc2 : (T.erase a).card = 2 := by
      rw [card_erase_of_mem haT, D.triple hT]
    rw [heq, ← hc2]
    exact card_sdiff_add_card_eq_card hsub
  have hsumX : ∑ x ∈ U, dX D.leave U x + 2 = ∑ x ∈ U, dX B.leave U x := by
    have e1 := add_sum_erase U (fun x => dX D.leave U x) haU
    have e2 := add_sum_erase U (fun x => dX B.leave U x) haU
    have e3 : ∑ x ∈ U.erase a, dX D.leave U x = ∑ x ∈ U.erase a, dX B.leave U x :=
      sum_congr rfl (fun x hx => hdXne x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
    beta_reduce at e1 e2
    omega
  have hindU : induced D.leave U = induced B.leave U := by
    ext x y
    exact hleaveU x.1 x.2 y.1 y.2
  have hcrossD : edgeCount (cross D.leave U) + 2 = edgeCount (cross B.leave U) := by
    rw [← sum_dX, ← sum_dX]
    exact hsumX
  have hDcard : D.blocks.card = C.blocks.card + 1 := by
    have : D.blocks = insert T C.blocks := by
      ext t
      rw [hmem, mem_insert]
    rw [this, card_insert_of_notMem hTC]
  have h1 := D.leave_edge_add
  have h2 := B.leave_edge_add
  have h3 := edge_split D.leave U
  have h4 := edge_split B.leave U
  rw [hindU] at h3
  rw [hDcard, hr.card_blocks] at h1
  refine ⟨D, a, haQ, ⟨fun t ht htB => (hmem t).mpr (Or.inr ((hr.blocks_inside ht).mpr htB)),
    hleaveU, hdU, hdXne, hdXa, hsumX, ?_⟩⟩
  omega

end Step

/-! ## The iteration of Lemma 6.5 -/

section Iterate

variable {X : Type v} [Fintype X] [DecidableEq X] (U S : Finset X) (B0 : PSTS X) (M : ℤ)

/-- The invariant after `k` insertions. -/
structure Inv (B : PSTS X) (k : ℕ) : Prop where
  blocks : ∀ t, t ⊆ U → t ∈ B0.blocks → t ∈ B.blocks
  leave_U : ∀ x ∈ U, ∀ y ∈ U, (B.leave.Adj x y ↔ B0.leave.Adj x y)
  dU_eq : ∀ x ∈ U, dU B.leave U x = dU B0.leave U x
  dX_le : ∀ x ∈ U, dX B.leave U x ≤ dX B0.leave U x
  dX_out : ∀ x ∈ U, x ∉ S → dX B.leave U x = dX B0.leave U x
  sum : ∑ x ∈ U, dX B.leave U x + 2 * k = ∑ x ∈ U, dX B0.leave U x
  inducedW : edgeCount (induced B.leave Uᶜ) + k = edgeCount (induced B0.leave Uᶜ)
  pos : ∀ x ∈ S, 1 ≤ fv B.leave U x
  sat : (S.filter (fun x => fv B.leave U x = M)).card ≤ 3 ∨
    (S.filter (fun x => fv B.leave U x = M)).card + k ≤
      (S.filter (fun x => fv B0.leave U x = M)).card

variable {U S B0 M}

theorem Inv.fv_le {B : PSTS X} {k : ℕ} (hI : Inv U S B0 M B k) {x : X} (hx : x ∈ U) :
    fv B.leave U x ≤ fv B0.leave U x := by
  have h1 : (dX B.leave U x : ℤ) ≤ dX B0.leave U x := by exact_mod_cast hI.dX_le x hx
  unfold fv
  rw [hI.dU_eq x hx]
  linarith

theorem Inv.fv_out {B : PSTS X} {k : ℕ} (hI : Inv U S B0 M B k) {x : X} (hx : x ∈ U)
    (hxS : x ∉ S) : fv B.leave U x = fv B0.leave U x := by
  unfold fv
  rw [hI.dU_eq x hx, hI.dX_out x hx hxS]

theorem iterate (hSU : S ⊆ U)
    (hcap : ∀ x ∈ S, fv B0.leave U x ≤ M)
    (hpos : ∀ x ∈ S, 1 ≤ fv B0.leave U x)
    (hR : ∀ x ∈ U, x ∉ S → fv B0.leave U x ≤ 0)
    (hsum : ∑ x ∈ U, fv B0.leave U x =
      (Uᶜ.card : ℤ) * M + 2 * (edgeCount (induced B0.leave Uᶜ) : ℤ))
    (hs4 : 4 ≤ S.card)
    (hA1 : (2 * (Uᶜ.card : ℤ) + 1) * S.card < 4 * ((Uᶜ.card : ℤ) * M + 2))
    (hA2 : 3 * M + 2 * ((S.card : ℤ) - 3) < (Uᶜ.card : ℤ) * M + 2) :
    ∀ k, k ≤ edgeCount (induced B0.leave Uᶜ) → ∃ B : PSTS X, Inv U S B0 M B k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨B0, fun t _ ht => ht, fun x _ y _ => Iff.rfl, fun x _ => rfl, fun x _ => le_rfl,
      fun x _ _ => rfl, by simp, by simp, hpos, Or.inr (by simp)⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hI⟩ := ih (by omega)
    have hcapB : ∀ x ∈ S, fv B.leave U x ≤ M :=
      fun x hx => (hI.fv_le (hSU hx)).trans (hcap x hx)
    have hRB : ∀ x ∈ U, x ∉ S → fv B.leave U x ≤ 0 :=
      fun x hx hxS => (hI.fv_le hx).trans (hR x hx hxS)
    have hsumU : ∑ x ∈ U, fv B.leave U x = ∑ x ∈ U, fv B0.leave U x - 2 * k := by
      have h1 : (∑ x ∈ U, (dX B.leave U x : ℤ)) + 2 * k = ∑ x ∈ U, (dX B0.leave U x : ℤ) := by
        exact_mod_cast hI.sum
      have h2 : ∑ x ∈ U, fv B.leave U x =
          ∑ x ∈ U, ((dX B.leave U x : ℤ) - dU B0.leave U x) :=
        sum_congr rfl fun x hx => by unfold fv; rw [hI.dU_eq x hx]
      rw [h2]
      simp only [fv, sum_sub_distrib]
      linarith
    have hF : (Uᶜ.card : ℤ) * M + 2 ≤ ∑ x ∈ S, fv B.leave U x := by
      have h1 := sum_sdiff hSU (f := fun x => fv B.leave U x)
      have h2 : ∑ x ∈ U \ S, fv B.leave U x ≤ 0 :=
        sum_nonpos fun x hx => hRB x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      have hk' : ((k : ℕ) : ℤ) + 1 ≤ edgeCount (induced B0.leave Uᶜ) := by exact_mod_cast hk
      linarith
    obtain ⟨Q, hQS, hQ4, htop⟩ := exists_top4 S hs4 (fv B.leave U)
    have havg := top4_avg hQS hQ4 (fv B.leave U) htop
    have hQsum : 2 * (Uᶜ.card : ℤ) + 2 ≤ ∑ x ∈ Q, fv B.leave U x := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ x ∈ Q, fv B.leave U x ≤ 2 * (Uᶜ.card : ℤ) + 1 :=
        Int.le_of_lt_add_one (by linarith)
      have hs0 : (0 : ℤ) ≤ S.card := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hs0
      linarith
    have hdXQ : ∑ x ∈ Q, fv B.leave U x ≤ ∑ x ∈ Q, (dX B.leave U x : ℤ) :=
      sum_le_sum fun x _ => by
        unfold fv
        have : (0 : ℤ) ≤ dU B.leave U x := by positivity
        linarith
    have hc : 2 * Uᶜ.card + 2 ≤ ∑ a ∈ Q, dX B.leave U a := by
      have : ((2 * Uᶜ.card + 2 : ℕ) : ℤ) ≤ ((∑ a ∈ Q, dX B.leave U a : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hc' : 2 * Uᶜ.card + 2 ≤ ∑ a ∈ Q, (neighborsWithin B.leave Uᶜ a).card := hc
    have hW : 0 < edgeCount (induced B.leave Uᶜ) := by
      have := hI.inducedW
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_of_pos hW
    have h63 := lemma6_3 (hQS.trans hSU) hQ4 (mem_compl.mp hx) (mem_compl.mp hy) hxy hc'
    obtain ⟨D, a, haQ, hst⟩ := step (hQS.trans hSU) h63
    have haS : a ∈ S := hQS haQ
    have haU : a ∈ U := hSU haS
    have hfvD : ∀ x ∈ U, x ≠ a → fv D.leave U x = fv B.leave U x := by
      intro x hx hxa
      unfold fv
      rw [hst.dU_eq x hx, hst.dX_ne x hx hxa]
    have hfvDa : fv D.leave U a = fv B.leave U a - 2 := by
      have := hst.dX_a
      unfold fv
      rw [hst.dU_eq a haU]
      omega
    have ha3 : 3 ≤ fv B.leave U a := by
      by_contra hlt
      push_neg at hlt
      have hlt2 : fv B.leave U a ≤ 2 := by omega
      have hsd := sum_sdiff hQS (f := fv B.leave U)
      have hcd := card_sdiff_add_card_eq_card hQS
      rw [hQ4] at hcd
      have h1 : ∑ y ∈ S \ Q, fv B.leave U y ≤ ((S \ Q).card : ℤ) * 2 := by
        have := sum_le_card_nsmul (S \ Q) (fv B.leave U) 2 (fun y hy => by
          have := htop a haQ y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
          linarith)
        simpa using this
      have h2 : ∑ y ∈ Q, fv B.leave U y ≤ fv B.leave U a + 3 * M := by
        rw [← add_sum_erase Q _ haQ]
        have := sum_le_card_nsmul (Q.erase a) (fv B.leave U) M
          (fun y hy => hcapB y (hQS (mem_of_mem_erase hy)))
        rw [card_erase_of_mem haQ, hQ4] at this
        simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat] at this
        linarith
      have hcd' : ((S \ Q).card : ℤ) + 4 = S.card := by exact_mod_cast hcd
      linarith
    have hsub : S.filter (fun x => fv D.leave U x = M) ⊆
        S.filter (fun x => fv B.leave U x = M) := by
      intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxS, ?_⟩
      by_cases hxa : x = a
      · rw [hxa, hfvDa] at hxM
        have := hcapB a haS
        exfalso
        linarith
      · rwa [hfvD x (hSU hxS) hxa] at hxM
    refine ⟨D,
      { blocks := fun t ht h0 => hst.blocks_U t ht (hI.blocks t ht h0)
        leave_U := fun x hx y hy => (hst.leave_U x hx y hy).trans (hI.leave_U x hx y hy)
        dU_eq := fun x hx => (hst.dU_eq x hx).trans (hI.dU_eq x hx)
        dX_le := fun x hx => ?_
        dX_out := fun x hx hxS => ?_
        sum := ?_
        inducedW := ?_
        pos := fun x hx => ?_
        sat := ?_ }⟩
    · by_cases hxa : x = a
      · rw [hxa]
        have h1 := hst.dX_a
        have h2 := hI.dX_le a haU
        omega
      · rw [hst.dX_ne x hx hxa]
        exact hI.dX_le x hx
    · have hxa : x ≠ a := fun h => hxS (h ▸ haS)
      rw [hst.dX_ne x hx hxa]
      exact hI.dX_out x hx hxS
    · have h1 := hst.sumX
      have h2 := hI.sum
      omega
    · have h1 := hst.inducedW
      have h2 := hI.inducedW
      omega
    · by_cases hxa : x = a
      · rw [hxa, hfvDa]
        linarith
      · rw [hfvD x (hSU hx) hxa]
        exact hI.pos x hx
    · rcases hI.sat with h | h
      · exact Or.inl ((card_le_card hsub).trans h)
      · by_cases h4 : 4 ≤ (S.filter (fun x => fv B.leave U x = M)).card
        · right
          have haM : fv B.leave U a = M := by
            by_contra hne
            have hlt : fv B.leave U a < M := lt_of_le_of_ne (hcapB a haS) hne
            have hsubQ : S.filter (fun x => fv B.leave U x = M) ⊆ Q.erase a := by
              intro y hy
              obtain ⟨hyS, hyM⟩ := mem_filter.mp hy
              by_cases hyQ : y ∈ Q
              · refine mem_erase.mpr ⟨fun hya => ?_, hyQ⟩
                rw [hya] at hyM
                exact hne hyM
              · have := htop a haQ y hyS hyQ
                exfalso
                linarith
            have := card_le_card hsubQ
            rw [card_erase_of_mem haQ, hQ4] at this
            omega
          have hsub2 : S.filter (fun x => fv D.leave U x = M) ⊆
              (S.filter (fun x => fv B.leave U x = M)).erase a := by
            intro y hy
            refine mem_erase.mpr ⟨fun hya => ?_, hsub hy⟩
            rw [hya] at hy
            have := (mem_filter.mp hy).2
            rw [hfvDa, haM] at this
            linarith
          have := card_le_card hsub2
          rw [card_erase_of_mem (mem_filter.mpr ⟨haS, haM⟩)] at this
          omega
        · left
          have := card_le_card hsub
          omega

end Iterate

/-! ## The start of Lemma 6.5: `A ∪ B* ∪ {coloured edges of L(S)}` on `V ⊕ Fin w` -/

section Initial

variable {V : Type u} [Fintype V] [DecidableEq V] {w : ℕ}

theorem Ucol_eq : AHM.Ucol V w = univ.map Function.Embedding.inl := by
  ext y
  cases y <;> simp [AHM.Ucol]

theorem Ucol_compl : (AHM.Ucol V w)ᶜ = univ.map Function.Embedding.inr := by
  ext y
  cases y <;> simp [AHM.Ucol]

theorem Ucol_compl_card : (AHM.Ucol V w)ᶜ.card = w := by
  rw [Ucol_compl, card_map, card_univ, Fintype.card_fin]

variable (A : PSTS V) (H : SimpleGraph V) [DecidableRel H.Adj]
  (κ : H.lineGraph.Coloring (Fin w)) (P : PSTS (Fin w))

/-- `A` on the old points. -/
def iA : PSTS (V ⊕ Fin w) := AHM.mapPSTS A Function.Embedding.inl

/-- `B*` on the new points. -/
def iP : PSTS (V ⊕ Fin w) := AHM.mapPSTS P Function.Embedding.inr

theorem iA_cov {x y : V ⊕ Fin w} (h : (iA (w := w) A).Covered x y) :
    ∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ A.Covered a b := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := AHM.covered_map_range h
  exact ⟨a, b, rfl, rfl, hab⟩

theorem iP_cov {x y : V ⊕ Fin w} (h : (iP (V := V) P).Covered x y) :
    ∃ c d, x = Sum.inr c ∧ y = Sum.inr d ∧ P.Covered c d := by
  obtain ⟨c, d, rfl, rfl, hcd⟩ := AHM.covered_map_range h
  exact ⟨c, d, rfl, rfl, hcd⟩

theorem iA_cov_inl {a b : V} :
    (iA (w := w) A).Covered (Sum.inl a) (Sum.inl b) ↔ A.Covered a b :=
  AHM.covered_mapPSTS_iff (B := A) (f := Function.Embedding.inl) (x := a) (y := b)

theorem iP_cov_inr {c d : Fin w} :
    (iP (V := V) P).Covered (Sum.inr c) (Sum.inr d) ↔ P.Covered c d :=
  AHM.covered_mapPSTS_iff (B := P) (f := Function.Embedding.inr) (x := c) (y := d)

theorem C0_not_inr {c d : Fin w} (hcd : c ≠ d) :
    ¬ (AHM.C0 H κ).Covered (Sum.inr c) (Sum.inr d) :=
  AHM.C_not_cov_inr (Repacking.refl (AHM.Ucol V w) (AHM.C0 H κ)) hcd

variable {A H} in
theorem disjAC (hH : ∀ a b, H.Adj a b → A.leave.Adj a b) :
    ∀ x y, x ≠ y → (iA (w := w) A).Covered x y → (AHM.C0 H κ).Covered x y → False := by
  intro x y hxy hA hC
  obtain ⟨a, b, rfl, rfl, hab⟩ := iA_cov A hA
  have hne : a ≠ b := fun e => hxy (by rw [e])
  exact (hH a b ((AHM.C0_cov_inl H κ hne).mp hC)).2 hab

/-- `A ∪ {coloured edges}`. -/
noncomputable def i1 (hH : ∀ a b, H.Adj a b → A.leave.Adj a b) : PSTS (V ⊕ Fin w) :=
  AHM.unionPSTS (iA A) (AHM.C0 H κ) (disjAC κ hH)

theorem disj1P (hH : ∀ a b, H.Adj a b → A.leave.Adj a b) :
    ∀ x y, x ≠ y → (i1 A H κ hH).Covered x y → (iP (V := V) P).Covered x y → False := by
  intro x y hxy h1 hP
  obtain ⟨c, d, rfl, rfl, -⟩ := iP_cov P hP
  rcases AHM.covered_unionPSTS.mp h1 with hA | hC
  · obtain ⟨a, b, he, -, -⟩ := iA_cov A hA
    exact Sum.inr_ne_inl he
  · exact C0_not_inr H κ (fun e => hxy (by rw [e])) hC

/-- The start `B₀` of the construction of Lemma 6.5. -/
noncomputable def i0 (hH : ∀ a b, H.Adj a b → A.leave.Adj a b) : PSTS (V ⊕ Fin w) :=
  AHM.unionPSTS (i1 A H κ hH) (iP P) (disj1P A H κ P hH)

variable (hH : ∀ a b, H.Adj a b → A.leave.Adj a b)

theorem i0_cov (x y : V ⊕ Fin w) : (i0 A H κ P hH).Covered x y ↔
    (iA A).Covered x y ∨ (AHM.C0 H κ).Covered x y ∨ (iP P).Covered x y := by
  constructor
  · intro h
    rcases AHM.covered_unionPSTS.mp h with h | h
    · rcases AHM.covered_unionPSTS.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact AHM.covered_unionPSTS.mpr (Or.inl (AHM.covered_unionPSTS.mpr (Or.inl h)))
    · exact AHM.covered_unionPSTS.mpr (Or.inl (AHM.covered_unionPSTS.mpr (Or.inr h)))
    · exact AHM.covered_unionPSTS.mpr (Or.inr h)

theorem i0_cov_inl {a b : V} (hab : a ≠ b) :
    (i0 A H κ P hH).Covered (Sum.inl a) (Sum.inl b) ↔ A.Covered a b ∨ H.Adj a b := by
  rw [i0_cov, iA_cov_inl, AHM.C0_cov_inl H κ hab]
  have : ¬ (iP (V := V) P).Covered (Sum.inl a) (Sum.inl b) := fun h => by
    obtain ⟨c, d, he, -, -⟩ := iP_cov P h
    exact Sum.inl_ne_inr he
  tauto

theorem i0_cov_mix (a : V) (c : Fin w) :
    (i0 A H κ P hH).Covered (Sum.inl a) (Sum.inr c) ↔
      (AHM.C0 H κ).Covered (Sum.inl a) (Sum.inr c) := by
  rw [i0_cov]
  have h1 : ¬ (iA (w := w) A).Covered (Sum.inl a) (Sum.inr c) := fun h => by
    obtain ⟨_, _, -, he, -⟩ := iA_cov A h
    exact Sum.inr_ne_inl he
  have h2 : ¬ (iP (V := V) P).Covered (Sum.inl a) (Sum.inr c) := fun h => by
    obtain ⟨_, _, he, -, -⟩ := iP_cov P h
    exact Sum.inl_ne_inr he
  tauto

theorem i0_cov_inr {c d : Fin w} (hcd : c ≠ d) :
    (i0 A H κ P hH).Covered (Sum.inr c) (Sum.inr d) ↔ P.Covered c d := by
  rw [i0_cov, iP_cov_inr]
  have h1 : ¬ (iA (w := w) A).Covered (Sum.inr c) (Sum.inr d) := fun h => by
    obtain ⟨_, _, he, -, -⟩ := iA_cov A h
    exact Sum.inr_ne_inl he
  have h2 := C0_not_inr H κ hcd
  tauto

theorem i0_leave_inl (a b : V) :
    (i0 A H κ P hH).leave.Adj (Sum.inl a) (Sum.inl b) ↔ A.leave.Adj a b ∧ ¬ H.Adj a b := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [PSTS.leave_adj, PSTS.leave_adj, i0_cov_inl A H κ P hH hab]
    have : (Sum.inl a : V ⊕ Fin w) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
    tauto

theorem i0_emb {t : Finset V} (ht : t ∈ A.blocks) :
    t.map Function.Embedding.inl ∈ (i0 A H κ P hH).blocks :=
  mem_union_left _ (mem_union_left _ (AHM.mem_mapPSTS.mpr ⟨t, ht, rfl⟩))

theorem i0_dU (a : V) :
    dU (i0 A H κ P hH).leave (AHM.Ucol V w) (Sum.inl a) + degree H a = degree A.leave a := by
  have e1 : neighborsWithin (i0 A H κ P hH).leave (AHM.Ucol V w) (Sum.inl a) =
      ((neighborsWithin A.leave univ a).filter (fun b => ¬ H.Adj a b)).map
        Function.Embedding.inl := by
    ext y
    rw [mem_neighborsWithin, mem_map]
    cases y with
    | inl b =>
      constructor
      · rintro ⟨-, h⟩
        rw [i0_leave_inl] at h
        exact ⟨b, mem_filter.mpr ⟨mem_neighborsWithin.mpr ⟨mem_univ _, h.1⟩, h.2⟩, rfl⟩
      · rintro ⟨b', hb', he⟩
        obtain rfl : b' = b := Sum.inl_injective he
        obtain ⟨hb1, hb2⟩ := mem_filter.mp hb'
        exact ⟨AHM.inl_mem_Ucol, (i0_leave_inl A H κ P hH a b').mpr
          ⟨(mem_neighborsWithin.mp hb1).2, hb2⟩⟩
    | inr c =>
      constructor
      · rintro ⟨h, -⟩
        exact absurd h AHM.inr_not_mem_Ucol
      · rintro ⟨b', -, he⟩
        exact absurd he Sum.inl_ne_inr
  have e2 : neighborsWithin H univ a =
      (neighborsWithin A.leave univ a).filter (fun b => H.Adj a b) := by
    ext b
    simp only [mem_neighborsWithin, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hH a b h, h⟩, fun h => h.2⟩
  unfold dU Graph.degree
  rw [e1, e2, card_map, add_comm]
  exact card_filter_add_card_filter_not _

theorem C0_mix_card (a : V)
    [DecidablePred (fun c : Fin w => (AHM.C0 H κ).Covered (Sum.inl a) (Sum.inr c))] :
    (univ.filter (fun c : Fin w => (AHM.C0 H κ).Covered (Sum.inl a) (Sum.inr c))).card =
      degree H a := by
  symm
  unfold Graph.degree
  refine card_bij (fun b hb => κ ⟨s(a, b), H.mem_edgeSet.mpr (mem_neighborsWithin.mp hb).2⟩)
    ?_ ?_ ?_
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact ⟨AHM.cblk H κ ⟨s(a, b), H.mem_edgeSet.mpr (mem_neighborsWithin.mp hb).2⟩,
      mem_image.mpr ⟨_, mem_univ _, rfl⟩,
      (AHM.mem_cblk_inl H κ).mpr (Sym2.mem_mk_left a b), (AHM.mem_cblk_inr H κ).mpr rfl⟩
  · intro b1 hb1 b2 hb2 he
    by_contra hne
    exact κ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => hne (Sym2.congr_right.mp (congrArg Subtype.val h)), a,
        Sym2.mem_mk_left a b1, Sym2.mem_mk_left a b2⟩) he
  · intro c hc
    obtain ⟨t, ht, hat, hct⟩ := (mem_filter.mp hc).2
    obtain ⟨e, -, rfl⟩ := mem_image.mp ht
    rw [AHM.mem_cblk_inl] at hat
    rw [AHM.mem_cblk_inr] at hct
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hat
    have hadj : H.Adj a b := by
      rw [← H.mem_edgeSet, ← hb]
      exact e.2
    refine ⟨b, mem_neighborsWithin.mpr ⟨mem_univ _, hadj⟩, ?_⟩
    rw [hct]
    congr 1
    exact Subtype.ext hb.symm

theorem i0_dX (a : V) :
    dX (i0 A H κ P hH).leave (AHM.Ucol V w) (Sum.inl a) + degree H a = w := by
  classical
  have e1 : neighborsWithin (i0 A H κ P hH).leave (AHM.Ucol V w)ᶜ (Sum.inl a) =
      (univ.filter (fun c : Fin w => ¬ (AHM.C0 H κ).Covered (Sum.inl a) (Sum.inr c))).map
        Function.Embedding.inr := by
    ext y
    rw [mem_neighborsWithin, mem_map, mem_compl]
    cases y with
    | inl b =>
      constructor
      · rintro ⟨h, -⟩
        exact absurd AHM.inl_mem_Ucol h
      · rintro ⟨c, -, he⟩
        exact absurd he Sum.inr_ne_inl
    | inr c =>
      constructor
      · rintro ⟨-, h⟩
        refine ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [← i0_cov_mix A H κ P hH]
        exact h.2
      · rintro ⟨c', hc', he⟩
        obtain rfl : c' = c := Sum.inr_injective he
        exact ⟨AHM.inr_not_mem_Ucol, Sum.inl_ne_inr,
          fun h => (mem_filter.mp hc').2 ((i0_cov_mix A H κ P hH a c').mp h)⟩
  unfold dX
  rw [e1, card_map, ← C0_mix_card H κ a, add_comm, card_filter_add_card_filter_not, card_univ,
    Fintype.card_fin]

theorem i0_W :
    edgeCount (induced (i0 A H κ P hH).leave (AHM.Ucol V w)ᶜ) + 3 * P.blocks.card =
      w.choose 2 := by
  let φ : Fin w → {y // y ∈ (AHM.Ucol V w)ᶜ} :=
    fun c => ⟨Sum.inr c, mem_compl.mpr AHM.inr_not_mem_Ucol⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun c d h => Sum.inr_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    cases y with
    | inl b => exact absurd AHM.inl_mem_Ucol (mem_compl.mp hy)
    | inr c => exact ⟨c, rfl⟩
  let iso : P.leave ≃g induced (i0 A H κ P hH).leave (AHM.Ucol V w)ᶜ :=
    { toEquiv := Equiv.ofBijective φ hφ
      map_rel_iff' := by
        intro c d
        change (i0 A H κ P hH).leave.Adj (Sum.inr c) (Sum.inr d) ↔ P.leave.Adj c d
        by_cases hcd : c = d
        · subst hcd
          simp
        · rw [PSTS.leave_adj, PSTS.leave_adj, i0_cov_inr A H κ P hH hcd]
          have : (Sum.inr c : V ⊕ Fin w) ≠ Sum.inr d := fun e => hcd (Sum.inr_injective e)
          tauto }
  have h1 : edgeCount P.leave = edgeCount (induced (i0 A H κ P hH).leave (AHM.Ucol V w)ᶜ) := by
    rw [edgeCount_eq_natCard, edgeCount_eq_natCard]
    exact Nat.card_congr (SimpleGraph.Iso.mapEdgeSet iso)
  have h2 := P.leave_edge_add
  rw [Fintype.card_fin] at h2
  omega

end Initial

/-- `L(S)`: the edges of `L` with both ends in `S`. -/
def restrict {V : Type u} (L : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := L.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => L.irrefl h.1⟩

/-! ## Lemma 6.5 from the start `B₀` -/

section Core

variable {V : Type u} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4000000 in
theorem core (A : PSTS V) (hA : A.Maximal) (w : ℕ) (hu : 9 ≤ Fintype.card V)
    (hw : (Fintype.card V + 2) / 2 = w)
    (hlo : w ≤ maxDegree A.leave) (hhi : maxDegree A.leave ≤ Fintype.card V - 3)
    (he : edgeCount A.leave ≤ 3 * Fintype.card V - 21)
    (B0 : PSTS (V ⊕ Fin w)) (g : V → ℕ) (U S : Finset (V ⊕ Fin w)) (S0 : Finset V)
    (hU : U = univ.map Function.Embedding.inl) (hUc : Uᶜ.card = w)
    (hS0 : S0 = univ.filter (fun a => degree A.leave a ≤ w - 1))
    (hS : S = S0.map Function.Embedding.inl)
    (hemb : ∀ t ∈ A.blocks, t.map Function.Embedding.inl ∈ B0.blocks)
    (hleave : ∀ a b, B0.leave.Adj (Sum.inl a) (Sum.inl b) ↔
      A.leave.Adj a b ∧ ¬ (a ∈ S0 ∧ b ∈ S0))
    (hdU : ∀ a, dU B0.leave U (Sum.inl a) + g a = degree A.leave a)
    (hdX : ∀ a, dX B0.leave U (Sum.inl a) + g a = w)
    (hg : ∀ a, w ≤ degree A.leave a → g a = 0)
    (hW : edgeCount (induced B0.leave Uᶜ) + edgeCount A.leave = w.choose 2) :
    ∃ B : PSTS (V ⊕ Fin w), SGood A Function.Embedding.inl U B S := by
  classical
  set u := Fintype.card V with hu_def
  -- membership in `U` and `S`
  have hinlU : ∀ a, (Sum.inl a : V ⊕ Fin w) ∈ U := fun a => by
    rw [hU]
    exact mem_map_of_mem _ (mem_univ a)
  have hUinl : ∀ x ∈ U, ∃ a, x = Sum.inl a := by
    intro x hx
    rw [hU] at hx
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact ⟨a, rfl⟩
  have hmemS0 : ∀ a, a ∈ S0 ↔ degree A.leave a ≤ w - 1 := fun a => by
    rw [hS0, mem_filter]
    simp
  have hinlS : ∀ a, (Sum.inl a : V ⊕ Fin w) ∈ S ↔ a ∈ S0 := fun a => by
    rw [hS]
    exact mem_map' _
  have hSinl : ∀ x ∈ S, ∃ a ∈ S0, x = Sum.inl a := by
    intro x hx
    rw [hS] at hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact ⟨a, ha, rfl⟩
  have hSU : S ⊆ U := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hSinl x hx
    exact hinlU a
  have hScard : S.card = S0.card := by rw [hS, card_map]
  have hsumZ : ∀ f : V ⊕ Fin w → ℤ, ∑ x ∈ U, f x = ∑ a, f (Sum.inl a) := by
    intro f
    rw [hU, sum_map]
    rfl
  -- arithmetic of `w`
  have hw5 : 5 ≤ w := by omega
  have hwu1 : u + 1 ≤ 2 * w := by omega
  have hwu2 : 2 * w ≤ u + 2 := by omega
  -- a vertex of maximum degree
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a0, -, ha0⟩ := exists_mem_eq_sup univ univ_nonempty (degree A.leave)
  have ha0w : w ≤ degree A.leave a0 := by
    have : maxDegree A.leave = degree A.leave a0 := ha0
    omega
  -- step 1: the vertices of large degree are independent
  have hindep : ∀ a b, w ≤ degree A.leave a → w ≤ degree A.leave b → ¬ A.leave.Adj a b := by
    intro a b ha hb hab
    have hdisj : Disjoint (neighborsWithin A.leave univ a) (neighborsWithin A.leave univ b) := by
      rw [disjoint_left]
      intro z hza hzb
      have h1 := (mem_neighborsWithin.mp hza).2
      have h2 := (mem_neighborsWithin.mp hzb).2
      exact (A.maximal_iff_no_triangle.mp hA) ⟨a, b, z, hab, h2, h1.symm⟩
    have h1 := card_union_of_disjoint hdisj
    have h2 := card_le_univ (neighborsWithin A.leave univ a ∪ neighborsWithin A.leave univ b)
    unfold Graph.degree at ha hb
    omega
  -- step 2: `R = U \ S` has between 1 and 5 points
  let R0 : Finset V := univ.filter (fun a => ¬ degree A.leave a ≤ w - 1)
  have hmemR0 : ∀ a, a ∈ R0 ↔ w ≤ degree A.leave a := fun a => by
    simp only [R0, mem_filter, mem_univ, true_and]
    constructor <;> intro h <;> omega
  have hSR : S0.card + R0.card = u := by
    rw [hS0]
    exact (card_filter_add_card_filter_not (s := univ)
      (fun a => degree A.leave a ≤ w - 1)).trans card_univ
  have hRsum : ∑ a ∈ R0, degree A.leave a ≤ edgeCount A.leave := by
    have hx : ∀ a ∈ R0, degree (cross A.leave R0) a = degree A.leave a := by
      intro a ha
      have h1 := within_add_cross A.leave ha
      have h0 : neighborsWithin A.leave R0 a = ∅ := eq_empty_of_forall_notMem fun b hb => by
        obtain ⟨hbR, hab⟩ := mem_neighborsWithin.mp hb
        exact hindep a b ((hmemR0 a).mp ha) ((hmemR0 b).mp hbR) hab
      rw [h0, card_empty, zero_add] at h1
      exact h1
    have hc := cross_count A.leave R0
    have hsplit := edge_split A.leave R0
    rw [← sum_congr rfl hx, ← hc]
    omega
  have hR5 : R0.card ≤ 5 := by
    by_contra h6
    push_neg at h6
    have h1 : R0.card * w ≤ ∑ a ∈ R0, degree A.leave a := by
      have := card_nsmul_le_sum R0 (degree A.leave) w (fun a ha => (hmemR0 a).mp ha)
      simpa using this
    have h2 : 6 * w ≤ R0.card * w := Nat.mul_le_mul_right w h6
    have he' : edgeCount A.leave + 21 ≤ 3 * u := by omega
    omega
  have hR1 : 1 ≤ R0.card := card_pos.mpr ⟨a0, (hmemR0 a0).mpr ha0w⟩
  have hs4 : 4 ≤ S.card := by omega
  have hsu : S.card + 1 ≤ u := by omega
  -- step 3: parity
  have hpar : ∀ a, u % 2 = 0 → 1 ≤ degree A.leave a := by
    intro a h2
    have := A.leave_degree_parity a
    omega
  -- step 5: values at the start
  have hf0 : ∀ a, fv B0.leave U (Sum.inl a) = (w : ℤ) - degree A.leave a := by
    intro a
    have h1 := hdU a
    have h2 := hdX a
    unfold fv
    omega
  have hc2 : (w.choose 2 : ℤ) * 2 = (w : ℤ) * ((w : ℤ) - 1) := by
    have h : w.choose 2 * 2 = w * (w - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self w).two_dvd]
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast [Nat.cast_sub (show 1 ≤ w by omega)] at h'
    linarith
  have hε : (edgeCount (induced B0.leave Uᶜ) : ℤ) + edgeCount A.leave = (w.choose 2 : ℤ) := by
    exact_mod_cast hW
  have hsdeg : (∑ a, (degree A.leave a : ℤ)) = 2 * edgeCount A.leave := by
    exact_mod_cast sum_degree A.leave
  have hcases : (u : ℤ) = 2 * w - 1 ∨ (u : ℤ) = 2 * w - 2 := by omega
  -- the iteration
  have hcap : ∀ x ∈ S, fv B0.leave U x ≤ (u : ℤ) + 1 - w := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hSinl x hx
    rw [hf0]
    have := hpar a
    omega
  have hpos : ∀ x ∈ S, 1 ≤ fv B0.leave U x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hSinl x hx
    rw [hf0]
    have := (hmemS0 a).mp ha
    omega
  have hR : ∀ x ∈ U, x ∉ S → fv B0.leave U x ≤ 0 := by
    intro x hx hxS
    obtain ⟨a, rfl⟩ := hUinl x hx
    rw [hf0]
    have : ¬ degree A.leave a ≤ w - 1 := fun h => hxS ((hinlS a).mpr ((hmemS0 a).mpr h))
    omega
  have hsum : ∑ x ∈ U, fv B0.leave U x =
      (Uᶜ.card : ℤ) * ((u : ℤ) + 1 - w) + 2 * (edgeCount (induced B0.leave Uᶜ) : ℤ) := by
    rw [hsumZ, hUc]
    simp only [hf0]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsdeg]
    rw [← hu_def]
    linarith
  have hA1 : (2 * (Uᶜ.card : ℤ) + 1) * S.card <
      4 * ((Uᶜ.card : ℤ) * ((u : ℤ) + 1 - w) + 2) := by
    rw [hUc]
    have hs1 : (S.card : ℤ) ≤ u - 1 := by omega
    have h2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℤ) ≤ 2 * w + 1)
    rcases hcases with h | h <;> rw [h] at h2 ⊢ <;> nlinarith
  have hA2 : 3 * ((u : ℤ) + 1 - w) + 2 * ((S.card : ℤ) - 3) <
      (Uᶜ.card : ℤ) * ((u : ℤ) + 1 - w) + 2 := by
    rw [hUc]
    have hs1 : (S.card : ℤ) ≤ u - 1 := by omega
    have hw5' : (5 : ℤ) ≤ w := by exact_mod_cast hw5
    rcases hcases with h | h <;> rw [h] at hs1 ⊢
    · nlinarith [mul_pos (by linarith : (0 : ℤ) < w - 3) (by linarith : (0 : ℤ) < w - 4)]
    · nlinarith [sq_nonneg ((w : ℤ) - 4)]
  obtain ⟨B, hI⟩ := iterate (X := V ⊕ Fin w) (U := U) (S := S) (B0 := B0)
    (M := (u : ℤ) + 1 - w) hSU hcap hpos hR hsum hs4 hA1 hA2 _ le_rfl
  -- step 7: the conditions
  refine ⟨B, ?_⟩
  have hBinl : ∀ a b, B.leave.Adj (Sum.inl a) (Sum.inl b) ↔
      A.leave.Adj a b ∧ ¬ (a ∈ S0 ∧ b ∈ S0) := fun a b =>
    (hI.leave_U _ (hinlU a) _ (hinlU b)).trans (hleave a b)
  have hdUB : ∀ a, dU B.leave U (Sum.inl a) + g a = degree A.leave a := fun a => by
    rw [hI.dU_eq _ (hinlU a)]
    exact hdU a
  have hnotS : ∀ a, (Sum.inl a : V ⊕ Fin w) ∉ S → w ≤ degree A.leave a := by
    intro a h
    have : ¬ degree A.leave a ≤ w - 1 := fun h' => h ((hinlS a).mpr ((hmemS0 a).mpr h'))
    omega
  refine
    { hU := hU
      emb := fun t ht => hI.blocks _ (by rw [hU]; exact map_subset_map.mpr (subset_univ t))
        (hemb t ht)
      hS := hSU
      c1 := hhi
      c2 := he
      c3 := by rw [hUc]; omega
      c4 := by omega
      c5 := fun a b => ?_
      c6 := ?_
      c7 := ?_
      c8 := ?_
      c9 := ?_
      c10 := ?_
      c11 := hI.pos
      c12 := ?_
      c13 := ?_ }
  · show B.leave.Adj (Sum.inl a) (Sum.inl b) ↔
      A.leave.Adj a b ∧ ¬ (Sum.inl a ∈ S ∧ Sum.inl b ∈ S)
    rw [hBinl, hinlS, hinlS]
  · intro x hx y hy hxS hyS hxy
    obtain ⟨a, rfl⟩ := hUinl x hx
    obtain ⟨b, rfl⟩ := hUinl y hy
    exact hindep a b (hnotS a hxS) (hnotS b hyS) ((hBinl a b).mp hxy).1
  · have h0 : edgeCount (induced B.leave Uᶜ) = 0 := by
      have := hI.inducedW
      omega
    intro x hx y hy
    exact induced_zero_iff.mp h0 x (mem_compl.mpr hx) y (mem_compl.mpr hy)
  · intro x hx hxS
    obtain ⟨a, rfl⟩ := hUinl x hx
    rw [hI.dX_out _ hx hxS, hUc]
    have h1 := hdX a
    rw [hg a (hnotS a hxS)] at h1
    omega
  · rw [← sum_dX, ← sum_dU, hUc]
    have h1 : (∑ x ∈ U, (dX B.leave U x : ℤ)) + 2 * (edgeCount (induced B0.leave Uᶜ) : ℤ) =
        ∑ x ∈ U, (dX B0.leave U x : ℤ) := by exact_mod_cast hI.sum
    have h2 : ∑ x ∈ U, fv B0.leave U x =
        ∑ x ∈ U, (dX B0.leave U x : ℤ) - ∑ x ∈ U, (dU B0.leave U x : ℤ) := by
      simp only [fv, sum_sub_distrib]
    have h3 : ∑ x ∈ U, (dU B.leave U x : ℤ) = ∑ x ∈ U, (dU B0.leave U x : ℤ) :=
      sum_congr rfl fun x hx => by rw [hI.dU_eq x hx]
    rw [hUc] at hsum
    have h4 : ((∑ x ∈ U, dX B.leave U x : ℕ) : ℤ) =
        ((w * (u + 1 - w) + ∑ x ∈ U, dU B.leave U x : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show w ≤ u + 1 by omega)]
      linarith
    exact_mod_cast h4
  · intro x hx
    have := hI.fv_le (hSU hx)
    have := hcap x hx
    rw [hUc]
    linarith
  · rw [hUc, ← hu_def]
    rcases hI.sat with h | h
    · omega
    · -- `N₀ ≤ w + ε`
      have hN0 : (S.filter (fun x => fv B0.leave U x = (u : ℤ) + 1 - w)).card ≤
          w + edgeCount (induced B0.leave Uᶜ) := by
        rcases hcases with hodd | heven
        · -- odd `u`: the saturated points have leave degree 0
          let Z : Finset V := univ.filter (fun a => degree A.leave a = 0)
          have hZ : S.filter (fun x => fv B0.leave U x = (u : ℤ) + 1 - w) ⊆
              Z.map Function.Embedding.inl := by
            intro x hx
            obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
            obtain ⟨a, -, rfl⟩ := hSinl x hxS
            rw [hf0] at hxM
            refine mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            omega
          have hZd : Disjoint Z (neighborsWithin A.leave univ a0) := by
            rw [disjoint_left]
            intro b hbZ hbN
            have hb0 := (mem_filter.mp hbZ).2
            have hadj := (mem_neighborsWithin.mp hbN).2
            have : 0 < degree A.leave b :=
              card_pos.mpr ⟨a0, mem_neighborsWithin.mpr ⟨mem_univ _, hadj.symm⟩⟩
            omega
          have h1 := card_union_of_disjoint hZd
          have h2 := card_le_univ (Z ∪ neighborsWithin A.leave univ a0)
          have h3 := card_le_card hZ
          rw [card_map] at h3
          unfold Graph.degree at ha0w
          omega
        · -- even `u`: `ε` is large
          have h1 := card_le_card
            (filter_subset (fun x => fv B0.leave U x = (u : ℤ) + 1 - w) S)
          have he' : (edgeCount A.leave : ℤ) ≤ 3 * u - 21 := by
            have : edgeCount A.leave + 21 ≤ 3 * u := by omega
            omega
          have hsu' : (S.card : ℤ) + 1 ≤ u := by exact_mod_cast hsu
          have key : (S.card : ℤ) ≤ w + edgeCount (induced B0.leave Uᶜ) := by
            nlinarith [sq_nonneg (2 * (w : ℤ) - 15)]
          have : S.card ≤ w + edgeCount (induced B0.leave Uᶜ) := by exact_mod_cast key
          omega
      omega
  · intro x hx hxS
    obtain ⟨a, rfl⟩ := hUinl x hx
    rw [hUc]
    have h1 := hdUB a
    rw [hg a (hnotS a hxS)] at h1
    have := hnotS a hxS
    omega

end Core

end SG

open SG

/-- **Lemma 6.5** (Bryant–Horsley 2009). Let `(U, A)` be a maximal PSTS of order `u ≥ 9`,
`u ≡ 0, 1 (mod 3)`, whose leave `L` has `⌈(u+1)/2⌉ ≤ Δ(L) ≤ u - 3` and `ε(L) ≤ 3u - 21`. Then
`(U, A)` has an `S`-good embedding in a PSTS of order `u + w`, `w = ⌈(u+1)/2⌉ = (u+2)/2`,
`S = {x : deg_L(x) ≤ w - 1}`. Points: `V ⊕ Fin w`, `U = AHM.Ucol V w` (the left summand). -/
theorem lemma_6_5 {V : Type u} [Fintype V] [DecidableEq V] (A : PSTS V) (hA : A.Maximal)
    (hu : 9 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1)
    (hlo : (Fintype.card V + 2) / 2 ≤ maxDegree A.leave)
    (hhi : maxDegree A.leave ≤ Fintype.card V - 3)
    (he : edgeCount A.leave ≤ 3 * Fintype.card V - 21) :
    ∃ B : PSTS (V ⊕ Fin ((Fintype.card V + 2) / 2)),
      SGood A Function.Embedding.inl (AHM.Ucol V ((Fintype.card V + 2) / 2)) B
        ((univ.filter (fun a => degree A.leave a ≤ (Fintype.card V + 2) / 2 - 1)).map
          Function.Embedding.inl) := by
  classical
  generalize hw : (Fintype.card V + 2) / 2 = w at hlo ⊢
  have hw5 : 5 ≤ w := by omega
  -- the PSTS `B*` of order `w` with `ε(L)/3` triples
  have h3 : 3 ∣ edgeCount A.leave := by
    have h1 := A.leave_edge_add
    have h2 := choose_two_dvd hmod
    omega
  obtain ⟨P, hP⟩ := capacity (w := w) (t := edgeCount A.leave / 3) hw5 (by omega)
  -- Vizing on `L(S)`
  let S0 : Finset V := univ.filter (fun a => degree A.leave a ≤ w - 1)
  let LS := restrict A.leave S0
  have hLS : ∀ a b, LS.Adj a b → A.leave.Adj a b := fun a b h => h.1
  have hLSdeg : ∀ v, degree LS v ≤ w - 1 := by
    intro v
    by_cases hv : v ∈ S0
    · have hsub : neighborsWithin LS univ v ⊆ neighborsWithin A.leave univ v := fun b hb =>
        mem_neighborsWithin.mpr ⟨mem_univ _, (mem_neighborsWithin.mp hb).2.1⟩
      have h1 := card_le_card hsub
      have h2 : degree A.leave v ≤ w - 1 := (mem_filter.mp hv).2
      unfold Graph.degree at h2 ⊢
      omega
    · have h0 : neighborsWithin LS univ v = ∅ := eq_empty_of_forall_notMem fun b hb =>
        hv (mem_neighborsWithin.mp hb).2.2.1
      unfold Graph.degree
      rw [h0, card_empty]
      exact Nat.zero_le _
  have hmax : LS.maxDegree < w := by
    have : LS.maxDegree ≤ w - 1 := by
      apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro v
      have h2 : LS.degree v = degree LS v := by
        unfold Graph.degree SimpleGraph.degree
        congr 1
        ext b
        simp [mem_neighborsWithin]
      rw [h2]
      exact hLSdeg v
    omega
  obtain ⟨κ⟩ := Colouring.vizing_aux LS w hmax
  -- apply the core with `B₀ = A ∪ B* ∪ {coloured edges of L(S)}`
  have hW := i0_W A LS κ P hLS
  refine core A hA w hu hw hlo hhi he (i0 A LS κ P hLS) (degree LS) (AHM.Ucol V w) _ S0
    Ucol_eq Ucol_compl_card rfl rfl (fun t ht => i0_emb A LS κ P hLS ht) ?_
    (i0_dU A LS κ P hLS) (i0_dX A LS κ P hLS) ?_ (by omega)
  · intro a b
    rw [i0_leave_inl]
    show (A.leave.Adj a b ∧ ¬ (A.leave.Adj a b ∧ a ∈ S0 ∧ b ∈ S0)) ↔ _
    tauto
  · intro a ha
    have h0 : neighborsWithin LS univ a = ∅ := eq_empty_of_forall_notMem fun b hb => by
      have := (mem_filter.mp (mem_neighborsWithin.mp hb).2.2.1).2
      omega
    unfold Graph.degree
    rw [h0, card_empty]

end BryantHorsley
