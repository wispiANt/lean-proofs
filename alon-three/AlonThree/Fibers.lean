module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Prod
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Three-color fibers

A full fiber consists of the three sites over a base vertex. If every nonempty
induced subgraph of the base graph has independence ratio strictly above a
third, every maximum independent set in the product is a union of full fibers.
-/

namespace AlonThree

variable {V : Type*}

/-- Adjacent base vertices conflict only across different colors. -/
def fiberGraph (G : SimpleGraph V) : SimpleGraph (V × Fin 3) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Take all three sites over each member of a set. -/
def fullLift (I : Finset V) : Finset (V × Fin 3) :=
  I ×ˢ (Finset.univ : Finset (Fin 3))

@[simp] theorem mem_fullLift {I : Finset V} {p : V × Fin 3} :
    p ∈ fullLift I ↔ p.1 ∈ I := by
  simp [fullLift]

@[simp] theorem card_fullLift (I : Finset V) : (fullLift I).card = I.card * 3 := by
  simp [fullLift]

variable {G : SimpleGraph V}

theorem fiberGraph_proper {x y : V × Fin 3} (h : (fiberGraph G).Adj x y) :
    x.2 ≠ y.2 := h.2

/-- Each color class has one site per vertex of the base graph. -/
theorem fiberGraph_color_card [Fintype V] (c : Fin 3) :
    ((Finset.univ : Finset (V × Fin 3)).filter fun p => p.2 = c).card = Fintype.card V := by
  have e : ((Finset.univ : Finset (V × Fin 3)).filter fun p => p.2 = c) =
      (Finset.univ : Finset V) ×ˢ {c} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [e, Finset.card_product, Finset.card_singleton, Nat.mul_one, Finset.card_univ]

theorem fullLift_indep {I : Finset V} (hI : G.IsIndepSet I) :
    (fiberGraph G).IsIndepSet (fullLift I) := by
  intro x hx y hy _ h
  exact hI (mem_fullLift.mp hx) (mem_fullLift.mp hy) h.1.ne h.1

/-- Strict local density of independent sets in the base graph. -/
def ThirdDense (G : SimpleGraph V) : Prop :=
  ∀ U : Finset V, U.Nonempty →
    ∃ W : Finset V, W ⊆ U ∧ G.IsIndepSet W ∧ U.card < W.card * 3

/-- Averaging over a family of independent sets. Each vertex must belong to
strictly more than one third of them. The members may repeat. -/
theorem thirdDense_of_cover [DecidableEq V] {ι : Type*} (t : Finset ι)
    (B : ι → Finset V) (hB : ∀ i ∈ t, G.IsIndepSet (B i))
    (hcov : ∀ x : V, t.card < (t.filter fun i => x ∈ B i).card * 3) :
    ThirdDense G := by
  intro U hU
  let r : V → ι → Prop := fun x i => x ∈ B i
  let : ∀ x i, Decidable (r x i) := fun x i => inferInstanceAs (Decidable (x ∈ B i))
  by_contra h
  have upper (i : ι) (hi : i ∈ t) : (U.bipartiteBelow r i).card * 3 ≤ U.card := by
    apply le_of_not_gt
    intro hbig
    refine h ⟨U.bipartiteBelow r i, Finset.filter_subset _ _, ?_, hbig⟩
    intro x hx y hy hxy
    exact hB i hi (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have impossible : U.card * t.card < U.card * t.card := calc
    U.card * t.card = ∑ _x ∈ U, t.card := by rw [Finset.sum_const, smul_eq_mul]
    _ < ∑ x ∈ U, (t.bipartiteAbove r x).card * 3 :=
      Finset.sum_lt_sum_of_nonempty hU fun x _ => hcov x
    _ = ∑ i ∈ t, (U.bipartiteBelow r i).card * 3 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ ∑ _i ∈ t, U.card := Finset.sum_le_sum upper
    _ = U.card * t.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  exact (Nat.lt_irrefl _) impossible

/-- A symmetric family of translations preserving adjacency transports one
dense independent set to a family satisfying the averaging hypothesis. -/
theorem thirdDense_of_translations [Fintype V] (e : V → V ≃ V)
    (hsym : ∀ x y, e x y = e y x)
    (hadj : ∀ i x y, G.Adj x y → G.Adj (e i x) (e i y))
    {A : Finset V} (hA : G.IsIndepSet A) (hsize : Fintype.card V < A.card * 3) :
    ThirdDense G := by
  classical
  let B := fun i => A.map (e i).symm.toEmbedding
  have mem (i x : V) : x ∈ B i ↔ e i x ∈ A := by
    change x ∈ A.map (e i).symm.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun hx => ⟨e i x, hx, (e i).symm_apply_apply x⟩
  apply thirdDense_of_cover Finset.univ B
  · intro i _ x hx y hy hne hxy
    exact hA ((mem i x).mp hx) ((mem i y).mp hy)
      (fun he => hne ((e i).injective he)) (hadj i x y hxy)
  · intro x
    have eq : (Finset.univ.filter fun i => x ∈ B i) = B x := by
      ext i
      rw [Finset.mem_filter, mem, mem, hsym i x, and_iff_right (Finset.mem_univ i)]
    rw [eq, Finset.card_univ, Finset.card_map]
    exact hsize

variable [Finite V] {S : Finset (V × Fin 3)}

/-- At the target cardinality there cannot be even one singly occupied fiber. -/
theorem fiberGraph_rigid (hd : ThirdDense G) (hS : (fiberGraph G).IsIndepSet S)
    (hsize : G.indepNum * 3 ≤ S.card) :
    ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ S = fullLift I := by
  classical
  let P := S.image Prod.fst
  let I := P.filter fun x => ∃ c d : Fin 3, (x,c) ∈ S ∧ (x,d) ∈ S ∧ c ≠ d
  have sub : I ⊆ P := Finset.filter_subset _ _
  -- A base vertex used in two colors has no neighbor in the projection.
  have sep : ∀ x ∈ I, ∀ y ∈ P, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨c, d, hc, hd', hcd⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨⟨z, e⟩, hz, rfl⟩ := Finset.mem_image.mp hy
    have same : ∀ a : Fin 3, (x, a) ∈ S → a = e := by
      intro a ha
      by_contra hne
      exact hS ha hz (fun h => hne (congrArg Prod.snd h)) ⟨hxy, hne⟩
    exact hcd ((same c hc).trans (same d hd').symm)
  have hI : G.IsIndepSet I := by
    intro x hx y hy _
    exact sep x hx y (sub hy)
  let T := S.filter fun p => p.1 ∉ I
  let U := T.image Prod.fst
  have singles : U.card = T.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨x, c⟩ hx ⟨y, d⟩ hy hxy
    change x = y at hxy
    subst y
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    by_cases e : c = d
    · rw [e]
    · exact (hx'.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(x,c), hx'.1, rfl⟩, c, d, hx'.1, hy'.1, e⟩)).elim
  have cover : S ⊆ fullLift I ∪ T := by
    intro p hp
    by_cases h : p.1 ∈ I
    · exact Finset.mem_union_left _ (mem_fullLift.mpr h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have count : S.card ≤ I.card * 3 + U.card := by
    rw [singles, ← card_fullLift]
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have empty : ¬ U.Nonempty := by
    intro hU
    obtain ⟨W, hW, hInd, hlarge⟩ := hd U hU
    have info : ∀ y ∈ W, y ∈ P ∧ y ∉ I := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hW hy)
      obtain ⟨h, hi⟩ := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_image.mpr ⟨p, h, rfl⟩, hi⟩
    have together : G.IsIndepSet (↑(I ∪ W : Finset V)) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact hI hx hy hne
      · exact sep x hx y (info y hy).1
      · exact fun e => sep y hy x (info x hx).1 e.symm
      · exact hInd hx hy hne
    have dis : Disjoint I W := Finset.disjoint_left.mpr fun y hy hw => (info y hw).2 hy
    have bound := together.card_le_indepNum
    rw [Finset.card_union_of_disjoint dis] at bound
    omega
  have covered : S ⊆ fullLift I := by
    intro p hp
    rcases Finset.mem_union.mp (cover hp) with h | h
    · exact h
    · exact (empty ⟨p.1, Finset.mem_image.mpr ⟨p, h, rfl⟩⟩).elim
  have le := hI.card_le_indepNum
  have eq := Finset.eq_of_subset_of_card_le covered (by rw [card_fullLift]; omega)
  have size := congrArg Finset.card eq
  rw [card_fullLift] at size
  exact ⟨I, ⟨hI, by omega⟩, eq⟩

theorem fiberGraph_indepNum (hd : ThirdDense G) :
    (fiberGraph G).indepNum = G.indepNum * 3 := by
  obtain ⟨I, hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have lower := (fullLift_indep hI.isIndepSet).card_le_indepNum
  rw [card_fullLift, hI.card_eq] at lower
  obtain ⟨S, hS⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := fiberGraph G)
  obtain ⟨J, hJ, e⟩ := fiberGraph_rigid hd hS.isIndepSet (by rw [hS.card_eq]; exact lower)
  rw [← hS.card_eq, e, card_fullLift, hJ.card_eq]

end AlonThree
