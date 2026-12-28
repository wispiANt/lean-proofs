module

public import Joined.WindowHomogeneous.Geometry
public import Joined.WindowMerge.AggregateSlotLaw
public import Joined.WindowMerge.BlockProjection

@[expose] public section

/-! The two groups of a merge as unions of rows: the input `W(0,0) = (⟨u,Z⟩,⟨w,Z⟩)` of 15.2 and
15.3, with `Z` the scores of `a+b` disjoint rows. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The positions of a merge. -/
abbrev MergePos (N d a b : ℕ) := ReservoirMergePositions (pairsOf d a) (pairsOf d b)
  (InRest d a) (InRest d b) (Fin 0) (Fin 0) (FarRest N d a b)

variable {N d a b : ℕ}

theorem Geo.pos_order (g : Geo N d a b) : Nonempty (MergePos N d a b ≃ Fin N) := by
  haveI := g.order
  exact ⟨reservoirMergeReindex.trans (Classical.choice (inferInstance :
    Nonempty (SeparatePoolOrder (pairsOf d a) (pairsOf d b) (InRest d a) (InRest d b) (Fin 0)
      (Fin 0) (FarRest N d a b) (Fin N))))⟩

theorem in_card (d n : ℕ) : Fintype.card (Fin n × Fin d) =
    Fintype.card (Fin (pairsOf d n) ⊕ InRest d n) := by
  have := pairsOf_mul d n
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]; omega

/-- Position `j` of row `i`. -/
def rowPos (N d a b : ℕ) (i : Fin (a+b)) (j : Fin d) : MergePos N d a b :=
  Fin.addCases (motive := fun _ => MergePos N d a b)
    (fun i => .inl (Fintype.equivOfCardEq (in_card d a) (i,j)))
    (fun i => .inr (.inl (Fintype.equivOfCardEq (in_card d b) (i,j)))) i

theorem rowPos_left (i : Fin a) (j : Fin d) : rowPos N d a b (Fin.castAdd b i) j =
    .inl (Fintype.equivOfCardEq (in_card d a) (i,j)) := by simp [rowPos]

theorem rowPos_right (i : Fin b) (j : Fin d) : rowPos N d a b (Fin.natAdd a i) j =
    .inr (.inl (Fintype.equivOfCardEq (in_card d b) (i,j))) := by simp [rowPos]

theorem rowPos_inj {i i' : Fin (a+b)} {j j' : Fin d}
    (h : rowPos N d a b i j = rowPos N d a b i' j') : i = i' ∧ j = j' := by
  induction i using Fin.addCases with
  | left i =>
    induction i' using Fin.addCases with
    | left i' =>
      rw [rowPos_left,rowPos_left] at h
      have := (Fintype.equivOfCardEq (in_card d a)).injective (Sum.inl_injective h)
      simp only [Prod.mk.injEq] at this
      exact ⟨by rw [this.1],this.2⟩
    | right i' => rw [rowPos_left,rowPos_right] at h; cases h
  | right i =>
    induction i' using Fin.addCases with
    | left i' => rw [rowPos_left,rowPos_right] at h; cases h
    | right i' =>
      rw [rowPos_right,rowPos_right] at h
      have := (Fintype.equivOfCardEq (in_card d b)).injective
        (Sum.inl_injective (Sum.inr_injective h))
      simp only [Prod.mk.injEq] at this
      exact ⟨by rw [this.1],this.2⟩

def mergeRows (e : MergePos N d a b ≃ Fin N) (i : Fin (a+b)) : Window.Row N :=
  univ.image fun j => e (rowPos N d a b i j)

theorem mergeRows_mem (e : MergePos N d a b ≃ Fin N) :
    mergeRows e ∈ Window.disjointRows N d (a+b) := by
  unfold Window.disjointRows
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_,fun i j hij => ?_⟩
  · refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    unfold mergeRows
    rw [card_image_of_injective _ fun j j' h => (rowPos_inj (e.injective h)).2,card_univ,
      Fintype.card_fin]
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨k,-,rfl⟩ := mem_image.mp hx
    obtain ⟨l,-,hl⟩ := mem_image.mp hy
    exact hij (rowPos_inj (e.injective hl)).1.symm

def leftRows (a b : ℕ) : Finset (Fin (a+b)) := univ.image (Fin.castAdd b)
def rightRows (a b : ℕ) : Finset (Fin (a+b)) := univ.image (Fin.natAdd a)

theorem mem_left {e : MergePos N d a b ≃ Fin N} {p : MergePos N d a b} :
    e p ∈ (leftRows a b).biUnion (mergeRows e) ↔ ∃ x, p = .inl x := by
  simp only [leftRows,mem_biUnion,mem_image,mem_univ,true_and,mergeRows,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,rfl⟩
    exact ⟨_,rowPos_left i j⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fintype.equivOfCardEq (in_card d a)).surjective x
    exact ⟨_,⟨i,rfl⟩,j,rowPos_left i j⟩

theorem mem_right {e : MergePos N d a b ≃ Fin N} {p : MergePos N d a b} :
    e p ∈ (rightRows a b).biUnion (mergeRows e) ↔ ∃ x, p = .inr (.inl x) := by
  simp only [rightRows,mem_biUnion,mem_image,mem_univ,true_and,mergeRows,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,rfl⟩
    exact ⟨_,rowPos_right i j⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fintype.equivOfCardEq (in_card d b)).surjective x
    exact ⟨_,⟨i,rfl⟩,j,rowPos_right i j⟩

theorem left_sum (e : MergePos N d a b ≃ Fin N) (f : MergePos N d a b → ℝ) :
    ∑ j ∈ (leftRows a b).biUnion (mergeRows e), f (e.symm j) =
      ∑ x : Fin (pairsOf d a) ⊕ InRest d a, f (.inl x) := by
  symm
  refine sum_bij (fun x _ => e (.inl x)) (fun x _ => mem_left.mpr ⟨x,rfl⟩)
    (fun x _ y _ h => Sum.inl_injective (e.injective h)) (fun j hj => ?_) (fun x _ => by simp)
  obtain ⟨p,rfl⟩ := e.surjective j
  obtain ⟨x,rfl⟩ := mem_left.mp hj
  exact ⟨x,mem_univ _,rfl⟩

theorem right_sum (e : MergePos N d a b ≃ Fin N) (f : MergePos N d a b → ℝ) :
    ∑ j ∈ (rightRows a b).biUnion (mergeRows e), f (e.symm j) =
      ∑ x : Fin (pairsOf d b) ⊕ InRest d b, f (.inr (.inl x)) := by
  symm
  refine sum_bij (fun x _ => e (.inr (.inl x))) (fun x _ => mem_right.mpr ⟨x,rfl⟩)
    (fun x _ y _ h => Sum.inl_injective (Sum.inr_injective (e.injective h))) (fun j hj => ?_)
    (fun x _ => by simp)
  obtain ⟨p,rfl⟩ := e.surjective j
  obtain ⟨x,rfl⟩ := mem_right.mp hj
  exact ⟨x,mem_univ _,rfl⟩

/-- The vectors `u` and `w`. -/
def blockVec (B : Finset (Fin (a+b))) : EuclideanSpace ℝ (Fin (a+b)) :=
  WithLp.toLp 2 fun i => if i ∈ B then (1:ℝ) else 0

theorem blocks_disjoint : Disjoint (leftRows a b) (rightRows a b) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,-,rfl⟩ := mem_image.mp hx
  obtain ⟨j,-,h⟩ := mem_image.mp hy
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at this
  omega

theorem blockVec_norm (B : Finset (Fin (a+b))) : ‖blockVec B‖^2 = B.card := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [blockVec,apply_ite,ite_pow]

theorem left_card : (leftRows a b).card = a := by
  unfold leftRows
  rw [card_image_of_injective _ (Fin.castAdd_injective a b),card_univ,Fintype.card_fin]

theorem right_card : (rightRows a b).card = b := by
  unfold rightRows
  rw [card_image_of_injective _ (Fin.natAdd_injective b a),card_univ,Fintype.card_fin]

theorem blockVec_inner {B B' : Finset (Fin (a+b))} (h : Disjoint B B') :
    inner ℝ (blockVec B) (blockVec B') = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [blockVec,dotProduct]
  refine sum_eq_zero fun i _ => ?_
  by_cases h₁ : i ∈ B
  · simp [h₁,disjoint_left.mp h h₁]
  · simp [h₁]

end
end WindowHomogeneous
