module

public import EF.Shift
public import EF.Reduction
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

open Finset
namespace EF
variable {n r t u : ℕ}
def liftSet (A : PointSet n) := A.map Fin.castSuccEmb
def withLast (A : PointSet n) := insert (Fin.last n) (liftSet A)
def absent (F : Family (n+1)) : Family n := univ.filter fun A => liftSet A ∈ F
def present (F : Family (n+1)) : Family n := univ.filter fun A => withLast A ∈ F

variable {A B : PointSet n} {F : Family (n+1)}

@[simp] theorem last_out (A : PointSet n) : Fin.last n ∉ liftSet A := by
  simp [liftSet,Fin.castSucc_ne_last]

@[simp] theorem cast_in {x : Fin n} : x.castSucc ∈ liftSet A ↔ x ∈ A :=
  mem_map' (f := Fin.castSuccEmb)

@[simp] theorem mem_absent : A ∈ absent F ↔ liftSet A ∈ F := by simp [absent]
@[simp] theorem mem_present : A ∈ present F ↔ withLast A ∈ F := by simp [present]

theorem lift_inj : Function.Injective (liftSet (n := n)) := by
  intro A B he
  ext x
  rw [← cast_in,he,cast_in]

theorem withLast_inj : Function.Injective (withLast (n := n)) := by
  intro A B he
  apply lift_inj
  simpa [withLast,erase_insert (last_out _)] using congrArg (fun S => S.erase (Fin.last n)) he

theorem split_set (X : PointSet (n+1)) :
    ∃ A : PointSet n, X = liftSet A ∨ X = withLast A := by
  let A := univ.filter fun x : Fin n => x.castSucc ∈ X
  have he : X.erase (Fin.last n) = liftSet A := by
    ext x
    by_cases hx : x = Fin.last n
    · subst x; simp
    obtain ⟨y,rfl⟩ := Fin.eq_castSucc_of_ne_last hx
    simp [A,hx]
  refine ⟨A,?_⟩
  by_cases hx : Fin.last n ∈ X
  · right; rw [withLast,← he,insert_erase hx]
  left; rwa [erase_eq_of_notMem hx] at he

theorem split_family (F : Family (n+1)) :
    F = (absent F).image liftSet ∪ (present F).image withLast := by
  ext X
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro hx
    obtain ⟨A,rfl|rfl⟩ := split_set X
    · exact Or.inl ⟨A,mem_absent.mpr hx,rfl⟩
    exact Or.inr ⟨A,mem_present.mpr hx,rfl⟩
  · rintro (⟨A,ha,rfl⟩|⟨A,ha,rfl⟩)
    · exact mem_absent.mp ha
    exact mem_present.mp ha

theorem section_weight {R : Type} [CommSemiring R] (w : R) (F : Family (n+1)) :
    weight w F = weight w (absent F) + w * weight w (present F) := by
  have dis : Disjoint ((absent F).image liftSet) ((present F).image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last n ∈ withLast B from mem_insert_self _ _))
  unfold weight
  conv_lhs => rw [split_family F]
  rw [sum_union dis,sum_image lift_inj.injOn,sum_image withLast_inj.injOn,mul_sum]
  simp [withLast,card_insert_of_notMem (last_out _),pow_succ',show ∀ A : PointSet n,
    (liftSet A).card = A.card from fun A => card_map _]

theorem section_card (F : Family (n+1)) : F.card = (absent F).card + (present F).card := by
  simpa using section_weight (1 : ℕ) F

theorem Downward.nested (hd : Downward F) : present F ⊆ absent F :=
  fun _ ha => mem_absent.mpr (hd _ (mem_present.mp ha) _ (subset_insert _ _))

theorem Downward.absent (hd : Downward F) : Downward (EF.absent F) :=
  fun _ ha _ hb => mem_absent.mpr (hd _ (mem_absent.mp ha) _ (map_subset_map.mpr hb))

theorem Downward.present (hd : Downward F) : Downward (EF.present F) :=
  fun _ ha _ hb => mem_present.mpr (hd _ (mem_present.mp ha) _
    (insert_subset_insert _ (map_subset_map.mpr hb)))

theorem UnionBound.sections {G : Fin r → Family (n+1)} (h : UnionBound (u+1) G)
    (j : Fin r) : UnionBound u (fun i => if i = j then present (G i) else absent (G i)) := by
  intro X hx
  let Y := fun i => if i = j then withLast (X i) else liftSet (X i)
  have hy (i) : Y i ∈ G i := by
    specialize hx i
    by_cases e : i = j <;> simp [Y,e] at hx ⊢ <;> exact hx
  have sub : withLast (univ.biUnion X) ⊆ univ.biUnion Y := by
    intro x he
    rcases mem_insert.mp he with rfl | hx'
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [Y,withLast]⟩
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx'
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    unfold Y
    split
    · exact mem_insert_of_mem (mem_map.mpr ⟨z,hzi,rfl⟩)
    exact mem_map.mpr ⟨z,hzi,rfl⟩
  have hh := (card_le_card sub).trans (h Y hy)
  rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map] at hh
  omega

theorem score_lift (r n t l : ℕ) (_ht : t ≤ n) (_hl : l ≤ n-t) :
    score (1 : ℕ) r (n+1) t (l+1) = 2^r * score (1 : ℕ) r n t l := by
  unfold score
  rw [show n+1-t-(l+1) = n-t-l by omega,show n+1-(l+1) = n-l by omega,
    Nat.mul_add,Nat.mul_one,Nat.add_comm (r*l),pow_add]
  simp only [mul_assoc]

theorem M_lift (r : ℕ) (ht : t ≤ n) : 2^r * M r n t ≤ M r (n+1) t := by
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup (range (n-t+1)) ⟨0,by simp⟩ (score (1 : ℕ) r n t)
  rw [mem_range] at hl
  rw [M,he,← score_lift r n t l ht (by omega)]
  exact le_sup (f := score (1 : ℕ) r (n+1) t) (mem_range.mpr (by omega))

theorem lift_cover (C : PointSet n) (a : ℕ) (he : present F = absent F)
    (h : absent F ⊆ ball C a) : F ⊆ ball (liftSet C) a := by
  intro X hx
  obtain ⟨A,rfl|rfl⟩ := split_set X
  · rw [mem_ball,liftSet,liftSet,← map_inter,card_map]
    exact mem_ball.mp (h (mem_absent.mpr hx))
  · have ha := mem_present.mpr hx
    rw [he] at ha
    have eq : withLast A ∩ liftSet C = liftSet A ∩ liftSet C := by
      ext x
      by_cases hx : x = Fin.last n
      · subst x; simp
      simp [withLast]
    rw [mem_ball,eq,liftSet,liftSet,← map_inter,card_map]
    exact mem_ball.mp (h ha)
end EF
