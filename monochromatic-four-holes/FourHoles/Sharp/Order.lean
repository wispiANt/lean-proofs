module
public import FourHoles.Sharp.Observer
public import FourHoles.Sharp.Drawing
import Mathlib.Data.Finset.Sort
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point}

theorem enumerate (S : Finset Point) (f : Point → ℝ) (inj : Set.InjOn f S) :
    ∃ p : Nat → Point, (∀ q, q ∈ S ↔ ∃ i < S.card, p i = q) ∧
      ∀ i j, i < j → j < S.card → f (p i) < f (p j) := by
  let T := S.image f
  have size : T.card = S.card := Finset.card_image_of_injOn inj
  let u := T.orderEmbOfFin size
  have lift : ∀ i : Fin S.card, ∃ x ∈ S, f x = u i :=
    fun i => Finset.mem_image.mp (T.orderEmbOfFin_mem size i)
  choose g mem eq using lift
  let p := fun i => if h : i < S.card then g ⟨i,h⟩ else (0 : Point)
  have val : ∀ i (h : i < S.card), p i = g ⟨i,h⟩ := fun i h => dif_pos h
  refine ⟨p,?_,?_⟩
  · intro q
    constructor
    · intro hq
      have hit : f q ∈ Set.range u := by
        rw [show Set.range u = ↑T from T.range_orderEmbOfFin size]
        exact Finset.mem_image_of_mem _ hq
      obtain ⟨i,hi⟩ := hit
      exact ⟨i,i.2,(val _ i.2).trans (inj (mem i) hq ((eq i).trans hi))⟩
    · rintro ⟨i,hi,rfl⟩
      rw [val _ hi]
      exact mem _
  · intro i j a b
    rw [val _ (a.trans b),val _ b,eq,eq]
    exact u.strictMono (show (⟨i,a.trans b⟩ : Fin S.card) < ⟨j,b⟩ from a)

theorem chooseObserver (m : Misses B A) (ha : A.Nonempty) (hb : 2 ≤ B.card) :
    ∃ z ∈ B, ∃ v ∈ B, z ≠ v ∧ (A : Set Point) ⊆ (obs z v).domain := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨v,hv,ne⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) z
  have h := m z hz v hv ne.symm x (subset_convexHull ℝ (A : Set Point) hx)
  rcases lt_or_gt_of_ne h with neg|pos
  · refine ⟨v,hv,z,hz,ne,fun y hy => (sideIff m hv hz ne hx hy).mp ?_⟩
    unfold Turn
    rw [reverseArea,neg_pos]
    exact neg
  exact ⟨z,hz,v,hv,ne.symm,fun y hy => (sideIff m hz hv ne.symm hx hy).mp pos⟩

variable {z v : Point}
theorem horizontalInj (m : Misses A B) (hz : z ∈ B) (ne : z ≠ v)
    (sub : (A : Set Point) ⊆ (obs z v).domain) :
    Set.InjOn (fun p => (obs z v).map p 0) A := by
  intro p hp q hq eq
  by_contra neq
  have h := m p hp q hq neq z (subset_convexHull ℝ (B : Set Point) hz)
  rcases lt_or_gt_of_ne h with a|a
  · exact ((obs.sorted ne (sub hp) (sub hq)).mpr a).ne eq
  exact ((obs.sorted ne (sub hq) (sub hp)).mpr (by rw [reverseArea,neg_lt_zero]; exact a)).ne eq.symm

theorem project (m : Misses (R ∪ B) A) (hz : z ∈ A) (ne : z ≠ v)
    (sub : (↑(R ∪ B : Finset Point) : Set Point) ⊆ (obs z v).domain)
    (dis : Disjoint R B) (gp : GeneralPosition (R ∪ B)) (avoid : ¬HasHole R B) :
    ∃ d : Drawing (R ∪ B).card, d.R = R.image (obs z v).map ∧ d.B = B.image (obs z v).map ∧
      ∃ p : Nat → Point, (∀ q, q ∈ R ∪ B ↔ ∃ i < (R ∪ B).card, p i = q) ∧
        ∀ i, d.p i = (obs z v).map (p i) := by
  let c := obs z v
  have inj := (obs.injective ne).mono sub
  obtain ⟨p,cov,ord⟩ := enumerate _ _ (horizontalInj m hz ne sub)
  have ng : GeneralPosition ((R ∪ B).image c.map) := by
    apply c.mapGP inj _ gp
    intro a ha b hb q hq nz
    rw [obs.determinant (sub ha) (sub hb) (sub hq)]
    exact div_ne_zero (mul_ne_zero (obs.positive ne).ne' nz)
      (mul_ne_zero (mul_ne_zero (ne_of_gt (sub ha)) (ne_of_gt (sub hb))) (ne_of_gt (sub hq)))
  rw [Finset.image_union] at ng
  have cover : ∀ q, q ∈ R.image c.map ∪ B.image c.map ↔ ∃ i < (R ∪ B).card, c.map (p i) = q := by
    intro q
    rw [← Finset.image_union,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (cov _).mp ha
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,(cov _).mpr ⟨i,hi,rfl⟩,rfl⟩
  exact ⟨⟨fun i => c.map (p i),_,_,c.mapDisjoint inj dis,cover,fun a b => ord _ _ a b,
    ng,c.mapAvoid sub inj avoid⟩,rfl,rfl,p,cov,fun _ => rfl⟩
end FourHoles.CornerGeometry
