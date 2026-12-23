module
public import FourHoles.Sharp.Facing
public import FourHoles.Sharp.Initial
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical

structure Outlook (A R : Finset Point) (z : Point) where
  v : Point
  ne : z ≠ v
  dom : (A : Set Point) ⊆ (obs z v).domain
  d : Drawing A.card
  image : d.R ∪ d.B = A.image (obs z v).map
  p : Nat → Point
  cov : ∀ q, q ∈ A ↔ ∃ i < A.card, p i = q
  color : ∀ i, i < A.card → (d.red i ↔ p i ∈ R)
  order : ∀ i j, i < A.card → j < A.card → (i < j ↔ precedes (p i) (p j) z)
  sign : ∀ i j k, i < A.card → j < A.card → k < A.card → (d.up i j k ↔ Turn (p i) (p j) (p k))

variable {A B R S : Finset Point} {z v : Point}
namespace Outlook

theorem existsView (s : Siblings A B) (eq : R ∪ S = A ∪ B) (dis : Disjoint R S)
    (no : ¬HasHole R S) (size : 2 ≤ B.card) (ha : A.Nonempty) :
    ∃ z ∈ B, Nonempty (Outlook A R z) := by
  obtain ⟨z,hz,v,_,ne,sub⟩ := chooseObserver s.ba ha size
  have isl : Island (R ∪ S) A := by rw [eq]; exact splitIsland s.ba size
  have union : A ∩ R ∪ A ∩ S = A := by
    rw [←Finset.inter_union_distrib_left,eq,Finset.inter_eq_left.mpr Finset.subset_union_left]
  have m : Misses (A ∩ R ∪ A ∩ S) B := by rw [union]; exact s.ab
  have gp : GeneralPosition (A ∩ R ∪ A ∩ S) := by
    rw [union]
    exact fun T h => s.gp T (h.trans Finset.subset_union_left)
  have t := project m hz ne (by rw [union]; exact sub)
    (dis.mono Finset.inter_subset_right Finset.inter_subset_right) gp (isl.avoid no)
  rw [union] at t
  obtain ⟨d,dr,db,p,cov,u⟩ := t
  have mem : ∀ i, i < A.card → p i ∈ A := fun i hi => (cov _).mpr ⟨i,hi,rfl⟩
  have img : d.R ∪ d.B = A.image (obs z v).map := by
    rw [dr,db,← Finset.image_union,union]
  refine ⟨z,hz,⟨⟨v,ne,sub,d,img,p,cov,?_,?_,?_⟩⟩⟩
  · intro i hi
    unfold Drawing.red
    rw [u,dr]
    constructor
    · intro h
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp h
      have qr := Finset.mem_inter.mp hq
      rw [←obs.injective ne (sub qr.1) (sub (mem i hi)) e]
      exact qr.2
    exact fun r => Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨mem i hi,r⟩)
  · intro i j hi hj
    unfold precedes
    rw [← obs.sorted ne (sub (mem i hi)) (sub (mem j hj)),← u,← u]
    refine ⟨fun l => d.sorted l hj,?_⟩
    intro h
    rcases lt_trichotomy i j with a|a|a
    · exact a
    · subst j; exact False.elim (lt_irrefl _ h)
    exact False.elim (lt_asymm h (d.sorted a hi))
  · intro i j k hi hj hk
    have pos : ∀ a, a < A.card → 0 < area z v (p a) := fun a h => sub (mem a h)
    unfold Drawing.up Turn
    rw [u,u,u,obs.determinant (sub (mem i hi)) (sub (mem j hj)) (sub (mem k hk))]
    have den := mul_pos (mul_pos (pos _ hi) (pos _ hj)) (pos _ hk)
    rw [lt_div_iff₀ den,zero_mul]
    exact ⟨fun h => pos_of_mul_pos_right h (obs.positive ne).le,mul_pos (obs.positive ne)⟩

variable (o : Outlook A R z)
theorem mem {i} (hi : i < A.card) : o.p i ∈ A := (o.cov _).mpr ⟨i,hi,rfl⟩

theorem clear {i j} (hi : i < A.card) (hj : j < A.card) (h : ¬hidden o.d i j) :
    Clear A z (o.p i) (o.p j) := by
  intro q hq
  obtain ⟨k,hk,rfl⟩ := (o.cov _).mp hq
  intro a b c
  exact h ⟨k,(o.order _ _ hi hk).mpr a,(o.order _ _ hk hj).mpr b,(o.sign _ _ _ hi hk hj).mpr c⟩

include o in
theorem both (size : 5 ≤ A.card) (color : Prop) : ∃ p ∈ A, (p ∈ R ↔ color) := by
  by_contra bad
  apply noFlatColor o.d size
  intro i hi
  have x : ¬(o.p i ∈ R ↔ color) := fun f => bad ⟨o.p i,o.mem (by omega),f⟩
  have y : ¬(o.p 0 ∈ R ↔ color) := fun f => bad ⟨o.p 0,o.mem (by omega),f⟩
  rw [o.color _ (by omega),o.color _ (by omega)]
  grind only
end Outlook
end FourHoles.CornerGeometry
