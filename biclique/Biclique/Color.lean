module
public import Biclique.Loom
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {X Y : Family B} {r s M n d : ℕ}

namespace Color

abbrev Left (X : Family B) (r M : ℕ) :=
  Σ x : {x // X x}, (↥x.val ≃ Fin r) × (↥x.val → Fin M)
abbrev Right (Y : Family B) (r s M : ℕ) :=
  Σ y : {y // Y y}, Fin r → ((↥y.val × Fin M) ≃ Fin (s*M))

def lhs (x : Left X r M) (c : Fin r × Fin (s*M)) : B × Fin M :=
  let v := x.2.1.symm c.1
  (v.val,x.2.2 v)
def rhs (y : Right Y r s M) (c : Fin r × Fin (s*M)) : B × Fin M :=
  let p := (y.2 c.1).symm c.2
  (p.1.val,p.2)

private theorem extend {A T : Type} [Fintype A] [Fintype T]
    (h : Fintype.card A = Fintype.card T) (a : A) (t : T) :
    ∃ e : A ≃ T, e.symm t = a := by
  let f := Fintype.equivOfCardEq h
  refine ⟨f.trans (Equiv.swap (f a) t),(Equiv.symm_apply_eq _).mpr ?_⟩
  exact (Equiv.swap_apply_left _ _).symm

private theorem meet (h : Loom X Y r s n d) (x : Left X r M) (y : Right Y r s M) :
    ∃! c, lhs x c = rhs y c := by
  obtain ⟨v,⟨hx,hy⟩,hu⟩ := h.cross _ _ x.1.property y.1.property
  let a : ↥x.1.val := ⟨v,hx⟩
  let p : ↥y.1.val × Fin M := (⟨v,hy⟩,x.2.2 a)
  let i := x.2.1 a
  refine ⟨(i,y.2 i p),?_,?_⟩
  · simp [lhs,rhs,i,p,a]
  rintro ⟨k,l⟩ he
  change ((x.2.1.symm k).val,x.2.2 (x.2.1.symm k)) =
    (((y.2 k).symm l).1.val,((y.2 k).symm l).2) at he
  obtain ⟨hv,hj⟩ := Prod.mk.inj he
  have eq : x.2.1.symm k = a :=
    Subtype.ext (hu _ ⟨(x.2.1.symm k).property,hv.symm ▸ ((y.2 k).symm l).1.property⟩)
  have hk : k = i := x.2.1.symm_apply_eq.mp eq
  subst k
  refine Prod.ext rfl ((y.2 i).symm_apply_eq.mp (Prod.ext (Subtype.ext ?_) ?_))
  · exact hv.symm.trans (congrArg Subtype.val eq)
  · exact hj.symm.trans (congrArg x.2.2 eq)

private theorem left_at (h : Loom X Y r s n d) (c : Fin r × Fin (s*M)) (a : B × Fin M) :
    ∃ x : Left X r M, lhs x c = a := by
  obtain ⟨x,hx,hv⟩ := h.left.support a.1
  obtain ⟨e,he⟩ := extend (A := ↥x) (by simp [h.left.size x hx]) ⟨a.1,hv⟩ c.1
  refine ⟨⟨⟨x,hx⟩,e,fun _ => a.2⟩,?_⟩
  exact Prod.ext (congrArg Subtype.val he) rfl

private theorem right_at (h : Loom X Y r s n d) (c : Fin r × Fin (s*M)) (a : B × Fin M) :
    ∃ y : Right Y r s M, rhs y c = a := by
  obtain ⟨y,hy,hv⟩ := h.right.support a.1
  obtain ⟨e,he⟩ := extend (A := ↥y × Fin M) (by simp [h.right.size y hy]) (⟨a.1,hv⟩,a.2) c.2
  refine ⟨⟨⟨y,hy⟩,fun _ => e⟩,?_⟩
  exact congrArg (fun p : ↥y × Fin M => (p.1.val,p.2)) he

def cell (p : (B × Fin M) × (Fin r × Fin (s*M))) : Cell B r s M :=
  (((p.1.1,p.2.1),p.1.2),p.2.2)

omit [Fintype B] in
private theorem test_left (S : Finset ((B × Fin M) × (Fin r × Fin (s*M))))
    (hits : ∀ x : Left X r M, ∃ c, (lhs x c,c) ∈ S) :
    LeftTest X (S.image cell) := by
  intro x hx e
  by_contra bad
  have miss (v : ↥x) : ∃ j, j ∉ touched (S.image cell) v (e v) := by
    by_contra! h
    have allrows : touched (S.image cell) v (e v) = univ :=
      eq_univ_of_forall h
    exact bad ⟨v,by rw [allrows,card_univ,Fintype.card_fin]⟩
  choose f hf using miss
  obtain ⟨⟨i,l⟩,hc⟩ := hits ⟨⟨x,hx⟩,e,f⟩
  apply hf (e.symm i)
  rw [e.apply_symm_apply]
  exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr
    ⟨l,mem_filter.mpr ⟨mem_univ _,mem_image_of_mem cell hc⟩⟩⟩

omit [Fintype B] in
private theorem test_right (S : Finset ((B × Fin M) × (Fin r × Fin (s*M))))
    (hits : ∀ y : Right Y r s M, ∃ c, (rhs y c,c) ∈ S) :
    RightTest Y (S.image cell) := by
  intro y hy
  by_contra! bad
  choose f hf using bad
  obtain ⟨⟨i,l⟩,hc⟩ := hits ⟨⟨y,hy⟩,f⟩
  apply hf i ((f i).symm l)
  rw [Equiv.apply_symm_apply]
  exact mem_image_of_mem cell hc

end Color

open Color in
theorem colorLift {B : Type} [Fintype B] [Nonempty B] {X Y : Family B} {r s M n d : ℕ}
     (h : Loom X Y r s n d) (hm : 0 < M)
    (hard : ∀ S : Finset (Cell B r s M), LeftTest X S → RightTest Y S →
      2*(r*s*M)-1 ≤ S.card) : Obstruction (r*s*M) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨x,hx,_⟩ := h.left.support b
  obtain ⟨y,hy,_⟩ := h.right.support b
  have nl : Nonempty (Left X r M) :=
    ⟨⟨⟨x,hx⟩,Fintype.equivOfCardEq (by simp [h.left.size x hx]),fun _ => ⟨0,hm⟩⟩⟩
  have nr : Nonempty (Right Y r s M) :=
    ⟨⟨⟨y,hy⟩,fun _ => Fintype.equivOfCardEq (by simp [h.right.size y hy])⟩⟩
  refine ⟨Left X r M,Right Y r s M,Fin r × Fin (s*M),B × Fin M,
    inferInstance,inferInstance,inferInstance,inferInstance,nl,nr,lhs,rhs,
    by simp [Nat.mul_assoc],meet h,?_,?_,?_⟩
  · intro u c
    obtain ⟨v,hv⟩ := right_at h c (lhs u c)
    exact ⟨v,hv.symm⟩
  · intro v c
    exact left_at h c (rhs v c)
  · intro S hl hr
    exact (hard _ (test_left S hl) (test_right S hr)).trans card_image_le

end Biclique
