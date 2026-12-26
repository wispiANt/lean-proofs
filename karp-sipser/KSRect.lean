module

public import KSRectWords
public import KSReduction

@[expose] public section

/-! Sharp counting of the internal edges of a minimal Hall witness. -/
namespace KSRect
open Finset
noncomputable section
variable {L R : Type} {S : Finset L} {A : Finset R} {q : ℕ}

open scoped Classical in
def boxes (S : Finset L) (A : Finset R) (q : ℕ) :=
  ((S ×ˢ A).powersetCard q).filter fun z => KS.Internal (fun i j => (i,j) ∈ z) S A

theorem mem_boxes {z : Finset (L × R)} : z ∈ boxes S A q ↔
    (z ⊆ S ×ˢ A ∧ z.card = q) ∧ KS.Internal (fun i j => (i,j) ∈ z) S A := by
  classical
  simp only [boxes, mem_filter, mem_powersetCard]

private abbrev Lab (S : Finset L) (A : Finset R) (q : ℕ) :=
  ↥(boxes S A q) × Equiv.Perm (Fin q)

private def index (z : ↥(boxes S A q)) : Fin q ≃ ↥z.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe z.val).trans
    (mem_boxes.mp z.property).1.2)).symm

private def edge (z : Lab S A q) := z.2.trans (index z.1)

private theorem in_box (z : Lab S A q) (i : Fin q) :
    (edge z i).val.1 ∈ S ∧ (edge z i).val.2 ∈ A :=
  mem_product.mp ((mem_boxes.mp z.1.property).1.1 (edge z i).property)

private def rows (z : Lab S A q) : Twice ↥S q := by
  refine ⟨fun i => ⟨(edge z i).val.1, (in_box z i).1⟩, ?_⟩
  intro a
  obtain ⟨v,_,w,_,ne,hv,hw⟩ := (mem_boxes.mp z.1.property).2.1 _ a.property
  obtain ⟨i,hi⟩ := (edge z).surjective ⟨(a.val,v),hv⟩
  obtain ⟨j,hj⟩ := (edge z).surjective ⟨(a.val,w),hw⟩
  refine ⟨i,j,?_,Subtype.ext (congrArg (fun e : ↥z.1.val => e.val.1) hi),
    Subtype.ext (congrArg (fun e : ↥z.1.val => e.val.1) hj)⟩
  rintro rfl
  exact ne (congrArg (fun e : ↥z.1.val => e.val.2) (hi.symm.trans hj))

private def cols (z : Lab S A q) : Twice ↥A q := by
  refine ⟨fun i => ⟨(edge z i).val.2, (in_box z i).2⟩, ?_⟩
  intro a
  obtain ⟨v,_,w,_,ne,hv,hw⟩ := (mem_boxes.mp z.1.property).2.2 _ a.property
  obtain ⟨i,hi⟩ := (edge z).surjective ⟨(v,a.val),hv⟩
  obtain ⟨j,hj⟩ := (edge z).surjective ⟨(w,a.val),hw⟩
  refine ⟨i,j,?_,Subtype.ext (congrArg (fun e : ↥z.1.val => e.val.2) hi),
    Subtype.ext (congrArg (fun e : ↥z.1.val => e.val.2) hj)⟩
  rintro rfl
  exact ne (congrArg (fun e : ↥z.1.val => e.val.1) (hi.symm.trans hj))

private theorem support (z : Lab S A q) (a : L × R) :
    a ∈ z.1.val ↔ ∃ i, (edge z i).val = a := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (edge z).surjective ⟨a,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (edge z i).property

private theorem endpoints_inj :
    Function.Injective (fun z : Lab S A q => (rows z, cols z)) := by
  intro z z' h
  have e (i : Fin q) : (edge z i).val = (edge z' i).val :=
    Prod.ext (congrArg (fun w : Twice ↥S q => (w.val i).val) (congrArg Prod.fst h))
      (congrArg (fun w : Twice ↥A q => (w.val i).val) (congrArg Prod.snd h))
  have eq : z.1 = z'.1 := by
    apply Subtype.ext
    ext a
    simp_rw [support z a, support z' a, e]
  rcases z with ⟨u,σ⟩
  rcases z' with ⟨v,τ⟩
  change u = v at eq
  subst v
  have st : σ = τ := by
    apply Equiv.ext
    intro i
    exact (index u).injective (Subtype.ext (e i))
  rw [st]

theorem min_edges {z : Finset (L × R)} (hz : z ∈ boxes S A q) :
    2 * S.card ≤ q ∧ 2 * A.card ≤ q := by
  let u : Lab S A q := (⟨z,hz⟩,Equiv.refl _)
  simpa only [Fintype.card_coe] using And.intro (twice_size (rows u)) (twice_size (cols u))

theorem boxes_bound {r s : ℕ} (hr : q = 2 * S.card + r) (hs : q = 2 * A.card + s) :
    (boxes S A q).card * (2 ^ (S.card + A.card) * r.factorial * s.factorial) ≤
      q.factorial * S.card ^ r * A.card ^ s := by
  classical
  have count := Fintype.card_le_of_injective _ (endpoints_inj (S := S) (A := A) (q := q))
  unfold Lab at count
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_prod] at count
  have left := twice_bound (α := ↥S) (q := q) (r := r) (by simpa using hr)
  have right := twice_bound (α := ↥A) (q := q) (r := s) (by simpa using hs)
  rw [Fintype.card_coe] at left right
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos q)
  let x := 2 ^ S.card * r.factorial
  let y := 2 ^ A.card * s.factorial
  rw [pow_add]
  calc
    _ = ((boxes S A q).card * q.factorial) * (x*y) := by unfold x y; ring
    _ ≤ (Fintype.card (Twice ↥S q) * Fintype.card (Twice ↥A q)) * (x*y) :=
      Nat.mul_le_mul_right _ count
    _ = (Fintype.card (Twice ↥S q) * x) * (Fintype.card (Twice ↥A q) * y) := by ring
    _ ≤ _ := (Nat.mul_le_mul left right).trans (le_of_eq (by ring))

theorem hall_boxes_bound {r : ℕ} (size : A.card + 1 = S.card) :
    (boxes S A (2 * S.card + r)).card *
        (2 ^ (S.card + A.card) * r.factorial * (r+2).factorial) ≤
      (2*S.card+r).factorial * S.card ^ r * A.card ^ (r+2) :=
  boxes_bound rfl (by omega)

#print axioms hall_boxes_bound
end
end KSRect
