module

public import ShanLinear.Numeric
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace ShanLinear
open Finset
noncomputable section

variable {X I P V : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

/-- Choose a permutation carrying one subset to another of equal size. -/
def changeSet (A B : Finset X) : Equiv.Perm X :=
  if h : A.card = B.card then
    (Fintype.equivOfCardEq (α := ↥A) (β := ↥B)
      (by rw [Fintype.card_coe, Fintype.card_coe, h])).extendSubtype
  else Equiv.refl _

theorem changeSet_map (A B : Finset X) (h : A.card = B.card) :
    A.map (changeSet A B).toEmbedding = B := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    unfold changeSet
    rw [dite_eq_left h]
    exact Equiv.extendSubtype_mem _ a ha
  · rw [card_map,h]

variable (S : Finset I) (L : S → Finset X)

def move (D : S → Finset X) (i : I) : Equiv.Perm X :=
  if hi : i ∈ S then changeSet (D ⟨i,hi⟩) (L ⟨i,hi⟩) else Equiv.refl _

def shift (w : I → Equiv.Perm X) (D : S → Finset X) (i : I) : Equiv.Perm X :=
  (move S L D i).trans (w i)

theorem shift_injective (D : S → Finset X) :
    Function.Injective (fun w => shift S L w D) := by
  intro w w' eq
  funext i
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (move S L D i).surjective x
  exact DFunLike.congr_fun (congrFun eq i) y

theorem shifted (w : I → Equiv.Perm X) (D : S → Finset X)
    (i : S) (h : (D i).card = (L i).card) :
    (D i).map (shift S L w D i.val).toEmbedding = (L i).map (w i.val).toEmbedding := by
  change (D i).map ((move S L D i.val).toEmbedding.trans (w i.val).toEmbedding) = _
  rw [← map_map, move, dite_eq_left i.property, changeSet_map _ _ h]

variable (emb : I → X ↪ P)

def observed (w : I → Equiv.Perm X) (i : S) : Finset P :=
  ((L i).map (w i.val).toEmbedding).map (emb i.val)

def choices : Finset (S → Finset X) :=
  Fintype.piFinset fun _ => powersetCard 18 univ

theorem shift_encoding (sz : ∀ i, (L i).card = 18) (E : Finset (I → Equiv.Perm X)) :
    Set.InjOn (fun z : (I → Equiv.Perm X) × (S → Finset X) =>
      Sigma.mk (β := fun _ : I → Equiv.Perm X => S → Finset P)
        (shift S L z.1 z.2) (observed S L emb z.1)) ↑(E ×ˢ choices (X := X) S) := by
  rintro ⟨w,D⟩ h ⟨u,C⟩ g e
  have hw : shift S L w D = shift S L u C := congrArg Sigma.fst e
  have ho : observed S L emb w = observed S L emb u :=
    congrArg (fun t : Σ _ : I → Equiv.Perm X, S → Finset P => t.2) e
  have dc : D = C := by
    funext i
    apply map_injective (shift S L w D i.val).toEmbedding
    have hd : (D i).card = 18 :=
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_product.mp h).2 i)).2
    have hc : (C i).card = 18 :=
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_product.mp g).2 i)).2
    rw [shifted S L w D i (hd.trans (sz i).symm), hw,
      shifted S L u C i (hc.trans (sz i).symm)]
    exact map_injective (emb i.val) (congrFun ho i)
  subst C
  exact Prod.ext (shift_injective S L D hw) rfl

end
end ShanLinear
