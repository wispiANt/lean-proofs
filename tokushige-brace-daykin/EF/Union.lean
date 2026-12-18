module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import EF.Challenge

@[expose] public section

/-! Generalization of the complement and block bijections in ThreeWise.Constructions. -/
open Finset
namespace EF
variable {n r t u l : ℕ}

def UnionBound (u : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) → (univ.biUnion X).card ≤ u

def dual (F : Family n) : Family n := F.image (fun X => Xᶜ)

@[simp] theorem mem_dual {X : PointSet n} {F : Family n} : X ∈ dual F ↔ Xᶜ ∈ F := by
  simp only [dual, mem_image]
  exact ⟨fun ⟨Y,hy,e⟩ => by rw [← e,compl_compl]; exact hy,
    fun h => ⟨_,h,compl_compl _⟩⟩

@[simp] theorem dual_dual (F : Family n) : dual (dual F) = F := by ext; simp

@[simp] theorem card_dual (F : Family n) : (dual F).card = F.card :=
  card_image_of_injective _ (fun X Y h => by simpa using congrArg (fun Z : PointSet n => Zᶜ) h)

theorem cross_iff (ht : t ≤ n) (F : Fin r → Family n) :
    Cross t F ↔ UnionBound (n-t) (fun i => dual (F i)) := by
  constructor
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => mem_dual.mp (hx i))
    rw [show (univ.filter fun x => ∀ i, x ∈ (X i)ᶜ) = (univ.biUnion X)ᶜ by ext; simp,
      card_compl, Fintype.card_fin] at hh
    have := card_finset_fin_le (univ.biUnion X)
    omega
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => by simpa using hx i)
    rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    omega

def ball (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card ≤ a

@[simp] theorem mem_ball {X C : PointSet n} {a : ℕ} :
    X ∈ ball C a ↔ (X ∩ C).card ≤ a := by simp [ball]

@[simp] theorem dual_omissions (C : PointSet n) (a : ℕ) :
    dual (omissions C a) = ball C a := by
  ext X
  simp [omissions, Finset.sdiff_eq_inter_compl, inter_comm]

theorem balls_union (C : PointSet n) (a : Fin r → ℕ)
    (h : n-C.card + ∑ i, a i ≤ u) : UnionBound u (fun i => ball C (a i)) := by
  intro X hx
  have sub : univ.biUnion X ⊆ Cᶜ ∪ univ.biUnion (fun i => X i ∩ C) := by
    intro x he
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
    by_cases hc : x ∈ C
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hm,hc⟩⟩))
    exact mem_union.mpr (.inl (mem_compl.mpr hc))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (le_trans ?_ h))
  rw [card_compl, Fintype.card_fin]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => mem_ball.mp (hx i))) _

theorem Block.cross {F : Fin r → Family n} (hb : Block t l F) (ht : t ≤ n)
    (hl : l ≤ n-t) : Cross t F := by
  obtain ⟨C,hc,a,ha,hf⟩ := hb
  apply (cross_iff ht F).mpr
  simp only [hf,dual_omissions]
  apply balls_union
  rw [ha.1,hc]
  omega

def down (F : Family n) := F.biUnion fun X => X.powerset

@[simp] theorem mem_down {X : PointSet n} {F : Family n} :
    X ∈ down F ↔ ∃ Y ∈ F, X ⊆ Y := by simp [down]

theorem UnionBound.downward {F : Fin r → Family n} (h : UnionBound u F) :
    UnionBound u (fun i => down (F i)) := by
  intro X hx
  choose Y hy hsub using fun i => mem_down.mp (hx i)
  refine (card_le_card ?_).trans (h Y hy)
  intro x hx'
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx'
  exact mem_biUnion.mpr ⟨i,hi,hsub i hx⟩

theorem xor_subset (X : Fin r → PointSet n) : xorSet X ⊆ univ.biUnion X := by
  intro x hx
  by_contra hn
  simp only [mem_biUnion, mem_univ, true_and, not_exists] at hn
  simp [xorSet,hn] at hx

theorem UnionBound.vc {F : Fin r → Family n} (h : UnionBound u F) : VCLe u F := by
  intro U hu
  obtain ⟨X,hx,he⟩ := hu U (Subset.rfl)
  exact (card_le_card ((show U ⊆ xorSet X from fun _ hx => (mem_inter.mp (he.symm.subset hx)).1).trans
    (xor_subset X))).trans (h X hx)
end EF
