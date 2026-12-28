module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Joined.SectionCellType

@[expose] public section

/-! Reindexing the two end intervals and the intervening middle.  The
right end is numbered inward, as in the cell definition. -/

open Finset Set
noncomputable section

namespace Diffuse

def sectionSplitLabel {n l M : ℕ} (h : l+M+l = n) :
    (Bool × Fin l) ⊕ Fin M → Fin n
  | Sum.inl (false,i) => ⟨i.val,by omega⟩
  | Sum.inl (true,i) => ⟨n-1-i.val,by omega⟩
  | Sum.inr i => ⟨l+i.val,by omega⟩

theorem sectionSplitLabel_injective {n l M : ℕ} (h : l+M+l = n) :
    Function.Injective (sectionSplitLabel h) := by
  intro x y he
  have hv := congrArg Fin.val he
  rcases x with ⟨a,x⟩|x <;> rcases y with ⟨b,y⟩|y
  · cases a <;> cases b
    · congr 2
      exact Fin.ext hv
    · exfalso
      change x.val = n-1-y.val at hv
      omega
    · exfalso
      change n-1-x.val = y.val at hv
      omega
    · congr 2
      apply Fin.ext
      change n-1-x.val = n-1-y.val at hv
      omega
  · cases a
    · exfalso
      change x.val = l+y.val at hv
      omega
    · exfalso
      change n-1-x.val = l+y.val at hv
      omega
  · cases b
    · exfalso
      change l+x.val = y.val at hv
      omega
    · exfalso
      change l+x.val = n-1-y.val at hv
      omega
  · congr 1
    apply Fin.ext
    change l+x.val = l+y.val at hv
    omega

def sectionSplitEquiv {n l M : ℕ} (h : l+M+l = n) :
    (Bool × Fin l) ⊕ Fin M ≃ Fin n :=
  Equiv.ofBijective (sectionSplitLabel h) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sectionSplitLabel_injective h, by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      omega⟩)

def sectionEndEquiv (B r : ℕ) : Fin (2*B*r) ≃ Bool × Fin (B*r) :=
  (finCongr (by ring : 2*B*r = 2*(B*r))).trans
    ((finProdFinEquiv (m := 2) (n := B*r)).symm.trans
      (Equiv.prodCongr finTwoEquiv (Equiv.refl _)))

def sectionLayout {n B r : ℕ} (h : 2*B*r ≤ n) :
    Fin (2*B*r) ⊕ Fin (n-2*B*r) ≃ Fin n :=
  let M := n-2*B*r
  (Equiv.sumCongr (sectionEndEquiv B r) (Equiv.refl (Fin M))).trans
    (sectionSplitEquiv (by
      dsimp [M]
      have h' : 2*B*r = 2*(B*r) := by ring
      omega))

theorem sectionLayout_middle {n B r : ℕ} (h : 2*B*r ≤ n)
    (i : Fin (n-2*B*r)) : (sectionLayout h (Sum.inr i)).val = B*r+i.val := rfl

theorem sectionLayout_left {n B r : ℕ} (h : 2*B*r ≤ n)
    (i : Fin (B*r)) :
    (sectionLayout h (Sum.inl ((sectionEndEquiv B r).symm (false,i)))).val = i.val := by
  simp only [sectionLayout,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply,
    sectionSplitEquiv,Equiv.ofBijective_apply,sectionSplitLabel]

theorem sectionLayout_right {n B r : ℕ} (h : 2*B*r ≤ n)
    (i : Fin (B*r)) :
    (sectionLayout h (Sum.inl ((sectionEndEquiv B r).symm (true,i)))).val = n-1-i.val := by
  simp only [sectionLayout,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply,
    sectionSplitEquiv,Equiv.ofBijective_apply,sectionSplitLabel]

end Diffuse
