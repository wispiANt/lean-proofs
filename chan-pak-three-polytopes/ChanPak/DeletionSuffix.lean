module

public import ChanPak.EasyLE
public import ChanPak.EasyRatio
public import ChanPak.ComparatorPad

@[expose] public section

open Computability PaperLib.Computability Order
open scoped Classical
noncomputable section
namespace ChanPak.Deletion
variable {T : Type} [PartialOrder T] (F : Presentation T)

abbrev suffix (i : ℕ) := {a : T // i ≤ (F.label.symm a).val}

def labels (i : ℕ) : Fin (F.n - i) ≃ suffix F i where
  toFun j := ⟨F.label ⟨i+j.val, by omega⟩,by simp⟩
  invFun a := ⟨(F.label.symm a.val).val-i,by have := a.property;omega⟩
  left_inv j := by simp
  right_inv a := by
    have h := a.property
    apply Subtype.ext
    change F.label ⟨i+((F.label.symm a.val).val-i),_⟩ = a.val
    rw [show (⟨i+((F.label.symm a.val).val-i),_⟩ : Fin F.n) = F.label.symm a.val by
      ext; simp [Nat.add_sub_of_le h]]
    simp

def marked (hs : F.Sorted) (i : ℕ) (hi : i < F.n) : Marked where
  carrier := suffix F i
  finiteCarrier := Fintype.ofEquiv _ (labels F i)
  mark := ⟨F.label ⟨i,hi⟩,by simp⟩
  minimal := by
    intro a ha
    change a.val ≤ F.label ⟨i,hi⟩ at ha
    have h := hs (F.label.symm a.val) ⟨i,hi⟩ (by simpa using ha)
    have e : F.label.symm a.val = ⟨i,hi⟩ := le_antisymm h a.property
    change F.label ⟨i,hi⟩ ≤ a.val
    rw [← e,Equiv.apply_symm_apply]

def presentation (hs : F.Sorted) (i : ℕ) (hi : i < F.n) :
    Presentation (marked F hs i hi).carrier := ⟨F.n-i,labels F i⟩

theorem rel (hs : F.Sorted) (i : ℕ) (hi : i < F.n) (j k : ℕ) :
    (presentation F hs i hi).rel j k = F.rel (i+j) (i+k) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : j < F.n - i
  · have hj : i+j < F.n := by omega
    by_cases k' : k < F.n - i
    · have hk : i+k < F.n := by omega
      simp [Presentation.rel,presentation,marked,h,hj,k',hk,labels]
      exact decide_eq_true_iff
    · have hk : ¬i+k < F.n := by omega
      simp [Presentation.rel,presentation,marked,h,hj,k',hk]
  · have hj : ¬i+j < F.n := by omega
    simp [Presentation.rel,presentation,marked,h,hj]

variable [Fintype T]
def num (i : ℕ) := linearExtensionCount (suffix F i)

theorem num_zero : num F 0 = linearExtensionCount T := by
  let e : suffix F 0 ≃o T := {
    toFun := Subtype.val
    invFun := fun a => ⟨a, Nat.zero_le _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact e.linearExtensionCount_eq

theorem num_last : num F F.n = 1 := by
  have : IsEmpty (suffix F F.n) :=
    ⟨fun a => (Nat.not_le_of_lt (F.label.symm a.val).isLt a.property).elim⟩
  exact linearExtensionCount_of_isEmpty _

theorem ratio_suffix (hs : F.Sorted) (i : ℕ) (hi : i < F.n) :
    ratio (marked F hs i hi) = (num F i : ℚ) / num F (i+1) := by
  let x : suffix F i := ⟨F.label ⟨i,hi⟩,by simp⟩
  have hv : (F.label.symm x.val).val = i := by simp [x]
  let e : {y : suffix F i // y ≠ x} ≃o suffix F (i+1) := {
    toFun := fun y => ⟨y.val.val,by
      have h : (F.label.symm y.val.val).val ≠ i := fun eq =>
        y.property (Subtype.ext (F.label.symm.injective (Fin.ext (eq.trans hv.symm))))
      have := y.val.property
      omega⟩
    invFun := fun a => ⟨⟨a.val,le_trans (Nat.le_succ _) a.property⟩,by
      intro h
      have h' : a.val = x.val := congrArg Subtype.val h
      have k := a.property
      rw [h',hv] at k
      omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  have h : deleted (marked F hs i hi) = num F (i+1) := e.linearExtensionCount_eq
  rw [ratio,h]
  rfl

end ChanPak.Deletion
