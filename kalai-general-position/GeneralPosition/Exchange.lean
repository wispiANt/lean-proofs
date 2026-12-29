module

public import GeneralPosition.Pivot
public import GeneralPosition.Generic

@[expose] public section

open Matrix
namespace Cascade.Generic
open Degree
noncomputable section
variable {I B L : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
  {J : Finset I} (block : I → B) (p : Params I L)

theorem necessary {lab : I → L} {a : ↥J → B}
    (h : (matrix J block lab p a).det ≠ 0) : admissible J block a := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he (j : ↥J) : block (σ j.val) = a j := by
    by_contra hn
    apply hs
    have hz : matrix J block lab p a (σ j.val) j.val = 0 := by
      simp [matrix,Degree.assign,offer,hn]
    rw [Finset.prod_eq_zero (f := fun i => matrix J block lab p a (σ i) i) (Finset.mem_univ j.val) hz,smul_zero]
  intro b
  refine Fintype.card_le_of_injective (fun j => ⟨σ j.val.val,(he j.val).trans j.property⟩) ?_
  intro i j hij
  exact Subtype.ext (Subtype.ext (σ.injective
    (congrArg (fun x : {i // block i = b} => x.val) hij)))

abbrev Order (J : Finset I) (L : Type) := Option ↥J ≃ L

def labels (l : Order J L) (i : I) :=
  if h : i ∈ J then l (some ⟨i,h⟩) else l none

omit [Fintype I] in
@[simp] theorem labels_apply (l : Order J L) (j : ↥J) : labels l j.val = l (some j) := by
  simp [labels]

omit [Fintype I] in
theorem labels_inj (l : Order J L) : Set.InjOn (labels l) ↑J := by
  intro i hi j hj he
  rw [labels_apply l ⟨i,hi⟩,labels_apply l ⟨j,hj⟩] at he
  exact congrArg Subtype.val (Option.some.inj (l.injective he))

def exchange (j : ↥J) : Equiv.Perm (Order J L) where
  toFun l := (Equiv.swap none (some j)).trans l
  invFun l := (Equiv.swap none (some j)).trans l
  left_inv l := by ext; simp
  right_inv l := by ext; simp

def minor (l : Order J L) := matrix J block (labels l) p

def contribution (x : I → ℝ) (b : B) (l : Order J L) (a : ↥J → B) :=
  localTerm J (minor block p l a) (-offer J block p (l none) b) x

theorem exchange_formula (hc : Complete J block p) (x : I → ℝ) (b : B)
    (l : Order J L) (a : ↥J → B) (j : ↥J) (hj : a j = b) :
    contribution block p x b (exchange j l) a = contribution block p x b l a *
      coord (minor block p l a) j.val (-offer J block p (l none) b) := by
  let M := minor block p l a
  let N := minor block p (exchange j l) a
  have hn : M.det ≠ 0 ↔ N.det ≠ 0 :=
    ⟨fun h => hc _ (labels_inj _) _ (necessary block p h),
     fun h => hc _ (labels_inj _) _ (necessary block p h)⟩
  have he : Agree M N j.val := by
    intro i hi u
    by_cases h : i ∈ J
    · have hne : (⟨i,h⟩ : ↥J) ≠ j := fun h => hi (congrArg Subtype.val h)
      simp [M,N,minor,matrix,Degree.assign,h,labels,exchange,
        Equiv.swap_apply_of_ne_of_ne, hne]
    simp [M,N,minor,matrix,Degree.assign,h]
  have hm : M.col j.val = offer J block p ((exchange j l) none) b := by
    ext
    simp [M,minor,matrix,Degree.assign,exchange,hj]
  have hn' : N.col j.val = offer J block p (l none) b := by
    ext
    simp [N,minor,matrix,Degree.assign,exchange,hj]
  have h := pivot_term he hn j.property x
  rw [hm,hn'] at h
  exact h

end
end Cascade.Generic
