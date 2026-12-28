module

public import Joined.Tree.RepartitionStageKernel

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A row at stage t depends on seeds within its own ancestor
subcube of the initial row indices. -/
def repartitionAncestorAt {d : ℕ} (t : ℕ) (x y : Fin d → Bool) : Prop :=
  ∀ i, t ≤ i.val → x i = y i

theorem repartition_ancestor_at_parent {d : ℕ} (t : ℕ) (ht : t < d) (x y : Fin d → Bool) :
    (repartitionAncestorAt (t+1) x y ↔
      repartitionAncestorAt t x y ∨ repartitionAncestorAt t (repartitionPartner ⟨t,ht⟩ x) y) ∧
      ¬(repartitionAncestorAt t x y ∧ repartitionAncestorAt t (repartitionPartner ⟨t,ht⟩ x) y) := by
  let J := (univ : Finset (Fin d)).filter (fun j => j.val < t)
  let j : Fin d := ⟨t,ht⟩
  have hJ : j ∉ J := by simp [J,j]
  have ha (x y : Fin d → Bool) : repartitionAncestorAt t x y ↔ repartitionAncestor J x y := by
    simp only [repartitionAncestorAt,repartitionAncestor,J,mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  have hb : repartitionAncestorAt (t+1) x y ↔ repartitionAncestor (insert j J) x y := by
    have he (i : Fin d) : i ∉ insert j J ↔ t+1 ≤ i.val := by
      simp only [mem_insert,J,mem_filter,mem_univ,true_and,not_or,not_lt]
      constructor
      · rintro ⟨hne,hge⟩
        have hval : i.val ≠ t := fun h => hne (Fin.ext h)
        omega
      · intro hge
        exact ⟨by intro he; rw [he] at hge; change t+1 ≤ t at hge; omega,by omega⟩
    simp only [repartitionAncestorAt,repartitionAncestor,he]
    exact ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  rw [ha x y,ha (repartitionPartner j x) y,hb]
  exact repartition_ancestor_step J j hJ x y

/-- A stage reads the same result on a row when the two previous
rows and the active pair seed agree. -/
theorem binary_repartition_step_local {m N k l d : ℕ} (B C : BinaryRepartitionState m N k l d)
    (j : Fin d) (x : Fin d → Bool) (s t : (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (hI₁ : B.inside x = C.inside x) (hO₁ : B.outside x = C.outside x)
    (hI₂ : B.inside (repartitionPartner j x) = C.inside (repartitionPartner j x))
    (hO₂ : B.outside (repartitionPartner j x) = C.outside (repartitionPartner j x))
    (hs : s (repartitionPairAddress j x) = t (repartitionPairAddress j x)) :
    (binaryRepartitionStep B j s).inside x = (binaryRepartitionStep C j t).inside x ∧
      (binaryRepartitionStep B j s).outside x = (binaryRepartitionStep C j t).outside x := by
  let y := repartitionPairAddress j x
  have h₁ : B.inside y = C.inside y := by
    cases h : x j <;> simp only [y,repartitionPairAddress,h,Bool.false_eq_true,ite_false,ite_true,hI₁,hI₂]
  have h₂ : B.inside (repartitionPartner j y) = C.inside (repartitionPartner j y) := by
    cases h : x j <;> simp only [y,repartitionPairAddress,h,Bool.false_eq_true,ite_false,ite_true,
      (repartition_partner_involution j).1 x,hI₁,hI₂]
  have h₃ : B.outside y = C.outside y := by
    cases h : x j <;> simp only [y,repartitionPairAddress,h,Bool.false_eq_true,ite_false,ite_true,hO₁,hO₂]
  have h₄ : B.outside (repartitionPartner j y) = C.outside (repartitionPartner j y) := by
    cases h : x j <;> simp only [y,repartitionPairAddress,h,Bool.false_eq_true,ite_false,ite_true,
      (repartition_partner_involution j).1 x,hO₁,hO₂]
  have hread {n : ℕ} (S T : Row n) (hS : S.card = 2*k) (hT : T.card = 2*k)
      (h : S = T) (s₁ t₁ : RepartitionHalfSeed k) (he : s₁ = t₁) :
      repartitionHalfRead S hS s₁ = repartitionHalfRead T hT t₁ := by
    subst T t₁
    rfl
  have hread' {n : ℕ} (S T : Row n) (hS : S.card = 2*l) (hT : T.card = 2*l)
      (h : S = T) (s₁ t₁ : RepartitionHalfSeed l) (he : s₁ = t₁) :
      repartitionHalfRead S hS s₁ = repartitionHalfRead T hT t₁ := by
    subst T t₁
    rfl
  let IB := B.inside y ∪ B.inside (repartitionPartner j y)
  let IC := C.inside y ∪ C.inside (repartitionPartner j y)
  let OB := B.outside y ∪ B.outside (repartitionPartner j y)
  let OC := C.outside y ∪ C.outside (repartitionPartner j y)
  have hi : IB = IC := congrArg₂ (· ∪ ·) h₁ h₂
  have ho : OB = OC := congrArg₂ (· ∪ ·) h₃ h₄
  have hI := hread IB IC (repartition_stage_union_card j B.inside B.insideSize B.insideDisjoint y)
    (repartition_stage_union_card j C.inside C.insideSize C.insideDisjoint y) hi _ _ (congrArg Prod.fst hs)
  have hO := hread' OB OC (repartition_stage_union_card j B.outside B.outsideSize B.outsideDisjoint y)
    (repartition_stage_union_card j C.outside C.outsideSize C.outsideDisjoint y) ho _ _ (congrArg Prod.snd hs)
  let side {n : ℕ} (R T : Row n) : Row n := if x j then R \ T else T
  exact ⟨congrArg₂ side hi hI,congrArg₂ side ho hO⟩

/-- Independence of positional ancestor subcubes holds along the
whole actual binary experiment, rather than only at a single step. -/
theorem binary_repartition_ancestor_seed_dependence {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d)
    (s s' : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (t : ℕ) (x : Fin d → Bool)
    (h : ∀ j : Fin d, j.val < t → ∀ y, repartitionAncestorAt t x y → s j y = s' j y) :
    (binaryRepartitionRun A s t).inside x = (binaryRepartitionRun A s' t).inside x ∧
      (binaryRepartitionRun A s t).outside x = (binaryRepartitionRun A s' t).outside x := by
  induction t generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    by_cases ht : t < d
    · let j : Fin d := ⟨t,ht⟩
      let y := repartitionPartner j x
      have hpath := fun w => (repartition_ancestor_at_parent t ht x w).1
      have a := ih x fun i hi w hw => h i (by omega) w ((hpath w).mpr (Or.inl hw))
      have b := ih y fun i hi w hw => h i (by omega) w ((hpath w).mpr (Or.inr hw))
      have hy : repartitionAncestorAt (t+1) x (repartitionPairAddress j x) := by
        intro i hi
        have hne : i ≠ j := by intro he; subst i; change t+1 ≤ t at hi; omega
        unfold repartitionPairAddress
        split
        · exact ((repartition_partner_involution j).2.2 x i hne).symm
        · rfl
      rw [binary_repartition_run_step A s t ht,binary_repartition_run_step A s' t ht]
      exact binary_repartition_step_local _ _ j x _ _ a.1 a.2 b.1 b.2 (h j (by simp [j]) _ hy)
    · have he (y : Fin d → Bool) : repartitionAncestorAt t x y ↔ repartitionAncestorAt (t+1) x y := by
        exact ⟨fun _ i hi => by have := i.isLt; omega,fun _ i hi => by have := i.isLt; omega⟩
      have hh := ih x fun j hj y hy => h j (by omega) y ((he y).mp hy)
      simpa only [binaryRepartitionRun,dite_eq_right ht] using hh


end WindowTree
