module

public import EH26.Basis49Box
public import EH26.Basis49Leading

/-! Integer relations between two monomials can be read at their
first different exponent. This converts the recursive independence
test into separation of all the value cosets in each box. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

variable {d : Nat}

theorem pw_val (nx : x ≠ 0) (i : Nat) : pw x i ≠ 0 ∧ val (pw x i) = i • val x := by
  induction i with
  | zero =>
    rw [pw,NatModule.zero_nsmul]
    exact ⟨Field.zero_ne_one.symm,(value F).one⟩
  | succ i ih =>
    rw [pw,Natural.mul nx ih.1,ih.2,NatModule.add_nsmul,NatModule.one_nsmul]
    exact ⟨nz_mul nx ih.1,AddCommMonoid.add_comm _ _⟩

theorem box_nz (good : ∀ y ∈ γ, y ≠ 0) (m : x ∈ box d γ) : x ≠ 0 := by
  induction γ generalizing x with
  | nil =>
    have : x = 1 := List.mem_singleton.mp m
    exact this.symm ▸ Field.zero_ne_one.symm
  | cons y γ ih =>
    obtain ⟨n,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨i,bd,u,r,rfl⟩ := mem_box.mp m
    exact nz_mul (pw_val n i).1 (ih g r)

theorem box_weights (good : ∀ y ∈ γ, y ≠ 0) (m : x ∈ box d γ) :
    ∃ a : List F, a ⊆ γ ∧ weights idFn [] a = val x := by
  induction γ generalizing x with
  | nil =>
    have : x = 1 := List.mem_singleton.mp m
    rw [this]
    exact ⟨[],List.Subset.refl _,(value F).one.symm⟩
  | cons y γ ih =>
    obtain ⟨n,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨i,bd,u,r,rfl⟩ := mem_box.mp m
    obtain ⟨a,s,e⟩ := ih g r
    rw [Natural.mul (pw_val n i).1 (box_nz g r),(pw_val n i).2,← e]
    clear m bd
    induction i with
    | zero =>
      rw [NatModule.zero_nsmul,AddCommMonoid.zero_add]
      exact ⟨a,List.subset_cons_of_subset _ s,rfl⟩
    | succ i hi =>
      obtain ⟨t,v,eq⟩ := hi
      refine ⟨y::t,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact List.mem_cons_self
        exact v hz
      change val y + weights idFn [] t = _
      rw [eq,NatModule.add_nsmul,NatModule.one_nsmul]
      grind

theorem separate_cross (good : ∀ z ∈ γ, z ≠ 0) (out : ¬Span A γ x)
    (nx : x ≠ 0) {i j : Nat} (lt : i < j)
    {u v : F} (r : u ∈ box d γ) (s : v ∈ box d γ) :
    Apart A (pw x i * u) (pw x j * v) := by
  obtain ⟨a,ma,ea⟩ := box_weights good s
  obtain ⟨c,mc,ec⟩ := box_weights good r
  intro b hb nb eq
  apply out
  refine ⟨j-i-1,a,c,b,ma,mc,hb,nb,?_⟩
  rw [Natural.mul (pw_val nx i).1 (box_nz good r),Natural.mul (pw_val nx j).1 (box_nz good s),
    (pw_val nx i).2,(pw_val nx j).2] at eq
  have e : j • val x = i • val x + (j-i-1+1) • val x :=
    (congrArg (fun k : Nat => k • val x) (show j = i + (j-i-1+1) by omega)).trans
      (NatModule.add_nsmul ..)
  rw [ea,ec]
  grind

theorem separate (d : Nat) (good : ∀ z ∈ γ, z ≠ 0) (indep : Indep A γ) :
    (box d γ).Pairwise (Apart A) := by
  induction γ with
  | nil => simp [box]
  | cons x γ ih =>
    obtain ⟨nx,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨out,t⟩ := (show ¬Span A γ x ∧ Indep A γ from indep)
    rw [box,List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      apply (ih g t).imp_of_mem
      intro u v r s h b hb nb eq
      rw [Natural.mul (pw_val nx i).1 (box_nz g r),
        Natural.mul (pw_val nx i).1 (box_nz g s)] at eq
      exact h b hb nb (by grind)
    · apply List.pairwise_lt_range.imp
      intro i j lt u hu v hv
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hv
      exact separate_cross g out nx lt ma mb

end EH26.Frame.Basis49
