module

public import EH26.Basis49Separate

/-! Value basis for polynomial values over one cut field.
Use boxes of exponents [0,d] and the explicit d=(e+1)^m,
where e is a simultaneous degree bound for products of generators.
No asymptotic estimates or transcendence-degree API are needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

theorem growth (k m e : Nat)
    (h : ∀ d : Nat, (d+1)^k ≤ (e*d+1)^m) : k ≤ m := by
  by_cases le : k ≤ m
  · exact le
  let d := (e+1)^m
  have t : (d+1)^(m+1) ≤ (d+1)^m * d := calc
    _ ≤ (d+1)^k := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (e*d+1)^m := h d
    _ ≤ ((d+1)*(e+1))^m := by
      apply Nat.pow_le_pow_left
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_comm d e]
      omega
    _ = _ := Nat.mul_pow _ _ _
  rw [Nat.pow_succ] at t
  exact False.elim ((Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self d) (Nat.pow_pos (by omega)))) t)

theorem rank_le (h : Closed A) (p : ∀ g ∈ γ, Poly A Y g)
    (nz : ∀ g ∈ γ, g ≠ 0) (indep : Indep A γ) : γ.length ≤ Y.length := by
  obtain ⟨e,cover⟩ := box_degrees p
  apply growth _ _ e
  intro d
  rw [← length_box,← length_box]
  exact count h (fun _ m => box_nz nz m) (separate d nz indep) (cover d)

theorem complete {γ : List F} (h : Closed A) (good : ∀ g ∈ γ, Poly A Y g ∧ g ≠ 0)
    (indep : Indep A γ) : ∃ δ, δ.length ≤ Y.length ∧ Basis A Y δ := by
  have le := rank_le h (fun x m => (good x m).1) (fun x m => (good x m).2) indep
  by_cases s : ∀ x, Poly A Y x → x ≠ 0 → Span A γ x
  · exact ⟨γ,le,good,indep,s⟩
  obtain ⟨x,t⟩ := Classical.not_forall.mp s
  have p : Poly A Y x := Classical.byContradiction fun n => t fun a => False.elim (n a)
  have z : x ≠ 0 := fun e => t fun _ a => False.elim (a e)
  have out : ¬Span A γ x := fun a => t fun _ _ => a
  have g : ∀ y ∈ x::γ, Poly A Y y ∧ y ≠ 0 := List.forall_mem_cons.mpr ⟨⟨p,z⟩,good⟩
  have i : Indep A (x::γ) := ⟨out,indep⟩
  have b := rank_le h (fun y m => (g y m).1) (fun y m => (g y m).2) i
  exact complete h g i
termination_by Y.length - γ.length
decreasing_by simp only [List.length_cons] at *; omega

theorem exists_basis (h : Closed A) (Y : List F) :
    ∃ γ, γ.length ≤ Y.length ∧ Basis A Y γ :=
  complete (γ := []) h (by simp) (by simp [Indep])

end EH26.Frame.Basis49
