module

public import EH26.Basis49Comb

/-! No cancellation across distinct value cosets. The natural value
increases with magnitude, so sums retain the largest surviving value. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

def Apart (A : F → Prop) (x y : F) :=
  ∀ b, A b → b ≠ 0 → val y ≠ val x + val b

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem nz_mul (a : x ≠ 0) (b : y ≠ 0) : x*y ≠ 0 :=
  fun e => b ((Field.of_mul_eq_zero e).resolve_left a)

variable (h : Closed A)
include h

theorem Apart.shift (s : Apart A x y) {a b : F} (ha : A a) (hb : A b)
    (na : a ≠ 0) (nb : b ≠ 0) : val x + val a ≠ val y + val b := by
  have ni : b⁻¹ ≠ 0 := by
    intro e
    have t := Field.inv_mul_cancel nb
    rw [e,Semiring.zero_mul] at t
    exact Field.zero_ne_one t
  have t := Natural.mul nb ni
  rw [Field.mul_inv_cancel nb,show val (1:F) = 0 from (value F).one] at t
  intro eq
  apply s (a*b⁻¹) (h.mul _ _ ha (inv_mem h _ hb nb)) (nz_mul na ni)
  rw [Natural.mul na ni]
  grind

/-- A nonzero linear combination has a value in the coset of a generator.
Applied to a tail, this excludes cancellation against the head. -/
theorem Comb.leading (p : Comb A Y x) (nz : x ≠ 0)
    (good : ∀ y ∈ Y, y ≠ 0) (sep : Y.Pairwise (Apart A)) :
    ∃ y ∈ Y, ∃ a, A a ∧ a ≠ 0 ∧ val x = val y + val a := by
  induction Y generalizing x with
  | nil =>
    have eq : ∀ {u}, Comb A [] u → u = 0 := by
      intro u c
      generalize e : ([] : List F) = l at c
      induction c with
      | zero => rfl
      | gen m => subst l; contradiction
      | add _ _ i j => rw [i,j,AddCommMonoid.add_zero]
      | scale _ _ i => rw [i,Semiring.mul_zero]
    exact False.elim (nz (eq p))
  | cons y Y ih =>
    obtain ⟨s,t⟩ := List.pairwise_cons.mp sep
    obtain ⟨ny,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨a,b,ha,hb,rfl⟩ := decomp h p
    by_cases u : a = 0
    · rw [u,Semiring.zero_mul,AddCommMonoid.zero_add] at nz ⊢
      obtain ⟨z,m,r⟩ := ih hb nz g t
      exact ⟨z,.tail _ m,r⟩
    have n := nz_mul u ny
    have v : val (a*y) = val y + val a := by rw [Natural.mul u ny,AddCommMonoid.add_comm]
    by_cases w : b = 0
    · exact ⟨y,.head _,a,ha,u,by rw [w,AddCommMonoid.add_zero,v]⟩
    obtain ⟨z,m,c,hc,nc,ec⟩ := ih hb w g t
    rcases LinearOrder.trichotomy (val (a*y)) (val b) with lt|eq|gt
    · refine ⟨z,.tail _ m,c,hc,nc,?_⟩
      rw [AddCommMonoid.add_comm]
      exact ((value F).signed w (.inr lt)).2.2.trans ec
    · exact False.elim (Apart.shift h (s z m) ha hc u nc (v.symm.trans (eq.trans ec)))
    exact ⟨y,.head _,a,ha,u,((value F).signed n (.inr gt)).2.2.trans v⟩

theorem outside (nx : x ≠ 0) (good : ∀ y ∈ Y, y ≠ 0)
    (sep : Y.Pairwise (Apart A)) (diff : ∀ y ∈ Y, Apart A y x) : ¬ Comb A Y x := by
  intro p
  obtain ⟨y,m,b,k,n,e⟩ := Comb.leading h p nx good sep
  exact diff _ m _ k n e

/-- Exchange one independent generator at each step. -/
theorem count_aux {L : List F}
    (good : ∀ y ∈ γ, y ≠ 0) (sep : γ.Pairwise (Apart A))
    (gl : ∀ y ∈ L, y ≠ 0) (sl : L.Pairwise (Apart A))
    (cross : ∀ y ∈ γ, ∀ z ∈ L, Apart A z y)
    (cover : ∀ y ∈ γ, Comb A (Y ++ L) y) : γ.length ≤ Y.length := by
  induction γ generalizing Y L with
  | nil => simp
  | cons x γ ih =>
    obtain ⟨nx,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨s,t⟩ := List.pairwise_cons.mp sep
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp cross
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cover
    obtain ⟨T,e,m⟩ := exchange h p (outside h nx gl sl u)
    rw [List.length_cons,← e]
    apply Nat.succ_le_succ
    apply ih (L := L ++ [x]) g t
    · intro y hy
      rcases List.mem_append.mp hy with m|m
      · exact gl _ m
      exact (List.mem_singleton.mp m).symm ▸ nx
    · rw [List.pairwise_append]
      exact ⟨sl,by simp,by simpa using u⟩
    · intro y hy z hz
      rcases List.mem_append.mp hz with k|k
      · exact v y hy z k
      have : z = x := by simpa using k
      exact this.symm ▸ s y hy
    intro y hy
    apply (q y hy).replace
    intro z hz
    rcases List.mem_append.mp hz with k|k
    · apply (m z k).mono
      intro b mb
      simp at mb ⊢
      exact mb.imp_right Or.symm
    exact .gen (List.mem_append_right _ (List.mem_append_left _ k))

theorem count (good : ∀ y ∈ γ, y ≠ 0) (sep : γ.Pairwise (Apart A))
    (cover : ∀ y ∈ γ, Comb A Y y) : γ.length ≤ Y.length :=
  count_aux h (L := []) good sep (by simp) (by simp) (by simp) (by simpa using cover)

end EH26.Frame.Basis49
