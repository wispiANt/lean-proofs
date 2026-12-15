module

public import MatchingDiameter.Type

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {α : Type}

/-- Reverse each cycle about a chosen origin. -/
theorem layers (s : Perm α) :
    ∃ a b : Perm α, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ s = a * b := by
  classical
  let r := fun x => (Quotient.mk (SameCycle.setoid s) x).out
  have hr (x) : SameCycle s (r x) x :=
    Quotient.exact (s := SameCycle.setoid s) (Quotient.out_eq _)
  have eq (x y) (h : SameCycle s x y) : r x = r y :=
    congrArg Quotient.out (Quotient.sound (s := SameCycle.setoid s) h)
  choose i hi using (show ∀ x, ∃ k : ℤ, (s ^ k) (r x) = x from hr)
  let f := fun x => (s ^ (-i x)) (r x)
  have hf (x) (k : ℤ) (h : (s ^ k) (r x) = x) : f x = (s ^ (-k)) (r x) := by
    apply (s ^ k).injective
    unfold f
    rw [← mul_apply,← zpow_add,add_comm,zpow_add,mul_apply,h]
    rw [zpow_neg,zpow_neg]; exact ((Equiv.symm_apply_eq _).mpr (hi x).symm).trans ((s^k).apply_symm_apply _).symm
  have rule (x) (k : ℤ) : f ((s^k) (r x)) = (s ^ (-k)) (r x) := by
    have e := eq ((s^k) (r x)) x (sameCycle_zpow_left.mpr (hr x))
    exact (hf _ k (by rw [e])).trans (by rw [e])
  have ff (x) : f (f x) = x := by
    change f ((s ^ (-i x)) (r x)) = x
    rw [rule,neg_neg,hi]
  let b : Perm α := ⟨f,f,ff,ff⟩
  refine ⟨s*b,b,?_,by rw [sq]; exact Equiv.ext ff,?_⟩
  · apply Equiv.ext
    intro x
    rw [sq]
    change s (f (s ((s ^ (-i x)) (r x)))) = x
    have h (m : ℤ) : s ((s ^ m) (r x)) = (s ^ (1 + m)) (r x) := by
      rw [zpow_add,zpow_one,Perm.mul_apply]
    rw [h,rule,h,show (1 + -(1 + -i x)) = i x by omega,hi]
  · rw [mul_assoc,show b*b = 1 from Equiv.ext ff,mul_one]

variable [Fintype α] [DecidableEq α]
lemma involution_count {s : Perm α} (hs : s ^ 2 = 1) :
    s.support.card = s.cycleType.card * 2 := by
  have h := sum_cycleType s
  rw [cycleType_of_pow_prime_eq_one hs,Multiset.sum_replicate,smul_eq_mul] at h
  exact h.symm

lemma peel_batch {s : Perm α} (hs : s ^ 2 = 1) {k} (hk : k ≤ s.cycleType.card) :
    ∃ a b : Perm α, a.cycleType = Multiset.replicate k 2 ∧ b ^ 2 = 1 ∧
      b.cycleType.card + k = s.cycleType.card ∧ s = a*b := by
  obtain ⟨u,h,hu⟩ := slots_of_le s (k := k) (by
    rw [halves_partition,cycleType_of_pow_prime_eq_one hs]
    simpa [halves] using hk)
  let a := h.batch
  let b := a*s
  have ss (x) : s (s x) = x := congrArg (fun p : Perm α => p x) (show s*s = 1 by rw [← sq,hs])
  have si (x) : s.symm x = s x := s.injective (by rw [apply_symm_apply,ss])
  have ax (x) : a x = if x ∈ u ∨ s x ∈ u then s x else x := by
    simp [a,step,si,ite_or]
  have d : a.Disjoint b := by
    intro x
    change a x = x ∨ a (s x) = x
    by_cases hx : x ∈ u <;> by_cases hy : s x ∈ u <;> simp [ax,ss,hx,hy]
  have aa : a*a = 1 := Equiv.ext h.twice
  have ab : a*b = s := by unfold b; rw [← mul_assoc,aa,one_mul]
  have bb : b ^ 2 = 1 := by
    have h' := hs
    rw [← ab,d.commute.mul_pow,show a^2 = 1 by rw [sq,aa],one_mul] at h'
    exact h'
  have ta : a.cycleType = Multiset.replicate k 2 := by rw [← hu]; exact h.batch_type
  refine ⟨a,b,ta,bb,?_,ab.symm⟩
  rw [← ab,d.cycleType_mul,ta,Multiset.card_add,Multiset.card_replicate,add_comm]
end MatchingDiameter
