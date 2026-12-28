module

public import Joined.Tree.RepartitionPrivatePairCost

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- A simultaneous binary schedule pays one mismatch for each
addressed pair in each stage. Counting both addresses gives the
same (O_b(1)) bound. -/
theorem repartition_binary_conservation_bound {Ω : Type*} {d : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ o ∈ S, 0 ≤ w o)
    (X : ℕ → Ω → (Fin d → Bool) → ℤ) (P : ℝ)
    (hpair : ∀ j : Fin d, ∀ x : Fin d → Bool,
      (∑ o ∈ S, w o*cutoffMismatch
        (X j.val o x+X j.val o (repartitionPartner j x))
        (X (j.val+1) o x+X (j.val+1) o (repartitionPartner j x))) ≤ P) :
    (∑ o ∈ S, w o*cutoffMismatch (∑ x, X 0 o x) (∑ x, X d o x)) ≤
      ((d : ℝ)*2^d)*P := by
  let total (j : ℕ) (o : Ω) := ∑ x, X j o x
  let Q (j : Fin d) (o : Ω) (x : Fin d → Bool) := cutoffMismatch
    (X j.val o x+X j.val o (repartitionPartner j x))
    (X (j.val+1) o x+X (j.val+1) o (repartitionPartner j x))
  have hQ (j : Fin d) (o : Ω) (x : Fin d → Bool) : 0 ≤ Q j o x := by
    unfold Q cutoffMismatch
    split <;> norm_num
  have hp (o : Ω) :
      cutoffMismatch (total 0 o) (total d o) ≤ ∑ j : Fin d, ∑ x : Fin d → Bool, Q j o x := by
    by_cases h : ∃ j : Fin d, ∃ x : Fin d → Bool, Q j o x ≠ 0
    · obtain ⟨j,x,h⟩ := h
      have h₁ : Q j o x = 1 := by
        dsimp only [Q,cutoffMismatch] at h ⊢
        split_ifs at h ⊢ <;> simp_all
      have h₂ : Q j o x ≤ ∑ x', Q j o x' :=
        single_le_sum (fun x' _ => hQ j o x') (mem_univ x)
      have h₃ : (∑ x', Q j o x') ≤ ∑ j', ∑ x', Q j' o x' :=
        single_le_sum (fun j' _ => sum_nonneg fun x' _ => hQ j' o x') (mem_univ j)
      have h₄ : cutoffMismatch (total 0 o) (total d o) ≤ 1 := by
        unfold cutoffMismatch
        split <;> norm_num
      exact h₄.trans (h₁ ▸ h₂.trans h₃)
    · push Not at h
      have ht (i : ℕ) (hi : i ≤ d) : total 0 o = total i o := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have hi' : i < d := by omega
          refine (ih (by omega)).trans (repartition_binary_stage_conservation ⟨i,hi'⟩ _ _ fun x => ?_)
          have hzero := h ⟨i,hi'⟩ x
          by_contra! hn
          dsimp only [Q,cutoffMismatch,Fin.val_mk] at hzero
          rw [if_pos hn] at hzero
          norm_num at hzero
      simp only [ht d le_rfl,cutoffMismatch,ne_eq,not_true_eq_false,ite_false]
      exact sum_nonneg fun j _ => sum_nonneg fun x _ => hQ j o x
  calc
    _ ≤ ∑ o ∈ S, w o*(∑ j : Fin d, ∑ x : Fin d → Bool, Q j o x) :=
      sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (hp o) (hw o ho)
    _ = ∑ j : Fin d, ∑ x : Fin d → Bool, ∑ o ∈ S, w o*Q j o x := by
      simp only [mul_sum]
      rw [sum_comm (s := S) (t := (univ : Finset (Fin d)))]
      exact sum_congr rfl fun j _ => sum_comm ..
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d → Bool, P := sum_le_sum fun j _ => sum_le_sum fun x _ => hpair j x
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
        (repartition_binary_schedule_coverage d).1,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

end WindowTree
