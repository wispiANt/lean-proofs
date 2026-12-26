module

public import ChanPak.Counting
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-! Clear the incidence-poset recurrence by a denominator depending only on n and the
number of vertices b. The degree bound makes polynomially many samples sufficient. -/
open Polynomial
open scoped Classical
noncomputable section
namespace ChanPak.Counting

def lin (j c : ℕ) : ℚ[X] := C (j : ℚ) + C (c : ℚ) * X

def cut (b j a : ℕ) : ℚ[X] := ∏ c ∈ (Finset.range (b+1)).erase a, lin j c

def den (b : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => (∏ c ∈ Finset.range (b+1), lin (n+1) c) * den b n

variable {E V : Type} [Fintype V] [DecidableEq E]
variable (R : E → V → Prop)

def num (b : ℕ) : ℕ → Finset E → ℚ[X]
  | 0, _ => 1
  | n+1, S => cut b (n+1) (covered R S).card * ∑ e ∈ S, num b n (S.erase e)

theorem num_degree (b n : ℕ) (S : Finset E) :
    (num R b n S).natDegree ≤ (b+1)*n := by
  induction n generalizing S with
  | zero => simp [num]
  | succ n ih =>
    rw [num, Nat.mul_succ, add_comm (_ * n)]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_
      (natDegree_sum_le_of_forall_le _ _ fun e _ => ih (S.erase e)))
    unfold cut
    refine (natDegree_prod_le _ _).trans ?_
    have hl (j c : ℕ) : (lin j c).natDegree ≤ 1 := by
      unfold lin
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_)) <;> simp
    refine (Finset.sum_le_sum (fun c _ => hl (n+1) c)).trans ?_
    simpa using (Finset.card_le_card (Finset.erase_subset (covered R S).card (Finset.range (b+1))))

theorem sample (n : ℕ) (S : Finset E) (hs : S.card = n) (t : ℕ) :
    (num R (Fintype.card V) n S).eval (t : ℚ) =
      (den (Fintype.card V) n).eval (t : ℚ) * W R S t := by
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hs, W_empty]
    simp [num, den]
  | succ n ih =>
    have hS := Finset.card_pos.mp (hs ▸ Nat.succ_pos n : 0 < S.card)
    have hw := W_step R S hS t
    rw [hs] at hw
    have hc := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ (covered R S)))
    rw [num, eval_mul, eval_finsetSum, den, ← Finset.mul_prod_erase _ _ hc,
      eval_mul, eval_mul]
    have hl : (lin (n+1) (covered R S).card).eval (t : ℚ) =
        ((↑(n+1 : ℕ) : ℚ) + (covered R S).card * t) := by simp [lin]
    rw [hl, Finset.sum_congr rfl (fun e he => ih (S.erase e)
      (by rw [Finset.card_erase_of_mem he, hs]; rfl)), ← Finset.mul_sum, ← hw]
    unfold cut
    ring

theorem unique_num (S : Finset E) (p : ℚ[X])
    (hd : p.natDegree ≤ (Fintype.card V + 1)*S.card)
    (he : ∀ t : ℕ, t ≤ (Fintype.card V + 1)*S.card →
      p.eval (t : ℚ) = (den (Fintype.card V) S.card).eval (t : ℚ) * W R S t) :
    p = num R (Fintype.card V) S.card S := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun t : Fin ((Fintype.card V + 1)*S.card + 1) => (t.val : ℚ))
  · exact fun a b h => Fin.ext (Nat.cast_injective h)
  · intro i
    exact (he i.val (Nat.le_of_lt_succ i.isLt)).trans (sample R _ S rfl i.val).symm
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le hd (num_degree _ _ _ _))

end ChanPak.Counting
