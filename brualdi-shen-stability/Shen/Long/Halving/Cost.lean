module

public import Shen.Long.Halving.Color
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset

variable {I X : Type} [Fintype I] [Fintype X] {d : ℕ}
variable {F : Bool → I → Equiv.Perm X} {v : Edge I X → Fin d → ℝ}
variable {B S : Finset (Edge I X)} {f : Edge I X → ℝ}

theorem Choice.free (h : Choice F v B S f) : Free F S := by
  intro e he hn
  obtain ⟨a,b⟩ := (h.mem e).mp he
  obtain ⟨c,d⟩ := (h.mem _).mp hn
  linarith [h.color.alternate e a c]

theorem Choice.deletion (h : Choice F v B S f) (j : Fin d) :
    (∑ e, v e j) / 2 = (∑ e ∈ S, v e j) + ∑ e ∈ B, f e * v e j := by
  classical
  rw [← h.color.half, ← sum_add_sum_compl B]
  have he : ∑ e ∈ Bᶜ, f e * v e j = ∑ e ∈ S, v e j := by
    rw [← sum_subset (s₁ := S) (s₂ := Bᶜ)
      (fun e he => mem_compl.mpr ((h.mem e).mp he).1) (f := fun e => f e * v e j)
      (fun e he hn => by
        have hz := (h.color.binary e (mem_compl.mp he)).resolve_right
          (fun heq => hn ((h.mem e).mpr ⟨mem_compl.mp he,heq⟩))
        rw [hz,zero_mul])]
    exact sum_congr rfl fun e he => by rw [((h.mem e).mp he).2,one_mul]
  rw [he,add_comm]

private theorem abs_budget {A : Type} (P : Finset A) (u : A → Fin d → ℝ)
    (b : A → ℝ) (h : ∀ a ∈ P, ∑ j, |u a j| ≤ b a) :
    ∑ j, |∑ a ∈ P, u a j| ≤ ∑ a ∈ P, b a := by
  refine le_trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  exact sum_le_sum h

/-- Each possible edge has tracked ℓ¹ norm at most one. The total error
includes the new edges and the fractional losses, with opposite signs. -/
theorem replacement (w : I → X → X → Fin d → ℝ)
    (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1)
    (h : Choice F (fun e => w e.2.1 e.2.2 (dst F e)) B S f) :
    ∃ G : I → Equiv.Perm X,
      ∑ j, |(∑ a : I × X, w a.1 a.2 (G a.1 a.2) j) -
        (∑ e : Edge I X, w e.2.1 e.2.2 (dst F e) j) / 2| ≤ (B.card : ℝ) := by
  classical
  obtain ⟨G,hG⟩ := complete F S h.free
  refine ⟨G,?_⟩
  let A := S.image Prod.snd
  let u := fun a : I × X => w a.1 a.2 (G a.1 a.2)
  let v := fun e : Edge I X => w e.2.1 e.2.2 (dst F e)
  have eq (j) : ∑ a ∈ A, u a j = ∑ e ∈ S, v e j := by
    unfold A
    rw [sum_image (tails F h.free)]
    exact sum_congr rfl fun e he => by simp [u,v,hG e he]
  have loss := abs_budget B (fun e j => f e * v e j) f (fun e _ => by
    simp only [abs_mul, abs_of_nonneg (h.color.nonneg e), ← mul_sum]
    exact mul_le_of_le_one_right (h.color.nonneg e) (hw e.2.1 e.2.2 (dst F e)))
  have gain := abs_budget Aᶜ u (fun _ => 1) (fun a _ => hw _ _ _)
  have ca : A.card = S.card := card_image_of_injOn (tails F h.free)
  have cc : ((Aᶜ.card : ℕ) : ℝ) = (Fintype.card (I × X) : ℝ) - S.card := by
    rw [eq_sub_iff_add_eq, ← ca, ← Nat.cast_add, add_comm, card_add_card_compl]
  rw [sum_const,nsmul_eq_mul,mul_one,cc] at gain
  refine le_trans ?_ ((add_le_add loss gain).trans h.cost)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  change |(∑ a, u a j) - (∑ e, v e j) / 2| ≤ _
  rw [← sum_add_sum_compl A, eq j, h.deletion j]
  change |(_ + _) - ((∑ e ∈ S, v e j) + _)| ≤ _
  rw [add_sub_add_left_eq_sub,add_comm]
  exact abs_sub _ _

end BrualdiShen.Long.Halving
