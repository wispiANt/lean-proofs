module

public import FixedProof.Exchange.NoiseEnergy
public import FixedProof.Exchange.Transpositions

@[expose] public section

/-! Averaging the energy of a matching over an independent label order. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

theorem uniform_label_sum {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (H : α → ℝ) :
    (Fintype.card α : ℝ) * EE (fun s : Equiv.Perm α => H (s a)) = ∑ x, H x := by
  have same (x : α) : EE (fun s : Equiv.Perm α => H (s x)) =
      EE (fun s : Equiv.Perm α => H (s a)) := by
    have e := EΩ_perm (Equiv.mulRight (Equiv.swap a x)) (fun s => H (s a))
    change EE (fun s : Equiv.Perm α => H ((s * Equiv.swap a x) a)) = EE (fun s : Equiv.Perm α => H (s a)) at e
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using e
  calc
    _ = ∑ x : α, EE (fun s : Equiv.Perm α => H (s x)) := by
      simp only [same, sum_const, card_univ, nsmul_eq_mul]
    _ = EE (fun s : Equiv.Perm α => ∑ x, H (s x)) := (EE_sum _ _).symm
    _ = _ := by
      have e (s : Equiv.Perm α) : ∑ x, H (s x) = ∑ x, H x :=
        sum_equiv s (fun _ => by simp) fun _ _ => rfl
      simp only [e, EE_const]

theorem uniform_pair_sum {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (H : α → α → ℝ) (diag : ∀ x, H x x = 0) :
    (Fintype.card α : ℝ) * (Fintype.card α - 1) *
      EE (fun s : Equiv.Perm α => H (s a) (s b)) = ∑ x, ∑ y, H x y := by
  have count : (((univ : Finset α).erase a).card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩)]
    norm_num
  have same (x : α) (hx : x ∈ (univ : Finset α).erase a) :
      EE (fun s : Equiv.Perm α => H (s a) (s x)) =
        EE (fun s : Equiv.Perm α => H (s a) (s b)) := by
    have hax := (mem_erase.1 hx).1.symm
    have e := EΩ_perm (Equiv.mulRight (Equiv.swap b x)) (fun s => H (s a) (s b))
    change EE (fun s : Equiv.Perm α => H ((s * Equiv.swap b x) a) ((s * Equiv.swap b x) b)) =
      EE (fun s : Equiv.Perm α => H (s a) (s b)) at e
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab hax] using e
  have e (s : Equiv.Perm α) : ∑ x ∈ (univ : Finset α).erase a, H (s a) (s x) =
      ∑ x, H (s a) x := by
    calc
      _ = (∑ x, H (s a) (s x)) := by
        have z := sum_erase_add univ (fun x => H (s a) (s x)) (mem_univ a)
        rw [diag, add_zero] at z
        exact z
      _ = _ := sum_equiv s (fun _ => by simp) fun _ _ => rfl
  have aux : ((Fintype.card α : ℝ) - 1) *
      EE (fun s : Equiv.Perm α => H (s a) (s b)) =
      EE (fun s : Equiv.Perm α => ∑ y, H (s a) y) := by
    rw [← count, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl same, ← EE_sum]
    simp only [e]
  rw [mul_assoc, aux]
  exact uniform_label_sum a (fun x => ∑ y, H x y)

end Exchange
