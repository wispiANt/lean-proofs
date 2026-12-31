module

public import AlonThree.BuildFrame

@[expose] public section

/-! # Physical counts for the assembled frame -/
namespace AlonThree.Plan
open Finset Descent Rise

variable {c p q p' q' : ℝ} {v b C τ y n z : ℕ} {a : Stage c v}

abbrev Result.order (child : Result a p q y n z) :=
  Fintype.card (Frame.Site child.X child.P a.V)

theorem Result.order_eq (child : Result a p q y n z) :
    child.order = Fintype.card child.P * Fintype.card a.V + Fintype.card child.X := by
  unfold order Frame.Site
  rw [Fintype.card_sum,Fintype.card_sigma,sum_const,card_univ,smul_eq_mul,add_comm]

variable (step : Stage.Step b C a) (child : Result step.next p' q' y n z) (j : Inner step p)
    (u : Setup b v τ child.X child.col (Fintype.card child.P) step.next.loss)

abbrev Out := Frame.Site
  (Outside (u.K × child.X) (send u.roster) (Fintype.card child.P) step.next.V)
  (Slot (send u.roster) (Fintype.card child.P)) j.Y

abbrev Rem := Slot (send u.roster) (Fintype.card child.P) × j.Q

noncomputable abbrev order₀ := Fintype.card (Frame.Site (Out step child j u) (Rem step child j u) a.V)

theorem out_card : Fintype.card (Out step child j u) =
    Fintype.card u.K * Fintype.card child.X +
    (send u.roster).card * Fintype.card child.P * Fintype.card step.next.V +
    (2^τ - (send u.roster).card) * Fintype.card child.P * Fintype.card j.Y := by
  unfold Out Frame.Site Outside
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,outer_card,
    Fintype.card_sigma,sum_const,card_univ,smul_eq_mul,slot_card,u.units]

theorem order₀_eq : order₀ step child j u =
    2^τ * Fintype.card child.P * Fintype.card step.next.V +
      Fintype.card u.K * Fintype.card child.X := by
  unfold order₀ Frame.Site
  rw [Fintype.card_sum,Fintype.card_sigma,sum_const,card_univ,smul_eq_mul]
  unfold Out Rem
  rw [Frame.open_order j.e]
  unfold Outside
  rw [Fintype.card_sum,Fintype.card_prod,outer_card,slot_card,add_assoc,← add_mul,
    ← add_mul,Nat.add_sub_of_le (card_le_univ _),u.units,add_comm]

theorem counts (hc : 2000000*(b+1) ≤ C) (ht : 10*v ≤ τ) :
    2^τ * child.order ≤ order₀ step child j u ∧
    order₀ step child j u * 2^(25*Setup.r b v) ≤
      2^τ * child.order * (2^(25*Setup.r b v)+1) ∧
    order₀ step child j u ≤ Fintype.card (Out step child j u) * 2^(2*v) ∧
    Fintype.card (Out step child j u) * 2^((v+1)/2) ≤ order₀ step child j u := by
  have hv : 4 ≤ v := by
    by_contra! h
    exact (by decide : ¬ (32:ℕ) ≤ 2^4)
      ((a.wide.trans a.size).trans (Nat.pow_le_pow_right (by decide) h.le))
  have small : 50*Setup.r b v ≤ (C*v+1)/2 := by
    have h := Nat.mul_le_mul_right v hc
    rw [show 2000000*(b+1)*v = 100*Setup.r b v by unfold Setup.r; ring] at h
    omega
  refine size_bounds hv (Nat.le_mul_of_pos_left _ (by positivity)) ?_ ?_
    child.order_eq ?_ j.fraction (order₀_eq step child j u) (out_card step child j u)
  · rw [u.indices,pow_add]
  · rw [u.senders,← pow_add,Nat.sub_add_cancel ht]
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)).trans child.few

theorem counts_real (hc : 2000000*(b+1) ≤ C) (ht : 10*v ≤ τ) :
    (order₀ step child j u : ℝ) ≤ 2^(τ+1) * child.order := by
  have h := (counts step child j u hc ht).2.1
  have pos : 0 < (2:ℕ)^(25*Setup.r b v) := by positivity
  have bound : order₀ step child j u ≤ 2^(τ+1) * child.order := by
    apply Nat.le_of_mul_le_mul_right _ pos
    refine h.trans ?_
    rw [pow_succ 2 τ, mul_right_comm _ 2, mul_assoc _ 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast bound

end AlonThree.Plan
