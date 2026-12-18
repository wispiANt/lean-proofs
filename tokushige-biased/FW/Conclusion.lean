module

public import FW.Base
public import FW.Product

@[expose] public section

/-! Equality in the critical sum, followed by product comparison and descent. -/
namespace FW
open Finset

theorem sharp_all (n : ℕ) (hn : 2 ≤ n) : Sharp n := by
  have h5 := from_ready (by decide : 2 ≤ 5) Five.ready
  rcases lt_or_ge n 5 with h|h
  · have h4 := predecessor (by decide : 2 ≤ 4) (by decide) h5
    have h3 := predecessor (by decide : 2 ≤ 3) (by decide) h4
    interval_cases n
    · exact predecessor hn (by decide) h3
    · exact h3
    · exact h4
  induction n, h using Nat.le_induction with
  | base => exact h5
  | succ n h ih => exact successor h (ih (by omega))

theorem endpoint_sum {n : ℕ} (hn : 2 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross F) (hne : ∀ i, (F i).Nonempty) :
    total (9/20) (fun i => mass P (F i)) ≤ 3 ∧
    (3 ≤ total (9/20) (fun i => mass P (F i)) → Extremal P F) := by
  let G := fun i => dual (F i)
  have hu : UnionBound (n-2) G := (cross_iff hn F).mp hc
  have hg : ∀ i, (G i).Nonempty := fun i => (hne i).image _
  have he (i) : mass Q (G i) = mass P (F i) := mass_dual _ _
  have hb := (sharp_all n hn).upper hu hg
  have ht := mean_transfer (by norm_num : (0:ℝ) < 9/20) (exponent_range n).1
    (fun i => mass_nonneg Q_pos.le Q_lt_one.le (G i)) hb
  simp only [← he]
  refine ⟨ht.1,fun hh => ?_⟩
  obtain ⟨a,ha,C,hC,h⟩ := sharp_all n hn G hu hg (ht.2 hh).ge
  have he' (i) : F i = dual (ball C a) := by rw [← h i]; exact (dual_dual _).symm
  interval_cases a
  · exact .inl ⟨C,hC,fun i => (he' i).trans (ball_dual C).1⟩
  exact .inr ⟨rfl,by have := card_finset_fin_le C; omega,C,hC,
    fun i => (he' i).trans (ball_dual C).2⟩

theorem endpoint_product {n : ℕ} (hn : 2 ≤ n) (F : Fin 3 → Family n) (hc : Cross F) :
    (∏ i, mass P (F i)) ≤ P^6 ∧ ((∏ i, mass P (F i)) = P^6 → Extremal P F) := by
  by_cases hne : ∀ i, (F i).Nonempty
  · have h := endpoint_sum hn F hc hne
    refine ⟨critical_product_of_sum h.1,fun he => h.2 ?_⟩
    let x := fun i => mass P (F i)/P^2
    have hx (i) : 0 ≤ x i := div_nonneg (mass_nonneg P_pos.le P_lt_one.le _) (sq_nonneg _)
    have hp := P_pos
    have he' : ∏ i, x i = 1 := by
      unfold x
      rw [prod_div_distrib,he,prod_const,card_univ,Fintype.card_fin,← pow_mul]
      exact div_self (pow_pos hp 6).ne'
    have ham := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 3 => (1:ℝ)/3)
      (fun i => x i ^ ((9:ℝ)/20)) (by intros; norm_num) (by simp)
      (fun i _ => Real.rpow_nonneg (hx i) _)
    simp only [← Real.rpow_mul (hx _), ← mul_sum] at ham
    rw [product_power x hx,he',Real.one_rpow] at ham
    change 3 ≤ ∑ i, x i ^ ((9:ℝ)/20)
    linarith
  push Not at hne
  obtain ⟨i,hi⟩ := hne
  have h := empty_row P_pos hi
  exact ⟨h.le,fun e => False.elim (h.ne e)⟩

end FW
