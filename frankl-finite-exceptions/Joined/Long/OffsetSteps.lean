module

public import Joined.Long.DisjointContraction
public import Joined.Long.FactorTraversal
public import Joined.Long.GroupMaximal
public import Joined.Long.StopSlice

@[expose] public section

/-! From the first stop to offset zero for a sum of fields with external factors, in `L¹`
(§33.5, steps 1 and 2). -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem telescope_int (g : ℤ → ℝ) (W : ℕ) {t : ℤ} (ht : |t| ≤ (W : ℤ)) :
    |g t - g 0| ≤ ∑ i ∈ Ioc (-(W : ℤ)) W, |g (i-1) - g i| := by
  have up (n : ℕ) : n ≤ W → |g n - g 0| ≤ ∑ i ∈ Ioc (0:ℤ) n, |g (i-1) - g i| := by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h : Ioc (0:ℤ) ((n+1 : ℕ) : ℤ) = insert ((n+1 : ℕ) : ℤ) (Ioc (0:ℤ) n) := by
        ext i; simp only [mem_insert, mem_Ioc]; push_cast; omega
      rw [h, sum_insert (by simp)]
      have e : (((n+1 : ℕ) : ℤ) - 1) = n := by push_cast; ring
      rw [e, abs_sub_comm (g n)]
      exact (abs_sub_le _ (g n) _).trans (add_le_add le_rfl (ih (by omega)))
  have down (n : ℕ) : n ≤ W → |g (-(n:ℤ)) - g 0| ≤ ∑ i ∈ Ioc (-(n:ℤ)) 0, |g (i-1) - g i| := by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h : Ioc (-((n+1 : ℕ) : ℤ)) 0 = insert (-(n:ℤ)) (Ioc (-(n:ℤ)) 0) := by
        ext i; simp only [mem_insert, mem_Ioc]; push_cast; omega
      rw [h, sum_insert (by simp)]
      have e : -((n+1 : ℕ) : ℤ) = -(n:ℤ) - 1 := by push_cast; ring
      rw [e]
      exact (abs_sub_le _ (g (-(n:ℤ))) _).trans (add_le_add le_rfl (ih (by omega)))
  have ht' := abs_le.mp ht
  rcases le_total 0 t with h | h
  · have h1 := up t.toNat (by omega)
    rw [Int.toNat_of_nonneg h] at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => by rw [mem_Ioc] at hi ⊢; omega) fun _ _ _ => abs_nonneg _)
  · have h1 := down (-t).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), neg_neg] at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => by rw [mem_Ioc] at hi ⊢; omega) fun _ _ _ => abs_nonneg _)

theorem expect_abs_le_sqrt {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    𝔼 x ∈ S, |f x| ≤ Real.sqrt (𝔼 x ∈ S, (f x)^2) := by
  refine Real.le_sqrt_of_sq_le ((sq_expect_le S _).trans_eq ?_)
  exact expect_congr rfl fun _ _ => sq_abs _

open Classical in
/-- The change of the fields from the stop to offset zero, where the stop is at most `V`. -/
theorem factor_to_center {a : Parameters} {b : Split a} {W V : ℕ} {R κ c₁ C S P : ℝ}
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hP : 0 < P) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (F : FactorFields a) (hF : F.Good b C κ S R) (c : Fin a.n → ℝ)
    (hc : ∀ x, |c x| ≤ C) (hV : V ≤ W) (T : ChainOrders b → ℤ) :
    𝔼 o : ChainOrders b, (if |T o| ≤ (V : ℤ) then
      |F.value b c P ((chainOfOrders o).row (T o)) - F.value b c P ((chainOfOrders o).row 0)|
        else 0) ≤ 2 * V * Real.sqrt (squareBudget C κ c₁ S R b.K P) := by
  obtain ⟨B, Γ, -, hΓ, hE⟩ := factor_envelopes hb hκ hc₁ hP hC hS F hF c hc
  let g (o : ChainOrders b) (i : ℤ) := F.value b c P ((chainOfOrders o).row i)
  have hstep (i : ℤ) (hi : i ∈ Ioc (-(V : ℤ)) V) :
      𝔼 o : ChainOrders b, |g o (i-1) - g o i| ≤ Real.sqrt (squareBudget C κ c₁ S R b.K P) := by
    have hi' := mem_Ioc.mp hi
    refine (expect_abs_le_sqrt _ _).trans (Real.sqrt_le_sqrt ?_)
    rw [expect_history (backwardChainHistory i)]
    refine (expect_le_expect fun o _ => ?_).trans ((le_abs_self _).trans
      ((abs_expect_le _ _).trans ((expect_abs_le_sqrt _ Γ).trans hΓ)))
    have := (hE i (by omega) (by omega) o).2
    rw [finite_history_unweighted_expect] at this
    convert this
  calc _ ≤ 𝔼 o : ChainOrders b, ∑ i ∈ Ioc (-(V : ℤ)) V, |g o (i-1) - g o i| := by
        refine expect_le_expect fun o _ => ?_
        split_ifs with h
        · exact telescope_int (g o) V h
        · exact sum_nonneg fun _ _ => abs_nonneg _
    _ = ∑ i ∈ Ioc (-(V : ℤ)) V, 𝔼 o : ChainOrders b, |g o (i-1) - g o i| := expect_sum_comm _ _ _
    _ ≤ _ := by
        refine (sum_le_card_nsmul _ _ _ hstep).trans_eq ?_
        rw [Int.card_Ioc, nsmul_eq_mul, show ((V:ℤ) - -(V:ℤ)).toNat = 2 * V by omega]
        push_cast; ring

/-- At offset zero the external factors may be taken at score zero. -/
theorem factor_at_zero {a : Parameters} {b : Split a} {W : ℕ} {R κ c₁ C S P X : ℝ}
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (F : FactorFields a) (hF : F.Good b C κ S R) (c : Fin a.n → ℝ)
    (hx : 𝔼 o : ChainOrders b, (score c ((chainOfOrders o).row 0) / P)^2 ≤ X^2) :
    𝔼 o : ChainOrders b, |F.value b c P ((chainOfOrders o).row 0) - F.constant -
      ∑ ν, F.weight ν * (F.factor ν 0 0 * F.group b ν ((chainOfOrders o).row 0))| ≤
      C * (C * (X * (4 * (C * S)))) := by
  have key (ν : Fin F.groups) := group_maximal hb hκ (F.field ν) (hF.room ν) (hF.center_zero ν)
  choose M hM0 hM hM' using key
  have hoff (o : ChainOrders b) : rowOffset b ((chainOfOrders o).row 0) = 0 :=
    row_offset_chain hb.m_le o (by have := hb.inner; omega) (by have := hb.inside; omega)
  let x (o : ChainOrders b) := score c ((chainOfOrders o).row 0) / P
  have hone (ν : Fin F.groups) : 𝔼 o : ChainOrders b, |x o| * |M ν o| ≤ X * (4 * (C * S)) := by
    have hMν : 𝔼 o : ChainOrders b, (M ν o)^2 ≤ (4 * (C * S))^2 :=
      (hM ν).trans (pow_le_pow_left₀ (mul_nonneg (by norm_num)
        (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (hF.deviation_le ν) (by norm_num)) 2)
    have h := expect_mul_sq_le_sq_mul_sq univ (fun o => |x o|) (fun o => |M ν o|)
    simp only [sq_abs] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul hx hMν (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hpt (o : ChainOrders b) : |F.value b c P ((chainOfOrders o).row 0) - F.constant -
      ∑ ν, F.weight ν * (F.factor ν 0 0 * F.group b ν ((chainOfOrders o).row 0))| ≤
      ∑ ν, F.weight ν * (C * (|x o| * |M ν o|)) := by
    unfold FactorFields.value
    rw [add_sub_cancel_left, ← sum_sub_distrib, hoff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (hF.weight_nonneg ν), ← mul_assoc C]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity))
      (hF.weight_nonneg ν)
    · simpa using hF.factor_lip ν (x o) 0 0
    · exact (hM' ν 0 (by simp) o).trans (le_abs_self _)
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum (g := fun ν => F.weight ν * (C * (X * (4 * (C * S))))) fun ν _ => ?_).trans ?_
  · rw [← mul_expect, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hone ν) hC) (hF.weight_nonneg ν)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hF.weight_sum (by positivity)

end WindowLong
