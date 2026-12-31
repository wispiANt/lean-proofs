module
public import AsymmetricCovering.SupportIsolation
import Mathlib.Tactic.Ring

/-! Liu Lemma 4.1 with explicit numeric hypotheses. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {I H J : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Fintype H]

def meanBound (M R h : ℕ) : ℝ :=
  ((M.choose R : ℝ) / h) * (1 - (R : ℝ) * (M-1).choose (R-1) / h)

theorem matching_expectation {R : ℕ} (hr : 0 < R) (y : H) :
    meanBound (Fintype.card I) R (Fintype.card H) ≤
      avg (fun x : I → H => (size R y x : ℝ)) := by
  let p : ℝ := 1 / Fintype.card H
  let D := R * (Fintype.card I - 1).choose (R-1)
  let c := fun (s : Finset I) (x : I → H) =>
    marked y s x - ∑ t ∈ neighbors R s, marked y s x * marked y t x
  have hs (s : Finset I) (hs : s ∈ univ.powersetCard R) :
      p - D * p^2 ≤ avg (c s) := by
    have hc := (mem_powersetCard.mp hs).2
    have hn : s.Nonempty := card_pos.mp (hc.symm ▸ hr)
    have he (t : Finset I) (ht : t ∈ neighbors R s) :
        avg (fun x => marked y s x * marked y t x) = p^2 := by
      obtain ⟨ht1,ht2,_⟩ := mem_filter.mp ht
      exact marked_pair y s t hn (hc.trans (mem_powersetCard.mp ht1).2.symm) ht2
    unfold c
    rw [avg_sub,marked_mean y s hn,avg_sum _ (fun t x => marked y s x * marked y t x),
      sum_congr rfl he,sum_const,nsmul_eq_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (neighbors_bound R s hc)) (sq_nonneg p)) _
  have h := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,← avg_sum] at h
  apply le_trans _ (h.trans (avg_le (total_charge R y)))
  unfold meanBound D p
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

variable [Fintype J]

theorem labels {R q : ℕ} (hr : 0 < R) (hj : Fintype.card J = q+1) (u b : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (q : ℝ) + b ≤ meanBound (Fintype.card I) R (Fintype.card H))
    (hs : Fintype.card H * Real.exp (Fintype.card I * u^2 - u * b) < 1) :
    ∃ (a : I → H) (S : H → J → Finset I),
      (∀ y j, ∑ i : S y j, a i = y) ∧
      (∀ y j k i, i ∈ S y j → i ∈ S y k → j = k) ∧
      (∀ y j, (S y j).card = R) :=
  supports_of_mean R hj u b hu hu' (fun y => hm.trans (matching_expectation hr y)) hs

end
end AsymmetricCovering.Liu
