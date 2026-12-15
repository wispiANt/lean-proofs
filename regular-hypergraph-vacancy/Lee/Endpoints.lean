module

public import Lee.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Finset

variable {α : Type} [DecidableEq α] {H P : Finset (Finset α)}

/-- All endpoints in a fixed good family extending P. -/
def above (F : Finset (Finset (Finset α))) (P : Finset (Finset α)) :=
  F.filter (P ⊆ ·)

lemma first_edge {F : Finset (Finset (Finset α))} {m : ℕ}
    (hf : ∀ M ∈ F, M ∈ matchings H ∧ M.card = m) (r : ℕ) (hp : P.card + r = m) :
    ∑ e ∈ residual H P, ((above F (insert e P)).card : ℝ) =
      r * ((above F P).card : ℝ) := by
  calc
    _ = ∑ e ∈ residual H P, ∑ M ∈ above F P, if e ∈ M then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      have he : above F (insert e P) = (above F P).filter (e ∈ ·) := by
        ext M
        simp [above, insert_subset_iff, and_assoc, and_comm, and_left_comm]
      simp [he]
    _ = ∑ _M ∈ above F P, (r : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M hM
      obtain ⟨hm, hs⟩ := mem_filter.mp hM
      obtain ⟨ht, hc⟩ := hf M hm
      have he : (residual H P).filter (· ∈ M) = M \ P := by
        ext e
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨hr, hem⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨hem, (mem_sdiff.mp (mem_filter.mp hr).1).2⟩
        · exact mem_filter.mpr ⟨(mem_matchings.mp (restrict ht hs)).1 h, (mem_sdiff.mp h).1⟩
      rw [← sum_filter, he]
      simp [card_sdiff_of_subset hs, hc, ← hp]
    _ = _ := by simp [mul_comm]

lemma next_matching (hp : P ∈ matchings H) {e : Finset α} (he : e ∈ residual H P) :
    insert e P ∈ matchings H ∧ (insert e P).card = P.card + 1 := by
  have h : ({e} : Finset (Finset α)) ∈ matchings (residual H P) :=
    mem_matchings.mpr (by simp [he])
  exact ⟨by simpa [union_comm] using (extend hp h).1,
    card_insert_of_notMem (mem_sdiff.mp (mem_filter.mp he).1).2⟩

/-- The product is indexed by the number of steps remaining. -/
noncomputable def factor (L : ℕ → ℝ) (r : ℕ) :=
  ∏ j ∈ range r, L (j+1) / ((j : ℝ)+1)

/-- Deterministic endpoint estimate. A shifted energy X = E + S turns an
affine drift into a multiplicative drift. No bound on bad children is needed. -/
theorem endpoint_bound (X : Finset (Finset α) → ℝ) (L : ℕ → ℝ)
    (m : ℕ) {A T : ℝ} (ha : 1 ≤ A) (ht : 0 < T)
    (hx : ∀ P ∈ matchings H, 0 ≤ X P) (hl : ∀ j, 0 ≤ L j)
    (step : ∀ P ∈ matchings H, ∀ r : ℕ, P.card + (r+1) = m → X P < T →
      L (r+1) ≤ (residual H P).card ∧
      ∑ e ∈ residual H P, X (insert e P) ≤ (residual H P).card * (A * X P))
    (r : ℕ) (hp : P ∈ matchings H) (hm : P.card + r = m) :
    (1 - A ^ r * X P / T) * factor L r ≤
      ((above ((matchings H).filter fun M => M.card = m ∧ X M ≤ T) P).card : ℝ) := by
  let F := (matchings H).filter fun M => M.card = m ∧ X M ≤ T
  have hf : ∀ M ∈ F, M ∈ matchings H ∧ M.card = m := fun M h =>
    ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  change _ ≤ ((above F P).card : ℝ)
  induction r generalizing P with
  | zero =>
    simp only [factor, range_zero, prod_empty, mul_one, pow_zero, one_mul]
    by_cases h : X P ≤ T
    · have hmem : P ∈ above F P := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hp, by simpa using hm, h⟩, Subset.rfl⟩
      have hc : 1 ≤ (above F P).card := card_pos.mpr ⟨_, hmem⟩
      exact (sub_le_self _ (div_nonneg (hx P hp) ht.le)).trans (by exact_mod_cast hc)
    · exact (sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_ge h))).trans (Nat.cast_nonneg _)
  | succ r ih =>
    have hfac : 0 ≤ factor L r :=
      prod_nonneg fun j _ => div_nonneg (hl _) (by positivity)
    rw [show factor L (r+1) = factor L r * (L (r+1) / (r+1 : ℝ)) from prod_range_succ _ _]
    by_cases h : 0 < 1 - A ^ (r+1) * X P / T
    · have hsmall : X P < T :=
        lt_of_le_of_lt (le_mul_of_one_le_left (hx P hp) (one_le_pow₀ ha))
          ((div_lt_one ht).mp (sub_pos.mp h))
      obtain ⟨hc, hd⟩ := step P hp r hm hsmall
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ↑(r+1 : ℕ) by positivity)
      rw [← first_edge hf _ hm]
      refine le_trans ?_ (sum_le_sum fun e he =>
        ih (next_matching hp he).1 (by rw [(next_matching hp he).2]; omega))
      rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      simp_rw [div_eq_mul_inv _ T]
      rw [← sum_mul, ← mul_sum]
      calc
        _ = (L (r+1) * (1 - A ^ (r+1) * X P / T)) * factor L r := by
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hfac
          refine (mul_le_mul_of_nonneg_right hc h.le).trans ?_
          have hb := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (pow_nonneg (by linarith : 0 ≤ A) r)) ht.le
          simp only [div_eq_mul_inv] at hb
          rw [pow_succ, div_eq_mul_inv]
          linarith only [hb]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
        (mul_nonneg hfac (div_nonneg (hl _) (by positivity)))).trans (Nat.cast_nonneg _)

end Lee
