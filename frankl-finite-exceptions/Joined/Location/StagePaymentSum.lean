module

public import Joined.Location.WeightedPath

@[expose] public section

namespace Location

open Filter Finset
open scoped Topology

/-- An error after multiplying each step by the number of steps has
the same bound after summing the actual gains. -/
theorem stage_sum_payment {ι : Type*} (S : Finset ι) (A E : ℝ) (gain : ι → ℝ)
    (hS : S.Nonempty) (hGain : ∀ i ∈ S, A-E ≤ (S.card:ℝ)*gain i) :
    A-E ≤ ∑ i ∈ S,gain i := by
  have h := sum_le_sum hGain
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hPos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  exact le_of_mul_le_mul_left h hPos

/-- A uniform lower stage estimate produces an eventual lower bound on
the whole payment with the specified little-o scale. -/
theorem stage_payment_limit {ι : ℕ → Type*} (S : (i : ℕ) → Finset (ι i))
    (A B : ℕ → ℝ) (gain : (i : ℕ) → ι i → ℝ)
    (hS : ∀ᶠ i in atTop, (S i).Nonempty)
    (hPay : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ j ∈ S i,
      A i-e*B i ≤ ((S i).card:ℝ)*gain i j) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, A i-e*B i ≤ ∑ j ∈ S i,gain i j := by
  intro e he
  filter_upwards [hS,hPay e he] with i hi hi'
  exact stage_sum_payment (S i) (A i) (e*B i) (gain i) hi hi'

/-- Pairing and rate errors give a lower bound after multiplying by the
number of steps. The nominal payment needs only a centered bound. -/
theorem stage_payment_with_rate_error (a b C e q : ℝ) (_hC : 0 ≤ C) (he : 0 ≤ e)
    (hq : 0 ≤ q) (hQ : |q-1| ≤ e) (hb : |b-a| ≤ e*C) (ha : |a| ≤ C) :
    a-(e*(q+1))*C ≤ q*b := by
  have h₁ : |(q-1)*a| ≤ e*C := by
    rw [abs_mul]
    exact mul_le_mul hQ ha (abs_nonneg _) he
  have h₂ : |q*(b-a)| ≤ q*(e*C) := by
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hb hq
  nlinarith only [neg_abs_le ((q-1)*a),neg_abs_le (q*(b-a)),h₁,h₂]

end Location

namespace Location

open Finset Filter
open scoped Topology

/-- Summing the two legs with normalized stage payments. -/
theorem two_leg_stage_payment (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (before after : ℕ → ℝ) (hJoin : before M = after 0) (c A B E : ℝ)
    (hLeft : ∀ j < M, A-E ≤ (M:ℝ)*(c*(before (j+1)-before j)))
    (hRight : ∀ j < N, B-E ≤ (N:ℝ)*(c*(after (j+1)-after j))) :
    A+B-2*E ≤ c*(after N-before 0) := by
  have h₁ := stage_sum_payment (range M) A E (fun j => c*(before (j+1)-before j))
    (card_pos.mp (by rwa [card_range])) (fun j hj => by simpa only [card_range] using hLeft j (mem_range.mp hj))
  have h₂ := stage_sum_payment (range N) B E (fun j => c*(after (j+1)-after j))
    (card_pos.mp (by rwa [card_range])) (fun j hj => by simpa only [card_range] using hRight j (mem_range.mp hj))
  rw [← mul_sum,sum_range_sub] at h₁ h₂
  linarith only [h₁,h₂,congrArg (fun x => c*x) hJoin]

end Location
