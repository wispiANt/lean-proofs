module

public import AlonThree.Amplify

@[expose] public section

/-!
# Exponent budgets for the amplification step

A natural exponent z encodes the failure exponent n / 2^z. The terminal
exponent can be rounded up. Here s is the logarithm of the number of
schedules, and τ the logarithm of the number of units.
-/

namespace AlonThree.Amplify
open Real

def nextZ (v s z : ℕ) := 2000 * v^2 + (z - s)

variable {v s z τ r : ℕ} {n N : ℝ}

theorem transfer (hn : n ≤ 2^(τ+1) * N) (hp : 0 ≤ N)
    {a b d e : ℕ} (budget : a + τ + 1 + e ≤ b + d) :
    2^a * (n / 2^d) ≤ 2^b * (N / 2^e) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2^a * (2^(τ+1) * N) * 2^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
    _ = 2^(a+τ+1+e) * N := by simp only [pow_add]; ring
    _ ≤ 2^(b+d) * N := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) budget) hp
    _ = _ := by rw [pow_add]; ring

/-- The negative exponent from the schedules covers twice the target. -/
theorem schedule_budget (hv : 1 ≤ v) (hn : n ≤ 2^(τ+1) * N)
    (hn₀ : 0 ≤ n) (hp : 0 ≤ N) :
    2 * (n / 2^(nextZ v s z)) ≤
      2^s * 2^(τ - 1000*v^2) * (N / 2^z) / 3 := by
  have hv' : 1 ≤ v^2 := Nat.one_le_pow 2 v hv
  have h := transfer hn hp (a := 3) (b := s + (τ - 1000*v^2))
    (d := nextZ v s z) (e := z) (by unfold nextZ; omega)
  rw [pow_add] at h
  have : 0 ≤ n / 2^(nextZ v s z) := by positivity
  linarith only [h, this]

/-- The budget for spoiled lists. The list count is at most 2^(τ+2r+2).
The child order lower bound pays for the union over all subsets. -/
theorem spoil_budget (hv : 1 ≤ v) (hn : n ≤ 2^(τ+1) * N)
    (hp : 2^(1001*v^2 + 2*r + 3) ≤ N)
    {k : ℝ} (hk : k ≤ 2^(τ + 2*r + 2)) :
    k - 2^(τ-1000*v^2) * (N / 2^(v^2)) ≤ -(n / 2^(1500*v^2)) := by
  have hv' : 1 ≤ v^2 := Nat.one_le_pow 2 v hv
  let h := τ - 1000*v^2
  have hN : 0 ≤ N := le_trans (by positivity) hp
  have hn' := transfer hn hN (a := 1) (b := h) (d := 1500*v^2) (e := v^2)
    (by unfold h; omega)
  have hk' : 2*k ≤ 2^h * (N / 2^(v^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * 2^(τ+2*r+2) * 2^(v^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity)
      _ = (2:ℝ)^(τ+2*r+2+1+v^2) := by rw [pow_add _ _ (v^2), pow_succ' _ (τ+2*r+2)]
      _ ≤ 2^(h+(1001*v^2 + 2*r + 3)) :=
        pow_le_pow_right₀ (by norm_num) (by unfold h; omega)
      _ ≤ 2^h * N := by rw [pow_add]; exact mul_le_mul_of_nonneg_left hp (by positivity)
  change k - 2^h * (N / 2^(v^2)) ≤ _
  linarith only [hk', hn']

theorem spoil_target (hv : 1 ≤ v) (hn : 0 ≤ n) :
    2 * (n / 2^(nextZ v s z)) ≤ n / 2^(1500*v^2) := by
  have hv' : 1 ≤ v^2 := Nat.one_le_pow 2 v hv
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm 2 n, mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (by unfold nextZ; omega)) hn

/-- A child exponent large enough to dominate both menu size and the
logarithm of the unit count satisfies the local probability estimates. -/
theorem local_budget {W : ℕ} {child : ℝ} (hw : 6*W+2 ≤ 2^z)
    (ht : 6*τ ≤ 2^z) (hc : 2^z ≤ child) :
    2 * (3 * (W : ℝ) + 1) ≤ child ∧ (2:ℝ)^τ ≤ exp (child / 6) := by
  have hw' : 6 * (W:ℝ) + 2 ≤ 2^z := by exact_mod_cast hw
  have ht' : 6 * (τ:ℝ) ≤ 2^z := by exact_mod_cast ht
  exact ⟨by linarith, (two_pow_le_exp τ).trans (exp_le_exp.mpr (by linarith))⟩

/-- Lower bound on the new exponent, allowing the next descent. -/
theorem lower_budget (hn : 2^τ * N ≤ n) (ht : 2000*v^2 + 2*v ≤ τ)
    (hc : 1 ≤ N / 2^z) :
    2^(2*v) ≤ n / 2^(nextZ v s z) := by
  rw [le_div_iff₀ (by positivity), ← pow_add]
  rw [le_div_iff₀ (by positivity), one_mul] at hc
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*v + nextZ v s z ≤ τ + z by unfold nextZ; omega))
    (by rw [pow_add]; exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hn)

/-- In the tail bound the list length is at least N/2^a and the deviation
at least 1/2^b. A quadratic exponent absorbs the two linear losses. -/
theorem tail_budget {len δ : ℝ} {a b : ℕ} (hn : 0 ≤ N)
    (hl : N / 2^a ≤ len) (hd : 1 / 2^b ≤ δ) (hv : a + 2*b ≤ v^2) :
    exp (-(len * δ^2)) ≤ exp (-(N / 2^(v^2))) := by
  rw [exp_le_exp, neg_le_neg_iff]
  calc
    _ ≤ N / 2^(a + 2*b) := div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_right₀ (by norm_num) hv)
    _ = N / 2^a * (1 / 2^b)^2 := by
      rw [pow_add, mul_comm 2 b, pow_mul, div_pow, one_pow, div_mul_div_comm, mul_one]
    _ ≤ _ := mul_le_mul hl (pow_le_pow_left₀ (by positivity) hd 2)
      (by positivity) (le_trans (by positivity) hl)

theorem physical_spoil {C Ω : Type} [Fintype C] [Fintype Ω] [DecidableEq C] [DecidableEq Ω]
    (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (E : C → Finset Ω)
    (hE : ∀ c, ∑ w ∈ E c, p c w ≤ exp (-(N / 2^(v^2))))
    (hv : 1 ≤ v) (hn : n ≤ 2^(τ+1) * N) (hn₀ : 0 ≤ n)
    (hN : 2^(1001*v^2 + 2*r + 3) ≤ N)
    (hk : (Fintype.card C : ℝ) ≤ 2^(τ + 2*r + 2)) :
    ∑ w ∈ many (2^(τ-1000*v^2)) E, weight p w ≤ exp (-(2 * (n / 2^(nextZ v s z)))) := by
  refine (spoil p hp ht E hE _).trans (exp_le_exp.mpr ?_)
  push_cast
  exact (spoil_budget hv hn hN hk).trans (neg_le_neg (spoil_target hv hn₀))

end AlonThree.Amplify
