module

public import LargeN.CoverDefs

@[expose] public section

/-! # The random process with the stopping rule (proof of `SpreadRunStmt`) -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

/-- The probability that `b` is still used from step `i` on. -/
def srRem {E : Type} (N : ℕ) (q : ℕ → E → ℝ) (i : ℕ) (b : E) : ℝ := ∑ k ∈ Ico i N, q k b

/-- The potential of a test set `T` with limit `L`, when the set `A` is used. -/
def srY {E : Type} (N : ℕ) (q : ℕ → E → ℝ) (L : ℝ) (i : ℕ) (A T : Finset E) : ℝ :=
  2 ^ #(A ∩ T) * (Real.exp (∑ b ∈ T, srRem N q i b) * Real.exp (-L * Real.log 2))

/-- The potential of a forbidden set `J`. -/
def srJ {E : Type} (N : ℕ) (q : ℕ → E → ℝ) (i : ℕ) (A J : Finset E) : ℝ :=
  ∏ b ∈ J, ((if b ∈ A then 1 else 0) + srRem N q i b)

variable {S E : Type} {N : ℕ} {q : ℕ → E → ℝ}

lemma srRem_nonneg (hq : ∀ i b, 0 ≤ q i b) (i : ℕ) (b : E) : 0 ≤ srRem N q i b :=
  sum_nonneg fun k _ => hq k b

lemma srRem_succ {i : ℕ} (hi : i < N) (b : E) : srRem N q i b = q i b + srRem N q (i + 1) b :=
  sum_eq_sum_Ico_succ_bot hi _

lemma srY_nonneg (L : ℝ) (i : ℕ) (A T : Finset E) : 0 ≤ srY N q L i A T := by
  unfold srY; positivity

lemma srJ_nonneg (hq : ∀ i b, 0 ≤ q i b) (i : ℕ) (A J : Finset E) : 0 ≤ srJ N q i A J :=
  prod_nonneg fun b _ => add_nonneg (by split_ifs <;> norm_num) (srRem_nonneg hq i b)

/-- Potential below one means that the limit is not reached. -/
lemma srY_good (hq : ∀ i b, 0 ≤ q i b) {L : ℝ} {i : ℕ} {A T : Finset E}
    (h : srY N q L i A T < 1) : (#(A ∩ T) : ℝ) < L := by
  have h2 : (2 : ℝ) ^ #(A ∩ T) = Real.exp (#(A ∩ T) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [srY, h2, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff] at h
  have h4 : 0 ≤ ∑ b ∈ T, srRem N q i b := sum_nonneg fun b _ => srRem_nonneg hq i b
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra! h6
  nlinarith [mul_nonneg (sub_nonneg.2 h6) hl.le]

/-- The average of the potential of a test set does not increase. -/
lemma srY_move {i : ℕ} (hi : i < N) (L : ℝ) (F : Finset S) (A : S → Finset E) (A₀ T : Finset E)
    (h1 : ∀ s ∈ F, #((A s \ A₀) ∩ T) ≤ 1)
    (h2 : ∀ b, (#{s ∈ F | b ∈ A s \ A₀} : ℝ) ≤ q i b * #F) :
    ∑ s ∈ F, srY N q L (i + 1) (A s) T ≤ #F * srY N q L i A₀ T := by
  have h3 : ∀ s ∈ F, (2 : ℝ) ^ #(A s ∩ T) ≤
      2 ^ #(A₀ ∩ T) * (1 + ∑ b ∈ T, if b ∈ A s \ A₀ then 1 else 0) := by
    intro s hs
    have e : (∑ b ∈ T, if b ∈ A s \ A₀ then (1 : ℝ) else 0) = #((A s \ A₀) ∩ T) := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm]
    have c : #(A s ∩ T) ≤ #(A₀ ∩ T) + #((A s \ A₀) ∩ T) := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_inter, mem_sdiff] at hx ⊢
      tauto
    rw [e]
    refine (pow_le_pow_right₀ (by norm_num) c).trans ?_
    rw [pow_add]
    gcongr
    have := h1 s hs
    interval_cases #((A s \ A₀) ∩ T) <;> norm_num
  have h4 : ∑ s ∈ F, (2 : ℝ) ^ #(A s ∩ T) ≤
      2 ^ #(A₀ ∩ T) * (#F * Real.exp (∑ b ∈ T, q i b)) := by
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
    gcongr
    have h5 : ∑ b ∈ T, ∑ s ∈ F, (if b ∈ A s \ A₀ then (1 : ℝ) else 0) ≤
        (∑ b ∈ T, q i b) * #F := by
      rw [sum_mul]
      exact sum_le_sum fun b _ => by rw [sum_boole]; exact h2 b
    nlinarith [Real.add_one_le_exp (∑ b ∈ T, q i b), (Nat.cast_nonneg #F : (0 : ℝ) ≤ _)]
  simp only [srY]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
  simp only [srRem_succ hi, sum_add_distrib, Real.exp_add]
  ring

/-- The average of the potential of a forbidden set does not increase. -/
lemma srJ_move (hq : ∀ i b, 0 ≤ q i b) {i : ℕ} (hi : i < N) (F : Finset S) (A : S → Finset E)
    (A₀ J : Finset E) (h1 : ∀ s ∈ F, A₀ ⊆ A s)
    (h2 : ∀ J' ⊆ J, (#{s ∈ F | J' ⊆ A s \ A₀} : ℝ) ≤ (∏ b ∈ J', q i b) * #F) :
    ∑ s ∈ F, srJ N q (i + 1) (A s) J ≤ #F * srJ N q i A₀ J := by
  set c : E → ℝ := fun b => (if b ∈ A₀ then 1 else 0) + srRem N q (i + 1) b with hc
  have hc0 : ∀ b, 0 ≤ c b := fun b =>
    add_nonneg (by split_ifs <;> norm_num) (srRem_nonneg hq _ b)
  have e1 : ∀ s ∈ F, srJ N q (i + 1) (A s) J =
      ∑ J' ∈ J.powerset, (if J' ⊆ A s \ A₀ then 1 else 0) * ∏ b ∈ J \ J', c b := by
    intro s hs
    have : srJ N q (i + 1) (A s) J = ∏ b ∈ J, ((if b ∈ A s \ A₀ then 1 else 0) + c b) := by
      refine prod_congr rfl fun b _ => ?_
      have := @h1 s hs b
      by_cases h : b ∈ A₀ <;> by_cases h' : b ∈ A s <;> simp_all
    rw [this, prod_add]
    refine sum_congr rfl fun J' _ => ?_
    rw [prod_boole]
    rfl
  have e2 : srJ N q i A₀ J = ∑ J' ∈ J.powerset, (∏ b ∈ J', q i b) * ∏ b ∈ J \ J', c b := by
    rw [← prod_add]
    refine prod_congr rfl fun b _ => ?_
    rw [srRem_succ hi, hc]; ring
  rw [sum_congr rfl e1, e2, sum_comm, mul_sum]
  refine sum_le_sum fun J' hJ' => ?_
  rw [← sum_mul, sum_boole, ← mul_assoc, mul_comm (#F : ℝ)]
  exact mul_le_mul_of_nonneg_right (h2 J' (mem_powerset.1 hJ')) (prod_nonneg fun b _ => hc0 b)

/-- The start value for a test set. -/
lemma srY_start (hq : ∀ i b, 0 ≤ q i b) {ψ t : ℝ} (hψ : ∀ b, ∑ i ∈ range N, q i b ≤ ψ)
    (ht : 0 ≤ t) (T : Finset E) : srY N q (2 * ψ * #T + t) 0 ∅ T ≤ Real.exp (-t / 2) := by
  have h1 : ∑ b ∈ T, srRem N q 0 b ≤ #T * ψ := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ => by rw [srRem, ← range_eq_Ico]; exact hψ b
  have h0 : 0 ≤ ∑ b ∈ T, srRem N q 0 b := sum_nonneg fun b _ => srRem_nonneg hq 0 b
  have hl : (0 : ℝ) ≤ Real.log 2 - 1 / 2 := by linarith [Real.log_two_gt_d9]
  rw [srY, empty_inter, card_empty, pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg (h0.trans h1) hl, mul_nonneg ht hl]

/-- The start value for a forbidden set. -/
lemma srJ_start (hq : ∀ i b, 0 ≤ q i b) {ψ : ℝ} (hψ : ∀ b, ∑ i ∈ range N, q i b ≤ ψ)
    (J : Finset E) : srJ N q 0 ∅ J ≤ ψ ^ #J := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun b _ => ?_) fun b _ => ?_ <;> simp only [notMem_empty, if_false, zero_add]
  · exact srRem_nonneg hq 0 b
  · rw [srRem, ← range_eq_Ico]; exact hψ b

/-- A potential that some choice does not raise stays below one along some run. -/
lemma sr_run (next : ℕ → S → Finset S) (Φ : ℕ → S → ℝ) (s₀ : S) (h0 : Φ 0 s₀ < 1)
    (move : ∀ i < N, ∀ s, Φ i s < 1 → ∃ s' ∈ next i s, Φ (i + 1) s' ≤ Φ i s) :
    ∃ σ : ℕ → S, σ 0 = s₀ ∧ (∀ i < N, σ (i + 1) ∈ next i (σ i)) ∧ ∀ i ≤ N, Φ i (σ i) < 1 := by
  suffices ∀ k ≤ N, ∃ σ : ℕ → S, σ 0 = s₀ ∧ (∀ i < k, σ (i + 1) ∈ next i (σ i)) ∧
      ∀ i ≤ k, Φ i (σ i) < 1 from this N le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => s₀, rfl, by simp, fun i hi => by simpa [Nat.le_zero.1 hi]⟩
  | succ k ih =>
    intro hk
    obtain ⟨σ, h0, h1, h2⟩ := ih (by omega)
    obtain ⟨s', hs', h3⟩ := move k hk (σ k) (h2 k le_rfl)
    refine ⟨fun i => if i ≤ k then σ i else s', by simp [h0], fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · simpa [h.le, Nat.succ_le_of_lt h] using h1 i h
      · simpa using hs'
    · rcases Nat.le_succ_iff.1 hi with h | rfl
      · simpa [h] using h2 i h
      · simpa using h3.trans_lt (h2 k le_rfl)

theorem spreadRun : SpreadRunStmt := by
  intro S E N next A q ψ t 𝓨 𝓙 j s₀ hq hψ hA₀ hj hJ ht hlt hstep
  set Φ : ℕ → S → ℝ := fun i s =>
    ∑ T ∈ 𝓨, srY N q (2 * ψ * #T + t) i (A s) T + ∑ J ∈ 𝓙, srJ N q i (A s) J with hΦ
  have hY0 : ∀ i s, 0 ≤ ∑ T ∈ 𝓨, srY N q (2 * ψ * #T + t) i (A s) T :=
    fun i s => sum_nonneg fun T _ => srY_nonneg _ _ _ _
  have hJ0 : ∀ i s, 0 ≤ ∑ J ∈ 𝓙, srJ N q i (A s) J :=
    fun i s => sum_nonneg fun J _ => srJ_nonneg hq _ _ _
  have good : ∀ i s, Φ i s < 1 → ∀ T ∈ 𝓨, (#(A s ∩ T) : ℝ) < 2 * ψ * #T + t := by
    intro i s h T hT
    refine srY_good (N := N) (i := i) hq ?_
    have := single_le_sum (f := fun T => srY N q (2 * ψ * #T + t) i (A s) T)
      (fun T _ => srY_nonneg _ _ _ _) hT
    have := hJ0 i s
    simp only [hΦ] at *
    linarith
  have start : Φ 0 s₀ < 1 := by
    refine lt_of_le_of_lt ?_ hlt
    simp only [hΦ, hA₀]
    rw [add_comm, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
    exact add_le_add (sum_le_sum fun J h => by simpa [hJ J h] using srJ_start hq hψ J)
      (sum_le_sum fun T _ => srY_start hq hψ ht T)
  have move : ∀ i < N, ∀ s, Φ i s < 1 → ∃ s' ∈ next i s, Φ (i + 1) s' ≤ Φ i s := by
    intro i hi s hs
    obtain ⟨hne, h1, h2⟩ := hstep i hi s (good i s hs)
    refine exists_le_of_sum_le hne ?_
    rw [sum_const, nsmul_eq_mul]
    simp only [hΦ]
    rw [sum_add_distrib, sum_comm, sum_comm (t := 𝓙), mul_add, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun T hT => ?_) (sum_le_sum fun J hJ' => ?_)
    · exact srY_move hi _ _ _ _ _ (fun s' hs' => (h1 s' hs').2 T hT)
        fun b => by simpa using h2 {b} (by simpa using hj)
    · exact srJ_move hq hi _ _ _ _ (fun s' hs' => (h1 s' hs').1)
        fun J' h => h2 J' ((card_le_card h).trans (hJ J hJ').le)
  obtain ⟨σ, h0, h1, h2⟩ := sr_run next Φ s₀ start move
  refine ⟨σ, h0, h1, fun i hi => good i _ (h2 i hi), fun J hJ' hsub => ?_⟩
  have h3 := h2 N le_rfl
  have h4 : srJ N q N (A (σ N)) J = 1 :=
    prod_eq_one fun b hb => by simp [hsub hb, srRem]
  have h5 := single_le_sum (f := fun J => srJ N q N (A (σ N)) J)
    (fun J _ => srJ_nonneg hq _ _ _) hJ'
  have h6 := hY0 N (σ N)
  simp only [hΦ] at h3 h5
  linarith

end LargeN
