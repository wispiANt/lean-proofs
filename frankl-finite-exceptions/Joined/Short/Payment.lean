module

public import Joined.Short.Modified
public import Joined.Short.Strip

@[expose] public section

/-! The distance of the cutoff from the predicted value is paid by the change
of the score near the centre and by the discrepancies of (20.1). -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

/-- Number of integers in a real interval. -/
theorem card_int_Icc_ge (u v : ℝ) : v - u - 1 ≤ ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) := by
  rw [Int.card_Icc]
  have h₁ := Int.ceil_lt_add_one u
  have h₂ := Int.lt_floor_add_one v
  have h : ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) ≤ ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  push_cast at h
  linarith

variable {a : Parameters} {b : Split a} {q : PrecisionScore a.n} {D : Family a.n}
  {hi lo : ℝ} {M L : ℕ}

/-- The predicted cutoff `Z₀ + h₀`. -/
noncomputable def centre (q : PrecisionScore a.n) (o : ChainOrders b) : ℝ :=
  centralScore q o + q.intercept

/-- The distance of the cutoff from the predicted value. -/
noncomputable def cutoffGap (q : PrecisionScore a.n) (D : Family a.n) (hi lo : ℝ) (M L : ℕ)
    (o : ChainOrders b) : ℝ :=
  |(modifiedCutoff b q D hi lo M L o : ℝ) - centre q o|

/-- The ranks of the clip no farther from the predicted value than the cutoff. -/
noncomputable def paidRanks (q : PrecisionScore a.n) (D : Family a.n) (hi lo : ℝ) (M L : ℕ)
    (o : ChainOrders b) : Finset ℤ :=
  (Icc (-(M : ℤ)) L).filter fun j => |(j : ℝ) - centre q o| ≤ cutoffGap q D hi lo M L o

theorem cutoff_payment (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ} (hq : StepBounds b q C)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) (hP : 0 < b.P)
    (hh : 0 ≤ hi) (hl : 0 ≤ lo) {R : ℝ} (hR : 0 ≤ R) (o : ChainOrders b)
    (hc : ∀ j ∈ paidRanks q D hi lo M L o,
      |score q.coeff ((chainOfOrders o).row j) - centralScore q o| ≤ R)
    (hz₁ : -(M : ℝ) < centre q o) (hz₂ : centre q o ≤ L)
    (hG : cutoffGap q D hi lo M L o ≤ b.P) :
    (cutoffGap q D hi lo M L o)^2 ≤ 100 * (R + 1)^2 +
      32 * (b.P * ∑ j ∈ paidRanks q D hi lo M L o,
        discrepancy b q D 1 ((chainOfOrders o).row j)) := by
  let G := cutoffGap q D hi lo M L o
  let T := modifiedCutoff b q D hi lo M L o
  let z := centre q o
  let J := paidRanks q D hi lo M L o
  let pay (j : ℤ) := discrepancy b q D 1 ((chainOfOrders o).row j)
  change G^2 ≤ 100 * (R + 1)^2 + 32 * (b.P * ∑ j ∈ J, pay j)
  change G ≤ b.P at hG
  change -(M : ℝ) < z at hz₁
  change z ≤ L at hz₂
  have hG₀ : 0 ≤ G := abs_nonneg _
  have hpay (j) : 0 ≤ pay j := discrepancy_nonneg _ _ _ _
  have hsum : 0 ≤ b.P * ∑ j ∈ J, pay j := mul_nonneg hP.le (sum_nonneg fun j _ => hpay j)
  by_cases hsmall : G ≤ 10 * (R + 1)
  · have := pow_le_pow_left₀ hG₀ hsmall 2
    nlinarith
  push Not at hsmall
  obtain ⟨hT₀, hT₁⟩ := modifiedCutoff_bounds (q := q) (D := D) (hi := hi) (lo := lo) (M := M)
    (L := L) o
  change -(M : ℤ) ≤ T at hT₀
  change T ≤ L at hT₁
  have hT₀' : -(M : ℝ) ≤ T := by exact_mod_cast hT₀
  have hT₁' : (T : ℝ) ≤ L := by exact_mod_cast hT₁
  -- a real interval of ranks all of which pay at least `G / 8`
  have key (u v : ℝ) (huv : v - u = G / 2)
      (hp : ∀ j : ℤ, u ≤ j → (j : ℝ) ≤ v → j ∈ J ∧ G / 8 / b.P ≤ pay j) :
      G^2 ≤ 100 * (R + 1)^2 + 32 * (b.P * ∑ j ∈ J, pay j) := by
    have hsub : ∀ j ∈ Icc ⌈u⌉ ⌊v⌋, j ∈ J ∧ G / 8 / b.P ≤ pay j := fun j hj =>
      hp j (Int.ceil_le.mp (mem_Icc.mp hj).1) (Int.le_floor.mp (mem_Icc.mp hj).2)
    have h₁ : ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) * (G / 8 / b.P) ≤ ∑ j ∈ J, pay j := by
      calc
        _ = ∑ _j ∈ Icc ⌈u⌉ ⌊v⌋, G / 8 / b.P := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Icc ⌈u⌉ ⌊v⌋, pay j := sum_le_sum fun j hj => (hsub j hj).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => (hsub j hj).1) fun j _ _ => hpay j
    have h₂ : G / 4 ≤ ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) := by
      have := card_int_Icc_ge u v
      linarith
    have h₃ : G / 4 * (G / 8 / b.P) ≤ ∑ j ∈ J, pay j :=
      (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h₁
    have h₄ := mul_le_mul_of_nonneg_left h₃ hP.le
    have h₅ : b.P * (G / 4 * (G / 8 / b.P)) = G^2 / 32 := by field_simp; ring
    rw [h₅] at h₄
    nlinarith [sq_nonneg (R + 1)]
  have hmem (j : ℤ) (h₁ : -(M : ℤ) ≤ j) (h₂ : j ≤ L) (h : |(j : ℝ) - z| ≤ G) : j ∈ J :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁, h₂⟩, h⟩
  have hres (j : ℤ) (hj : j ∈ J) :
      |q.residual b ((chainOfOrders o).row j) - (z - j)| ≤ R := by
    obtain ⟨h₁, _⟩ := mem_filter.mp hj
    have h := hc j hj
    unfold PrecisionScore.residual
    rw [chain_offset hm o (hfeas j (mem_Icc.mp h₁).1 (mem_Icc.mp h₁).2)]
    convert h using 2
    dsimp only [z, centre]
    ring
  rcases le_total z T with hzT | hTz
  · have hGe : G = T - z := abs_of_nonneg (sub_nonneg.mpr hzT)
    refine key (z + G / 4) (z + 3 * G / 4) (by ring) fun j h₁ h₂ => ?_
    have hj₀ : -(M : ℤ) < j := by
      have : -(M : ℝ) < j := by linarith
      exact_mod_cast this
    have hjT : j ≤ T := by
      have : (j : ℝ) ≤ T := by linarith
      exact_mod_cast this
    have hjJ : j ∈ J := hmem j hj₀.le (hjT.trans hT₁) (by rw [abs_le]; constructor <;> linarith)
    refine ⟨hjJ, ?_⟩
    have hr := abs_le.mp (hres j hjJ)
    have hacc : (chainOfOrders o).row j ∈ D := by
      rcases (le_modifiedCutoff_iff hm hD hq hfeas o hj₀ (hjT.trans hT₁)).mp hjT with
        hp | ⟨_, hp | hp⟩
      · omega
      · linarith [hr.2]
      · exact hp.1
    exact discrepancy_of_accepted (by linarith) hP hacc (by linarith [hr.2]) (by linarith [hr.1])
  · have hGe : G = z - T := by
      change |(T : ℝ) - z| = _
      rw [abs_of_nonpos (by linarith)]; ring
    refine key (z - 3 * G / 4) (z - G / 4) (by ring) fun j h₁ h₂ => ?_
    have hjT : T < j := by
      have : (T : ℝ) < j := by linarith
      exact_mod_cast this
    have hjL : j ≤ L := by
      have : (j : ℝ) ≤ L := by linarith
      exact_mod_cast this
    have hj₀ : -(M : ℤ) < j := hT₀.trans_lt hjT
    have hjJ : j ∈ J := hmem j hj₀.le hjL (by rw [abs_le]; constructor <;> linarith)
    refine ⟨hjJ, ?_⟩
    have hr := abs_le.mp (hres j hjJ)
    have hrej : (chainOfOrders o).row j ∉ D := fun hX => absurd
      ((le_modifiedCutoff_iff hm hD hq hfeas o hj₀ hjL).mpr
        (Or.inr ⟨hjL, Or.inr ⟨hX, by linarith [hr.1]⟩⟩)) (not_le.mpr hjT)
    exact discrepancy_of_rejected (by linarith) hP hrej (by linarith [hr.1]) (by linarith [hr.2])

end WindowShort
