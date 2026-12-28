module

public import Joined.Short.Eventually

@[expose] public section

/-! Lemma 30.1(c), and the exponential moment of the central score. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

variable {a : Parameters}

/-- The cutoff `T` of the modified test of §30, with `ε = δ / (100 Q)`. -/
noncomputable def recoveryCutoff (b : Split a) (q : PrecisionScore a.n) (D : Family a.n)
    (Q : ℕ) (δ : ℝ) (o : ChainOrders b) : ℤ :=
  modifiedCutoff b q D (δ * b.P) (δ / ((100 * Q : ℕ) : ℝ) * b.P) (clipM b Q) (clipL b) o

/-- The normalized error `e = T / P - x`, `x = Z₀ / P`. -/
noncomputable def cutoffError (b : Split a) (q : PrecisionScore a.n) (D : Family a.n)
    (Q : ℕ) (δ : ℝ) (o : ChainOrders b) : ℝ :=
  (recoveryCutoff b q D Q δ o : ℝ) / b.P - centralScore q o / b.P

variable {b : Split a} {q : PrecisionScore a.n} {D : Family a.n} {Q : ℕ} {Ω C c E δ : ℝ}

/-- Bounds of the thresholds used throughout. -/
theorem thresholds {P : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hδ : 0 < δ) (hδ' : δ < 1/20) :
    0 ≤ δ * P ∧ δ * P ≤ P / 20 ∧ 0 ≤ δ / ((100 * Q : ℕ) : ℝ) * P ∧ δ / ((100 * Q : ℕ) : ℝ) * P ≤ δ * P := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  refine ⟨by positivity, by nlinarith, by positivity, ?_⟩
  refine mul_le_mul_of_nonneg_right (div_le_self hδ.le (by push_cast; linarith)) hP.le

theorem cutoffError_sq_good (h : RecoveryFacts b q D (clipM b Q) (clipL b) Ω C c E)
    (o : ChainOrders b) :
    (cutoffError b q D Q δ o)^2 ≤ 2 / b.P^2 *
      (cutoffGap q D (δ * b.P) (δ / ((100 * Q : ℕ) : ℝ) * b.P) (clipM b Q) (clipL b) o)^2 +
      2 * C^2 / b.P^2 := by
  have hP := h.P_pos
  let T := (recoveryCutoff b q D Q δ o : ℝ)
  have e : cutoffError b q D Q δ o = ((T - centre q o) + q.intercept) / b.P := by
    unfold cutoffError centre; ring
  have hi : q.intercept^2 ≤ C^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.score.intercept 2
  rw [e, div_pow, ← mul_div_right_comm, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold cutoffGap
  rw [sq_abs]
  change _ ≤ 2 * (T - centre q o)^2 + _
  nlinarith [sq_nonneg (T - centre q o - q.intercept)]

/-- On the good event `|e| ≤ 2 δ` as soon as the fixed errors are small. -/
theorem cutoffError_good (h : RecoveryFacts b q D (clipM b Q) (clipL b) Ω C c E)
    (hQ : 0 < Q) (hδ : 0 < δ) (hδ' : δ < 1/20) (hsmall : b.P ^ (3/5 : ℝ) + 1 + C ≤ δ * b.P)
    {o : ChainOrders b} (ho : Good b q (clipM b Q) (clipL b) o) :
    |cutoffError b q D Q δ o| ≤ 2 * δ := by
  have hP := h.P_pos
  obtain ⟨t₁, t₂, t₃, t₄⟩ := thresholds hP hQ hδ hδ'
  have hG := (h.gap_le t₁ t₂ t₃ t₄ ho).2.2
  have hi := h.score.intercept
  let T := (recoveryCutoff b q D Q δ o : ℝ)
  change |T - centre q o| ≤ _ at hG
  have e : cutoffError b q D Q δ o = ((T - centre q o) + q.intercept) / b.P := by
    unfold cutoffError centre; ring
  rw [e, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem abs_recoveryCutoff_le (h : RecoveryFacts b q D (clipM b Q) (clipL b) Ω C c E)
    (o : ChainOrders b) : |(recoveryCutoff b q D Q δ o : ℝ)| ≤ clipM b Q := by
  obtain ⟨h₁, h₂⟩ := modifiedCutoff_bounds (q := q) (D := D) (hi := δ * b.P)
    (lo := δ / ((100 * Q : ℕ) : ℝ) * b.P) (M := clipM b Q) (L := clipL b) o
  have hL : (clipL b : ℤ) ≤ clipM b Q := by exact_mod_cast h.clip_L
  change -(clipM b Q : ℤ) ≤ recoveryCutoff b q D Q δ o at h₁
  change recoveryCutoff b q D Q δ o ≤ (clipL b : ℤ) at h₂
  have h₃ := h₂.trans hL
  rw [abs_le]
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₃

theorem cutoffError_sq_le (h : RecoveryFacts b q D (clipM b Q) (clipL b) Ω C c E)
    (o : ChainOrders b) :
    (cutoffError b q D Q δ o)^2 ≤ 2 * (clipM b Q : ℝ)^2 / b.P^2 +
      2 * (centralScore q o / b.P)^2 := by
  have h₁ : (recoveryCutoff b q D Q δ o : ℝ)^2 ≤ (clipM b Q : ℝ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_recoveryCutoff_le h o) 2
  have hP := h.P_pos
  have h₂ : ((recoveryCutoff b q D Q δ o : ℝ) / b.P)^2 ≤ (clipM b Q : ℝ)^2 / b.P^2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right h₁ (sq_nonneg _)
  unfold cutoffError
  rw [mul_div_assoc]
  nlinarith [sq_nonneg ((recoveryCutoff b q D Q δ o : ℝ) / b.P + centralScore q o / b.P)]

theorem centralWeight_le_one (hP : 0 < b.cStar) {A : ℝ} (hA : 0 ≤ A) (o : ChainOrders b) :
    centralWeight b q A o ≤ 1 := by
  rw [centralWeight_eq]
  refine Real.exp_le_one_iff.mpr ?_
  have := mul_nonneg hA (abs_nonneg (centralScore q o / b.P))
  have : 0 ≤ b.cStar * (centralScore q o / b.P)^2 / 2 := by positivity
  linarith

theorem sq_mul_centralWeight_le_one (hP : 0 < b.cStar) {A : ℝ} (hA : 2 ≤ A) (o : ChainOrders b) :
    (centralScore q o / b.P)^2 * centralWeight b q A o ≤ 1 := by
  let x := centralScore q o / b.P
  have h₁ : centralWeight b q A o ≤ Real.exp (-(2 * |x|)) := by
    rw [centralWeight_eq]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hA (abs_nonneg x)
    have : 0 ≤ b.cStar * x^2 / 2 := by positivity
    linarith
  have h₂ : x^2 ≤ Real.exp (2 * |x|) := by
    have h := Real.add_one_le_exp |x|
    calc
      _ = |x|^2 := (sq_abs x).symm
      _ ≤ Real.exp |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp (2 * |x|) * Real.exp (-(2 * |x|)) :=
      mul_le_mul h₂ h₁ (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- **Lemma 30.1(c).** The threshold `A₀ = 6` and the constant do not depend
on `Q` and `δ`. -/
theorem lemma_30_1_c {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q) :
    ∀ A : ℝ, 6 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ δ : ℝ, 0 < δ → δ < 1/20 →
      ∀ᶠ i in atTop,
        let b := Split.pure (s.params i) (K i)
        b.P * expectation (univ : Finset (ChainOrders b)) (fun o =>
          (cutoffError b (q i) (s.family i) Q δ o)^2 * centralWeight b (q i) A o) ≤
        C * (q i).budget b := by
  classical
  intro A hA
  obtain ⟨C, c, E, hC, hc, hE, h⟩ := recovery_facts hs hCase hLoc hq
  let H := 40000000 * C^2 + 32 * (Real.exp 3 / c * E)
  have hH : 0 < H := by positivity
  refine ⟨2 * H + 2 * C^2 + 4, by positivity, fun Q hQ δ hδ hδ' => ?_⟩
  filter_upwards [h Q hQ, bad_negligible hs hCase hLoc hq hQ 3] with i h hbad
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  let bad : ChainOrders b → ℝ := fun o =>
    if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1
  change expectation univ bad * b.P^3 ≤ 1 at hbad
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  have hstar : 0 < b.cStar := by linarith [h.star.1]
  obtain ⟨t₁, t₂, t₃, t₄⟩ := thresholds hP hQ hδ hδ'
  let w := centralWeight b (q i) A
  let e := cutoffError b (q i) (s.family i) Q δ
  let G := cutoffGap (b := b) (q i) (s.family i) (δ * b.P) (δ / ((100 * Q : ℕ) : ℝ) * b.P) (clipM b Q) (clipL b)
  have hw := weighted_gap h hA t₁ t₂ t₃ t₄
  let g : ChainOrders b → ℝ := fun o => if Good b (q i) (clipM b Q) (clipL b) o then
      w o * (G o)^2 else 0
  change expectation univ g ≤ H * (b.P * (q i).budget b) at hw
  have hMP : (clipM b Q : ℝ)^2 / b.P^2 ≤ b.P^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : (clipM b Q : ℝ) ≤ b.P^2 := h.clip_M.trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num))
    calc
      _ ≤ (b.P^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
      _ = _ := by ring
  have hpt (o : ChainOrders b) : (e o)^2 * w o ≤
      2 / b.P^2 * g o + 2 * C^2 / b.P^2 + 4 * b.P^2 * bad o := by
    have hw₀ : 0 ≤ w o := (Real.exp_pos _).le
    have hw₁ : w o ≤ 1 := centralWeight_le_one hstar (by linarith) o
    have hk : 0 ≤ 2 * C^2 / b.P^2 := by positivity
    by_cases ho : Good b (q i) (clipM b Q) (clipL b) o
    · have h₁ := mul_le_mul_of_nonneg_right (cutoffError_sq_good (δ := δ) h o) hw₀
      have h₂ := mul_le_mul_of_nonneg_left hw₁ hk
      have hg : g o = w o * (G o)^2 := if_pos ho
      have hb : bad o = 0 := if_pos ho
      rw [hg, hb]
      change (e o)^2 * w o ≤ (2 / b.P^2 * (G o)^2 + 2 * C^2 / b.P^2) * w o at h₁
      linarith
    · have h₁ := mul_le_mul_of_nonneg_right (cutoffError_sq_le (δ := δ) h o) hw₀
      have h₂ : (centralScore (q i) o / b.P)^2 * w o ≤ 1 :=
        sq_mul_centralWeight_le_one hstar (by linarith) o
      have hg : g o = 0 := if_neg ho
      have hb : bad o = 1 := if_neg ho
      rw [hg, hb]
      change (e o)^2 * w o ≤ (2 * (clipM b Q : ℝ)^2 / b.P^2 +
        2 * (centralScore (q i) o / b.P)^2) * w o at h₁
      rw [mul_div_assoc] at h₁
      have h₃ : (clipM b Q : ℝ)^2 / b.P^2 * w o ≤ b.P^2 :=
        (mul_le_of_le_one_right (by positivity) hw₁).trans hMP
      have h₄ : 1 ≤ b.P^2 := one_le_pow₀ hP₁
      linarith
  have h₁ := expectation_mono (univ : Finset (ChainOrders b)) (fun o _ => hpt o)
  rw [expectation_add, expectation_add, expectation_const_mul, expectation_const univ_nonempty,
    expectation_const_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hP.le
  change b.P * expectation univ (fun o => (e o)^2 * w o) ≤ _
  refine h₂.trans ?_
  have hB := h.budget
  have k₁ : b.P * (2 / b.P^2 * expectation univ g) ≤ 2 * H * (q i).budget b := by
    calc
      _ ≤ b.P * (2 / b.P^2 * (H * (b.P * (q i).budget b))) := by gcongr
      _ = _ := by field_simp
  have k₂ : b.P * (2 * C^2 / b.P^2) ≤ 2 * C^2 := by
    have : b.P * (2 * C^2 / b.P^2) = 2 * C^2 / b.P := by field_simp
    rw [this]
    exact div_le_self (by positivity) hP₁
  have k₃ : b.P * (4 * b.P^2 * expectation univ bad) ≤ 4 := by
    calc
      _ = 4 * (expectation univ bad * b.P^3) := by ring
      _ ≤ _ := by linarith
  have k₄ : 2 * C^2 + 4 ≤ (2 * C^2 + 4) * (q i).budget b :=
    le_mul_of_one_le_right (by positivity) hB
  linarith

end WindowShort
