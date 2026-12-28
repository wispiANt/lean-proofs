module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.Trial
public import Joined.TrialMajorant

@[expose] public section

open Finset
open scoped BigOperators NNReal

namespace Window.Pairs
noncomputable section

private theorem survival_first_moment (s : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, (i : ℝ) * (s i - s (i + 1))) =
      (a : ℝ) * s a + (∑ i ∈ Ioc a b, s i) - (b : ℝ) * s (b + 1) := by
  induction b, hab using Int.leInduction with
  | base => simp; ring
  | succ b hab ih =>
    have hi : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hj : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hi, hj, sum_insert (by simp), sum_insert (by simp), ih]
    push_cast
    ring

private theorem signed_survival_mean (s : ℤ → ℝ) (a b : ℤ)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hsa : s a = 1) (hsb : s (b + 1) = 0) :
    (∑ i ∈ Icc a b, (i : ℝ) * (s i - s (i + 1))) =
      ∑ i ∈ Icc a b, (s i - baseline i) := by
  have hab := ha.trans hb
  have hs : Icc a b = insert a (Ioc a b) := by
    ext i
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  have hc : (∑ i ∈ Icc a b, baseline i) = 1 - (a : ℝ) := by
    have hf : (Icc a b).filter (fun i => i ≤ 0) = Icc a 0 := by
      ext i
      simp only [mem_filter, mem_Icc]
      omega
    have hcard : (#(Icc a 0) : ℤ) = 1 - a := by
      simpa using (Int.card_Icc_of_le (a := a) (b := 0) (by omega))
    unfold baseline
    rw [← Finset.sum_filter, hf]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  rw [survival_first_moment s a b hab, sum_sub_distrib, hc]
  nth_rw 1 [hs]
  rw [sum_insert (by simp), hsa, hsb]
  ring

/-- Signed mean of the certified cutoff in §32.4. A least decreasing
majorant preserves certification and can only improve the signed rank
sum. Its finite mass function also gives the exact survival at each rank. -/
theorem trial_certified_mean_exact (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (p : ℤ → ℝ≥0) (hbot : p a = 1) (hp : ∀ i ∈ Icc a b, p i ≤ 1) :
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ u : ℤ → ℝ≥0, Antitone u → (∀ i ∈ Icc a b, p i ≤ u i) →
        ∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ u z) ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) = ((Icc z b).sup p : ℝ≥0)) ∧
      (∑ i ∈ Icc a b, ((p i : ℝ) - baseline i)) ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  let s (i : ℤ) := (Icc i b).sup p
  let μ (i : ℤ) : ℝ := (s i : ℝ) - (s (i + 1) : ℝ)
  obtain ⟨hμ, hmass, hsurv, hupper⟩ := trial_certified_majorant a b (ha.trans hb) p hbot hp
  refine ⟨μ, hμ, hmass, ?_, fun z hz => (hsurv z hz).1, ?_⟩
  · intro u hu htest z hz
    rw [(hsurv z hz).1]
    exact_mod_cast hupper u hu htest z hz
  · have hsa : s a = 1 := by
      have h := (hsurv a (mem_Icc.mpr ⟨le_rfl, ha.trans hb⟩)).1
      exact_mod_cast h.symm.trans hmass
    have hsb : s (b + 1) = 0 := by simp [s]
    change (∑ i ∈ Icc a b, ((p i : ℝ) - baseline i)) ≤
      ∑ i ∈ Icc a b, (i : ℝ) * ((s i : ℝ) - (s (i + 1) : ℝ))
    rw [signed_survival_mean (fun i => (s i : ℝ)) a b ha hb
      (by exact_mod_cast hsa) (by exact_mod_cast hsb)]
    exact sum_le_sum (fun i hi => sub_le_sub_right (by exact_mod_cast (hsurv i hi).2) _)

/-- On each aggregate, success of either of two weighted orders certifies
a partition whenever success of an individual order does. The averaging
keeps the conditional gain p(1-p). -/
theorem trial_two_order_certificate {Γ Ω : Type*}
    (aggregates : Finset Γ) (orders : Γ → Finset Ω)
    (D : Γ → Ω → ℝ) (g : Γ → Ω → Bool) (truth : Γ → Bool)
    (horders : ∀ a ∈ aggregates, (orders a).Nonempty)
    (hD : ∀ a ∈ aggregates, ∀ x ∈ orders a, 0 ≤ D a x)
    (hcert : ∀ a ∈ aggregates, ∀ x ∈ orders a, g a x = true → truth a = true) :
    let p (a : Γ) := ∑ x ∈ orders a, if g a x then trialMass (orders a) (D a) x else 0
    (𝔼 a ∈ aggregates, (p a + p a * (1 - p a))) ≤
      𝔼 a ∈ aggregates, if truth a then (1 : ℝ) else 0 := by
  intro p
  apply expect_le_expect
  intro a ha
  let m := trialMass (orders a) (D a)
  obtain ⟨hm, hmass⟩ := trial_mass_probability (orders a) (D a) (horders a ha) (hD a ha)
  rw [← two_trial_gain (orders a) m (g a) hmass]
  calc
    _ ≤ ∑ x ∈ orders a, ∑ y ∈ orders a,
        if truth a then m x * m y else 0 := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases h : (g a x || g a y) = true
      · have ht : truth a = true := (Bool.or_eq_true_iff.mp h).elim (hcert a ha x hx) (hcert a ha y hy)
        simp [h, ht]
      · rw [ite_eq_right h]
        split
        · exact mul_nonneg (hm x hx) (hm y hy)
        · rfl
    _ = _ := by
      cases truth a <;> simp [← mul_sum, hmass, m]

/-- Finite final deduction of the pair mean in §32.6. The rankwise
trial is normalized on its own aggregate. The two error inputs are the
summed normalization correction and the unnormalized split comparison,
which includes the central primitive bias. -/
theorem weighted_pair_certified_mean_exact {Γ Ω : Type*}
    (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b) (upper : ℤ → ℝ≥0) (hu : Antitone upper)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (D : ℤ → Γ → Ω → ℝ) (g : ℤ → Γ → Ω → Bool)
    (hagg : ∀ i ∈ Icc a b, (aggregates i).Nonempty)
    (hord : ∀ i ∈ Icc a b, ∀ A ∈ aggregates i, (orders i A).Nonempty)
    (hD : ∀ i ∈ Icc a b, ∀ A ∈ aggregates i, ∀ x ∈ orders i A, 0 ≤ D i A x)
    (hbot : ∀ A ∈ aggregates a, ∀ x ∈ orders a A, g a A x = true)
    (target normalizationError splitError : ℝ) :
    let p (i : ℤ) (A : Γ) :=
      ∑ x ∈ orders i A, if g i A x then trialMass (orders i A) (D i A) x else 0
    let signed (i : ℤ) (A : Γ) (x : Ω) :=
      (if g i A x then (1 : ℝ) else 0) - baseline i
    let unnormalized (i : ℤ) (A : Γ) :=
      𝔼 x ∈ orders i A, D i A x * signed i A x
    let gain := ∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, p i A * (1 - p i A)
    (∀ i ∈ Icc a b, (𝔼 A ∈ aggregates i, (p i A + p i A * (1 - p i A))) ≤ upper i) →
    (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, |p i A - baseline i - unnormalized i A|) ≤
      normalizationError →
    target - splitError ≤ (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, unnormalized i A) →
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper z) ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) = ((Icc z b).sup (fun i =>
        (𝔼 A ∈ aggregates i, (p i A + p i A * (1-p i A))).toNNReal) : ℝ≥0)) ∧
      target + gain - normalizationError - splitError ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  intro p signed unnormalized gain hcert hnorm hsplit
  let p₂ (i : ℤ) : ℝ := 𝔼 A ∈ aggregates i, (p i A + p i A * (1 - p i A))
  let s (i : ℤ) : ℝ≥0 := Real.toNNReal (p₂ i)
  have hp (i : ℤ) (hi : i ∈ Icc a b) (A : Γ) (hA : A ∈ aggregates i) :
      0 ≤ p i A ∧ p i A ≤ 1 := by
    obtain ⟨hp, hm⟩ := trial_mass_probability (orders i A) (D i A)
      (hord i hi A hA) (hD i hi A hA)
    constructor
    · apply sum_nonneg
      intro x hx
      split
      · exact hp x hx
      · rfl
    · rw [← hm]
      apply sum_le_sum
      intro x hx
      split
      · exact le_rfl
      · exact hp x hx
  have hs (i : ℤ) (hi : i ∈ Icc a b) : (s i : ℝ) = p₂ i := by
    apply Real.coe_toNNReal
    apply expect_nonneg
    intro A hA
    obtain ⟨hp0, hp1⟩ := hp i hi A hA
    exact add_nonneg hp0 (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hs1 (i : ℤ) (hi : i ∈ Icc a b) : s i ≤ 1 := by
    have hp2 : p₂ i ≤ 1 := expect_le (hagg i hi) fun A _ => by
      nlinarith only [sq_nonneg (1 - p i A)]
    exact_mod_cast (hs i hi).trans_le hp2
  have hia : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, ha.trans hb⟩
  have hsbot : s a = 1 := by
    have hone : p₂ a = 1 := by
      have hpa (A : Γ) (hA : A ∈ aggregates a) : p a A = 1 := by
        obtain ⟨_,hm⟩ := trial_mass_probability (orders a A) (D a A)
          (hord a hia A hA) (hD a hia A hA)
        calc
          _ = ∑ x ∈ orders a A, trialMass (orders a A) (D a A) x := by
            apply sum_congr rfl
            intro x hx
            rw [ite_eq_left (hbot A hA x hx)]
          _ = _ := hm
      rw [show p₂ a = (𝔼 _A ∈ aggregates a, (1 : ℝ)) by
        apply expect_congr rfl
        intro A hA
        simp only [hpa A hA, sub_self, mul_zero, add_zero]]
      exact expect_const (hagg a hia) 1
    exact_mod_cast (hs a hia).trans hone
  obtain ⟨μ, hμ, hm, hmajor, hsurv, hmean⟩ := trial_certified_mean_exact a b ha hb s hsbot hs1
  refine ⟨μ, hμ, hm, hmajor upper hu ?_, hsurv, ?_⟩
  · intro i hi
    exact_mod_cast (hs i hi).trans_le (hcert i hi)
  have hpoint (i : ℤ) (hi : i ∈ Icc a b) :
      (s i : ℝ) - baseline i =
      (𝔼 A ∈ aggregates i, (p i A - baseline i)) +
        (𝔼 A ∈ aggregates i, p i A * (1 - p i A)) := by
    rw [hs i hi]
    dsimp only [p₂]
    rw [expect_add_distrib, expect_sub_distrib, expect_const (hagg i hi)]
    ring
  have hbudget :
      (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, unnormalized i A) ≤
        (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, (p i A - baseline i)) + normalizationError := by
    have hle :
        (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, unnormalized i A) ≤
          ∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i,
            ((p i A - baseline i) + |p i A - baseline i - unnormalized i A|) := by
      apply sum_le_sum
      intro i _
      apply expect_le_expect
      intro A _
      linarith only [neg_abs_le (p i A - baseline i - unnormalized i A)]
    simp_rw [expect_add_distrib] at hle
    rw [sum_add_distrib] at hle
    exact hle.trans (add_le_add le_rfl hnorm)
  have hsum :
      (∑ i ∈ Icc a b, ((s i : ℝ) - baseline i)) =
        (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, (p i A - baseline i)) + gain := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hpoint
  linarith only [hmean, hbudget, hsplit, hsum]

theorem trial_certified_mean (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (p : ℤ → ℝ≥0) (hbot : p a = 1) (hp : ∀ i ∈ Icc a b, p i ≤ 1) :
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ u : ℤ → ℝ≥0, Antitone u → (∀ i ∈ Icc a b, p i ≤ u i) →
        ∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ u z) ∧
      (∑ i ∈ Icc a b, ((p i : ℝ) - baseline i)) ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  obtain ⟨μ,hμ,hm,hmaj,_,hmean⟩ := trial_certified_mean_exact a b ha hb p hbot hp
  exact ⟨μ,hμ,hm,hmaj,hmean⟩

theorem weighted_pair_certified_mean {Γ Ω : Type*}
    (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b) (upper : ℤ → ℝ≥0) (hu : Antitone upper)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (D : ℤ → Γ → Ω → ℝ) (g : ℤ → Γ → Ω → Bool)
    (hagg : ∀ i ∈ Icc a b, (aggregates i).Nonempty)
    (hord : ∀ i ∈ Icc a b, ∀ A ∈ aggregates i, (orders i A).Nonempty)
    (hD : ∀ i ∈ Icc a b, ∀ A ∈ aggregates i, ∀ x ∈ orders i A, 0 ≤ D i A x)
    (hbot : ∀ A ∈ aggregates a, ∀ x ∈ orders a A, g a A x = true)
    (target normalizationError splitError : ℝ) :
    let p (i : ℤ) (A : Γ) :=
      ∑ x ∈ orders i A, if g i A x then trialMass (orders i A) (D i A) x else 0
    let signed (i : ℤ) (A : Γ) (x : Ω) :=
      (if g i A x then (1 : ℝ) else 0) - baseline i
    let unnormalized (i : ℤ) (A : Γ) :=
      𝔼 x ∈ orders i A, D i A x * signed i A x
    let gain := ∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, p i A * (1 - p i A)
    (∀ i ∈ Icc a b, (𝔼 A ∈ aggregates i, (p i A + p i A * (1 - p i A))) ≤ upper i) →
    (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, |p i A - baseline i - unnormalized i A|) ≤
      normalizationError →
    target - splitError ≤ (∑ i ∈ Icc a b, 𝔼 A ∈ aggregates i, unnormalized i A) →
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper z) ∧
      target + gain - normalizationError - splitError ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  intro p signed unnormalized gain hcert hnorm hsplit
  obtain ⟨μ,hμ,hm,hmajor,_,hmean⟩ := weighted_pair_certified_mean_exact a b ha hb upper hu
    aggregates orders D g hagg hord hD hbot target normalizationError splitError hcert hnorm hsplit
  exact ⟨μ,hμ,hm,hmajor,hmean⟩

end
end Window.Pairs
