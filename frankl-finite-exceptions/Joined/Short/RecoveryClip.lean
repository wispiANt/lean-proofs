module

public import Joined.Short.RecoveryMoments

@[expose] public section

/-! Lemma 30.1(a), the uniform bound of (b), and shiftedness of the modified test. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

open Classical in
/-- **Lemma 30.1(b), uniform bound.** `|e| ≤ 2 δ` outside a negligible event. -/
theorem lemma_30_1_b_uniform {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) (k : ℕ) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        if 2 * δ < |cutoffError b (q i) (s.family i) Q δ o| then (1 : ℝ) else 0) * b.P ^ k ≤ 1 := by
  obtain ⟨C, c, E, hC, hc, hE, h⟩ := recovery_facts hs hCase hLoc hq
  have hPT := location_scale_tendsto hs hCase hLoc
  filter_upwards [h Q hQ, bad_negligible hs hCase hLoc hq hQ k,
    eventually_power_gap hPT (show (3/5 : ℝ) < 1 by norm_num) (2 / δ),
    hPT.eventually_ge_atTop (2 * (1 + C) / δ)] with i h hbad hsm₁ hsm₂
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  have hP := h.P_pos
  change 2 / δ * b.P ^ (3/5 : ℝ) ≤ b.P ^ (1 : ℝ) at hsm₁
  change 2 * (1 + C) / δ ≤ b.P at hsm₂
  rw [Real.rpow_one] at hsm₁
  have hsmall : b.P ^ (3/5 : ℝ) + 1 + C ≤ δ * b.P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hsm₁
    rw [div_le_iff₀ hδ] at hsm₂
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (expectation_mono _ fun o _ => ?_)
    (pow_nonneg hP.le k)) hbad
  by_cases ho : Good b (q i) (clipM b Q) (clipL b) o
  · rw [if_pos ho, if_neg (not_lt.mpr (cutoffError_good h hQ hδ hδ' hsmall ho))]
  · rw [if_neg ho]
    split_ifs <;> norm_num

theorem add_pow_le_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x + y)^k ≤ 2^k * (x^k + y^k) := by
  have h : (x + y)^k ≤ (2 * max x y)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith [le_max_left x y, le_max_right x y]) k
  rw [mul_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [pow_nonneg hy k]
  · linarith [pow_nonneg hx k]

/-- **Lemma 30.1(a).** On the branch `S ≥ P^(99/100)` the first 32 moments of
the cutoff are of the order of those of the score. The constant does not depend on `Q`, `δ`. -/
theorem lemma_30_1_a {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    (hS : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ) ≤ (q i).scale)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 32) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        |(recoveryCutoff b (q i) (s.family i) Q δ o : ℝ)| ^ k) ≤ C * (q i).scale ^ k := by
  classical
  obtain ⟨C, c, E, hC, hc, hE, h⟩ := recovery_facts hs hCase hLoc hq
  have hPT := location_scale_tendsto hs hCase hLoc
  refine ⟨2^k * (k.factorial * (2 * Real.exp 2) + 2) + 1, by positivity, fun Q hQ δ hδ hδ' => ?_⟩
  filter_upwards [h Q hQ, bad_negligible hs hCase hLoc hq hQ (2 * k), hS,
    lemma_30_1_b hs hCase hLoc hq hQ hδ hδ', location_fractions hs hCase hLoc,
    eventually_power_gap hPT (show (3/5 : ℝ) < 1 by norm_num) (2 / δ),
    hPT.eventually_ge_atTop (2 * (1 + C) / δ),
    eventually_power_gap hPT (show (0 : ℝ) < 99/100 by norm_num) C]
    with i h hbad hS hb hFr hsm₁ hsm₂ hSC
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  let bad : ChainOrders b → ℝ := fun o =>
    if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1
  change expectation univ bad * b.P^(2 * k) ≤ 1 at hbad
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  change b.P ^ (99/100 : ℝ) ≤ (q i).scale at hS
  change C * b.P ^ (0 : ℝ) ≤ b.P ^ (99/100 : ℝ) at hSC
  rw [Real.rpow_zero, mul_one] at hSC
  change 2 / δ * b.P ^ (3/5 : ℝ) ≤ b.P ^ (1 : ℝ) at hsm₁
  change 2 * (1 + C) / δ ≤ b.P at hsm₂
  rw [Real.rpow_one] at hsm₁
  have hsmall : b.P ^ (3/5 : ℝ) + 1 + C ≤ δ * b.P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hsm₁
    rw [div_le_iff₀ hδ] at hsm₂
    linarith
  let S := (q i).scale
  have hS₁ : 1 ≤ S := hC.trans (hSC.trans hS)
  have hS₀ : 0 < S := by linarith
  let e := cutoffError b (q i) (s.family i) Q δ
  let T : ChainOrders b → ℝ := fun o => recoveryCutoff b (q i) (s.family i) Q δ o
  change expectation univ (fun o => (e o)^2) ≤ b.P ^ (-(2/5) : ℝ) at hb
  change expectation univ (fun o => |T o| ^ k) ≤ _
  have hm := central_moment h hFr.2.2.2 (B := S) (hSC.trans hS) le_rfl k
  let τ := b.P ^ (-(1/100) : ℝ)
  have hτ : 0 < τ := by positivity
  have hPτ : b.P^k * τ^k ≤ S^k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) hS) k
    dsimp only [τ]
    nth_rw 1 [← Real.rpow_one b.P]
    rw [← Real.rpow_add hP]; norm_num
  have hpt (o : ChainOrders b) : |T o|^k ≤
      2^k * S^k * |centralScore (q i) o / S|^k + 2^k * S^k +
        2^k * b.P^k * (τ^2)⁻¹ * (e o)^2 + b.P^(2 * k) * bad o := by
    have r₁ : 0 ≤ 2^k * S^k * |centralScore (q i) o / S|^k := by positivity
    have r₂ : 0 ≤ 2^k * S^k := by positivity
    have r₃ : 0 ≤ 2^k * b.P^k * (τ^2)⁻¹ * (e o)^2 := by positivity
    by_cases ho : Good b (q i) (clipM b Q) (clipL b) o
    · have hb0 : bad o = 0 := if_pos ho
      have he1 : |e o| ≤ 1 := (cutoffError_good h hQ hδ hδ' hsmall ho).trans (by linarith)
      have hT : |T o| ≤ |centralScore (q i) o| + b.P * |e o| := by
        have : T o = centralScore (q i) o + b.P * e o := by
          dsimp only [T, e, cutoffError]; field_simp; ring
        rw [this]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos hP]
      have h₁ := (pow_le_pow_left₀ (abs_nonneg _) hT k).trans
        (add_pow_le_two (abs_nonneg _) (by positivity) k)
      have h₂ : |e o|^k ≤ τ^k + (τ^2)⁻¹ * (e o)^2 := by
        rcases le_total |e o| τ with hh | hh
        · have := pow_le_pow_left₀ (abs_nonneg _) hh k
          have : 0 ≤ (τ^2)⁻¹ * (e o)^2 := by positivity
          linarith
        · have h₃ : 1 ≤ (τ^2)⁻¹ * (e o)^2 := by
            rw [← div_eq_inv_mul, one_le_div (by positivity), ← sq_abs (e o)]
            exact pow_le_pow_left₀ hτ.le hh 2
          have h₄ : |e o|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) he1
          have : 0 ≤ τ^k := by positivity
          linarith
      have h₅ : |centralScore (q i) o|^k = S^k * |centralScore (q i) o / S|^k := by
        rw [abs_div, abs_of_pos hS₀, div_pow]; field_simp
      have h₆ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b.P^k by positivity)
      rw [mul_pow, h₅] at h₁
      rw [hb0]
      have h₇ : b.P^k * |e o|^k ≤ S^k + b.P^k * ((τ^2)⁻¹ * (e o)^2) := by linarith
      have h₈ := mul_le_mul_of_nonneg_left h₇ (show (0 : ℝ) ≤ 2^k by positivity)
      linarith
    · have hb1 : bad o = 1 := if_neg ho
      have h₁ : |T o| ≤ b.P^2 := (abs_recoveryCutoff_le h o).trans (h.clip_M.trans (by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)))
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ k
      rw [← pow_mul] at h₂
      rw [hb1]
      linarith
  have h₁ := expectation_mono (univ : Finset (ChainOrders b)) (fun o _ => hpt o)
  rw [expectation_add, expectation_add, expectation_add, expectation_const_mul,
    expectation_const univ_nonempty, expectation_const_mul, expectation_const_mul] at h₁
  refine h₁.trans ?_
  have k₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2^k * S^k by positivity)
  have k₂ : 2^k * b.P^k * (τ^2)⁻¹ * expectation univ (fun o => (e o)^2) ≤ 2^k * S^k := by
    have h₂ : (τ^2)⁻¹ * b.P ^ (-(2/5) : ℝ) ≤ τ^k := by
      have e₁ : (τ^2)⁻¹ = b.P ^ (1/50 : ℝ) := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_neg hP.le]; norm_num
      have e₂ : τ^k = b.P ^ (-(1/100) * (k : ℝ)) := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
      rw [e₁, e₂, ← Real.rpow_add hP]
      refine Real.rpow_le_rpow_of_exponent_le hP₁ ?_
      have : (k : ℝ) ≤ 32 := by exact_mod_cast hk'
      linarith
    calc
      _ ≤ 2^k * b.P^k * (τ^2)⁻¹ * b.P ^ (-(2/5) : ℝ) := by gcongr
      _ = 2^k * (b.P^k * ((τ^2)⁻¹ * b.P ^ (-(2/5) : ℝ))) := by ring
      _ ≤ 2^k * (b.P^k * τ^k) := by gcongr
      _ ≤ _ := by gcongr
  have k₃ : b.P^(2 * k) * expectation univ bad ≤ S^k := by
    rw [mul_comm]
    exact hbad.trans (one_le_pow₀ hS₁)
  change _ ≤ _ * S^k
  linarith

/-- The modified test is shifted. -/
theorem modifiedTest_shifted {a : Parameters} {b : Split a} {q : PrecisionScore a.n}
    {D : Family a.n} (hD : Shifted D) {C : ℝ} (hq : StepBounds b q C)
    (hmono : ∀ x y : Fin a.n, x ≤ y → (x.val < b.m ↔ y.val < b.m) → q.coeff x ≤ q.coeff y)
    {hi lo : ℝ} {M L : ℕ} {X : Row a.n} {x y : Fin a.n} (hx : x ∈ X) (hy : y ∉ X) (hxy : x < y)
    (h : modifiedPass b q D hi lo M L (b.offset X) X) :
    modifiedPass b q D hi lo M L (b.offset (rightShift X x y)) (rightShift X x y) := by
  classical
  have hsc : score q.coeff (rightShift X x y) = score q.coeff X - q.coeff x + q.coeff y := by
    have hy' : y ∉ X.erase x := fun h => hy (mem_of_mem_erase h)
    have h₁ : rightShift X x y = insert y (X.erase x) := rfl
    unfold score
    rw [h₁, sum_insert hy', ← add_sum_erase X _ hx]
    ring
  have hpc : (prefixCount b.m (rightShift X x y) : ℤ) = prefixCount b.m X -
      (if x.val < b.m then 1 else 0) + (if y.val < b.m then 1 else 0) := by
    have hcount (Y : Row a.n) : (prefixCount b.m Y : ℤ) =
        ∑ z ∈ Y, if z.val < b.m then (1 : ℤ) else 0 := by
      unfold prefixCount
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext z
      simp [mem_initialSegment]
    have hy' : y ∉ X.erase x := fun h => hy (mem_of_mem_erase h)
    have h₁ : rightShift X x y = insert y (X.erase x) := rfl
    rw [hcount, hcount, h₁, sum_insert hy', ← add_sum_erase X _ hx]
    ring
  have hoff : b.offset (rightShift X x y) = b.offset X -
      (if x.val < b.m then 1 else 0) + (if y.val < b.m then 1 else 0) := by
    unfold Split.offset
    rw [hpc]; ring
  have hxy' : x.val < y.val := hxy
  have key : b.offset (rightShift X x y) ≤ b.offset X ∧
      q.residual b X ≤ q.residual b (rightShift X x y) := by
    unfold PrecisionScore.residual
    rw [hoff, hsc]
    by_cases h₁ : x.val < b.m <;> by_cases h₂ : y.val < b.m
    · have := hmono x y hxy.le ⟨fun _ => h₂, fun _ => h₁⟩
      simp only [h₁, h₂, if_true]
      push_cast
      exact ⟨by omega, by linarith⟩
    · have := hq.2 x y h₁ (not_lt.mp h₂)
      simp only [h₁, h₂, if_true, if_false]
      push_cast
      exact ⟨by omega, by linarith⟩
    · omega
    · have := hmono x y hxy.le ⟨fun h => absurd h h₁, fun h => absurd h h₂⟩
      simp only [h₁, h₂, if_false]
      push_cast
      exact ⟨by omega, by linarith⟩
  obtain ⟨k₁, k₂⟩ := key
  rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact Or.inl (k₁.trans h)
  · exact Or.inr ⟨k₁.trans h, Or.inl (h'.trans k₂)⟩
  · exact Or.inr ⟨k₁.trans h, Or.inr ⟨hD X x y h' hx hy hxy, h''.trans k₂⟩⟩

end WindowShort
