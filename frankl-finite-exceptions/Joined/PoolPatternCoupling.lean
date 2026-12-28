module

public import Joined.PoolAverageMiss

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def poolPatternWitness (M k L : ℕ) (R C : ℝ) (p : (Fin M → Bool) → ℝ) : Prop :=
  ∃ w : (Fin M → PoolStepOutcome) → ℝ,
    Window.IsFiniteLaw univ w ∧
    (∀ h, w h ≠ 0 → membershipCount (Prod.fst ∘ h) = k ∧
      membershipCount (selectedMembership ∘ Prod.snd ∘ h) = k ∧
      membershipCount (poolMembership ∘ h) = L) ∧
    (∀ x, (∑ h, if Prod.fst ∘ h = x then w h else 0) = p x) ∧
    (∀ q, (∑ h, if poolMembership ∘ h = q then w h else 0) = poolUniformPattern M L q) ∧
    (∑ h, w h * (membershipCount (isPoolMiss ∘ h) : ℝ)) ≤
      C * (1 + relativeEntropy univ p (poolUniformPattern M k) / Real.log R) ∧
    relativeEntropy univ
      (fun g : Fin M → PoolLevel => ∑ h, if Prod.snd ∘ h = g then w h else 0)
      (fun g => if membershipCount (selectedMembership ∘ g) = k ∧
        membershipCount (levelIsPool ∘ g) = L then ((M.choose L : ℝ) * L.choose k)⁻¹ else 0) ≤
      5 * relativeEntropy univ p (poolUniformPattern M k)

theorem pool_entropy_nonnegative {M k : ℕ} (hk : k ≤ M) (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k) :
    0 ≤ relativeEntropy univ p (poolUniformPattern M k) := by
  have hq₀ : ∀ x, 0 ≤ poolUniformPattern M k x := by
    intro x
    unfold poolUniformPattern
    split <;> positivity
  have hq₁ : ∑ x, poolUniformPattern M k x = 1 := by
    simpa only [mul_one, LastTools.smean_const (show k ≤ (univ : Finset (Fin M)).card by simpa using hk)]
      using pool_uniform_pattern_average (M := M) (k := k) (fun _ => 1)
  have hs (x : Fin M → Bool) (hx : 0 < p x) : 0 < poolUniformPattern M k x := by
    simp [poolUniformPattern, hRank x hx.ne', Nat.choose_pos hk]
  have h := entropy_log_sum univ p (poolUniformPattern M k) hp.1 (fun x _ => hq₀ x) (fun x _ => hs x)
  rw [hp.2, hq₁] at h
  simpa only [div_self one_ne_zero, Real.log_one, mul_zero] using h

theorem permute_pattern_comp {M : ℕ} {Ω Λ : Type*} (σ : Equiv.Perm (Fin M))
    (f : Ω → Λ) (h : Fin M → Ω) :
    f ∘ permutePattern σ Ω h = permutePattern σ Λ (f ∘ h) := rfl

theorem pool_push_permute {M : ℕ} {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq Λ]
    (σ : Equiv.Perm (Fin M)) (f : Ω → Λ) (p : (Fin M → Ω) → ℝ) (g : Fin M → Λ) :
    (∑ h, if f ∘ h = g then p (permutePattern σ Ω h) else 0) =
      ∑ h, if f ∘ h = permutePattern σ Λ g then p h else 0 := by
  rw [← Equiv.sum_comp (permutePattern σ Ω).symm]
  apply sum_congr rfl
  intro h _
  have he : (permutePattern σ Ω).symm = permutePattern σ.symm Ω := rfl
  have he' : (permutePattern σ.symm Λ) = (permutePattern σ Λ).symm := rfl
  rw [Equiv.apply_symm_apply, he, permute_pattern_comp σ.symm f, he']
  simp only [Equiv.symm_apply_eq]

/-- One-part prescribed-pool coupling in membership coordinates,
with both claimed marginals and the two quantitative bounds. -/
theorem pool_pattern_coupling {M k L : ℕ} (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (hkL : k ≤ L) (hL : L ≤ M) {t R : ℝ} (ht : 4 ≤ t) (hR : R = t^4)
    (hcap : R*k ≤ L) (hlog : 4 ≤ Real.log R) :
    poolPatternWitness M k L R (8 + max 0 poolTailConstant) p := by
  classical
  let s : PoolCounts := ⟨k,k,L,false⟩
  have hinit : s.Valid M := ⟨hkL.trans hL,hkL,hL,fun _ => le_rfl⟩
  have hR₁ : 1 < R := by
    rw [hR]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    linarith
  obtain ⟨σ,hs⟩ := pool_good_order p hp hRank hkL hL ht hR hcap hlog
  let q := poolOrderLaw p σ
  let v := finiteTraceMass (poolProcess s R q) M
  let w (h : Fin M → PoolStepOutcome) := v (permutePattern σ PoolStepOutcome h)
  have hq := pool_order_law p hp σ
  have hr := pool_order_rank p hRank σ
  have hv := finite_trace_is_law _ (pool_process_law s R q) M
  refine ⟨w,⟨fun h _ => hv.1 _ (mem_univ _), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ h, v (permutePattern σ PoolStepOutcome h) = 1
    rw [Equiv.sum_comp]
    exact hv.2
  · intro h hh
    have ha : 0 < v (permutePattern σ PoolStepOutcome h) :=
      lt_of_le_of_ne (hv.1 _ (mem_univ _)) (Ne.symm hh)
    have hranks := pool_process_output_ranks s R hR₁ q hq hr hinit _ ha
    simp only [permute_pattern_comp, permutePattern_count, s] at hranks
    exact hranks
  · intro x
    change (∑ h, if Prod.fst ∘ h = x then v (permutePattern σ PoolStepOutcome h) else 0) = _
    rw [pool_push_permute]
    exact ((pool_process_original s R q hq M _).trans (prefix_law_full q _)).trans
      (congrArg p ((permutePattern σ Bool).symm_apply_apply x))
  · intro x
    change (∑ h, if poolMembership ∘ h = x then v (permutePattern σ PoolStepOutcome h) else 0) = _
    rw [pool_push_permute]
    exact (pool_process_pool_law s R q hL _).trans (by simp [poolUniformPattern, permutePattern_count, s])
  · have he (h : Fin M → PoolStepOutcome) :
        membershipCount (isPoolMiss ∘ h) = membershipCount (isPoolMiss ∘ permutePattern σ PoolStepOutcome h) := by
      rw [permute_pattern_comp, permutePattern_count]
    have hsum : (∑ h, w h * (membershipCount (isPoolMiss ∘ h) : ℝ)) =
        poolMissExpectation s R q := by
      unfold poolMissExpectation
      rw [← Equiv.sum_comp (permutePattern σ PoolStepOutcome).symm]
      exact sum_congr rfl fun h _ => by
        simp only [w, Equiv.apply_symm_apply]
        rw [he ((permutePattern σ PoolStepOutcome).symm h), Equiv.apply_symm_apply]
    rw [hsum]
    apply hs.trans
    have hD := pool_entropy_nonnegative (hkL.trans hL) p hp hRank
    have h₀ := mul_nonneg (le_max_left (0 : ℝ) poolTailConstant)
      (div_nonneg hD (by linarith : 0 ≤ Real.log R))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith [le_max_right (0 : ℝ) poolTailConstant]
  · have h := pool_projected_entropy s R hR₁ q hq hr hinit
    change _ ≤ 5 * relativeEntropy univ q (poolUniformPattern M k) at h
    rw [pool_order_entropy] at h
    unfold relativeEntropy at h ⊢
    rw [← Equiv.sum_comp (permutePattern σ PoolLevel)] at h
    simp only [w, pool_push_permute, permute_pattern_comp, permutePattern_count] at *
    exact h

end WindowCompare
