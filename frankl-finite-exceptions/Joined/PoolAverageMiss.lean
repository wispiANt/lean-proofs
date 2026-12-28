module

public import Joined.PoolRandomOrder
public import Joined.PoolSwitchTail

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowCompare

theorem sum_projected_weight {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq Λ]
    (q : Ω → Λ) (p : Ω → ℝ) (f : Λ → ℝ) :
    (∑ h, p h * f (q h)) = ∑ x, (∑ h, if q h = x then p h else 0) * f x := by
  rw [← sum_fiberwise_of_maps_to (g := q) (t := univ) (fun h _ => mem_univ (q h))]
  exact sum_congr rfl fun x _ => by
    rw [← sum_filter, sum_mul]
    exact sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]

noncomputable def poolMissExpectation {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (p : (Fin M → Bool) → ℝ) : ℝ :=
  ∑ h, finiteTraceMass (poolProcess initial R p) M h * (membershipCount (isPoolMiss ∘ h) : ℝ)

noncomputable def poolTailConstant : ℝ := ∑' j : ℕ, 2 * j * Real.exp (-(j : ℝ)/8)

theorem pool_tail_summable : Summable (fun j : ℕ => 2 * (j : ℝ) * Real.exp (-(j : ℝ)/8)) := by
  have hh : ‖Real.exp (-(1 : ℝ)/8)‖ < 1 :=
    (Real.norm_of_nonneg (Real.exp_pos _).le).trans_lt
      (Real.exp_lt_one_iff.mpr (by norm_num))
  convert (summable_pow_mul_geometric_of_norm_lt_one 1 hh).mul_left (2 : ℝ) using 1
  funext j
  simp only [pow_one, ← Real.exp_nat_mul]
  ring_nf

theorem pool_good_order {M k L : ℕ} (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (hkL : k ≤ L) (hL : L ≤ M) {t R : ℝ} (ht : 4 ≤ t) (hR : R = t^4)
    (hcap : R*k ≤ L) (hlog : 4 ≤ Real.log R) :
    ∃ σ : Equiv.Perm (Fin M),
      poolMissExpectation ⟨k,k,L,false⟩ R (poolOrderLaw p σ) ≤
        8 / Real.log R * relativeEntropy univ p (poolUniformPattern M k) + poolTailConstant := by
  classical
  let s : PoolCounts := ⟨k,k,L,false⟩
  have hinit : s.Valid M := ⟨hkL.trans hL,hkL,hL,fun _ => le_rfl⟩
  have h₁₆ : 16 ≤ R := by
    rw [hR]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    linarith
  have hR₁ : 1 < R := by linarith
  have hroot : Real.sqrt R = t^2 := by
    rw [hR, show t^4 = (t^2)^2 by ring, Real.sqrt_sq (sq_nonneg t)]
  let w (σ : Equiv.Perm (Fin M)) := finiteTraceMass (poolProcess s R (poolOrderLaw p σ)) M
  let C := 8 / Real.log R * relativeEntropy univ p (poolUniformPattern M k)
  let f (σ : Equiv.Perm (Fin M)) (j : ℕ) :=
    ∑ h, w σ h * (if poolTailEvent k t j h then (j : ℝ) else 0)
  have hw (σ : Equiv.Perm (Fin M)) (h : Fin M → PoolStepOutcome) : 0 ≤ w σ h :=
    pool_process_nonnegative s R _ M h
  have hpath (σ : Equiv.Perm (Fin M)) :
      poolMissExpectation s R (poolOrderLaw p σ) ≤ C + ∑ j ∈ range (k+1), f σ j := by
    have hpre := pool_early_miss_budget s R hR₁ hlog _ (pool_order_law p hp σ)
      (pool_order_rank p hRank σ) hinit
    change (∑ h, w σ h * traceReward (poolEarlyMiss s R) M h) ≤
      4 / Real.log R * relativeEntropy univ (poolOrderLaw p σ) (poolUniformPattern M k) at hpre
    rw [pool_order_entropy] at hpre
    calc
      _ ≤ ∑ h, w σ h * (2 * traceReward (poolEarlyMiss s R) M h +
          ∑ j ∈ range (k+1), if poolTailEvent k t j h then (j : ℝ) else 0) := by
        apply sum_le_sum
        intro h _
        rcases (hw σ h).eq_or_lt with he | hx
        · change w σ h * _ ≤ _
          rw [← he, zero_mul, zero_mul]
        · apply mul_le_mul_of_nonneg_left _ hx.le
          obtain ⟨ha,hb,hc⟩ := pool_process_output_ranks s R hR₁ _ (pool_order_law p hp σ)
            (pool_order_rank p hRank σ) hinit h hx
          exact pool_switch_path_bound s R t h₁₆ hroot rfl rfl h ha hb hc
      _ = 2 * (∑ h, w σ h * traceReward (poolEarlyMiss s R) M h) + ∑ j ∈ range (k+1), f σ j := by
        simp only [mul_add, sum_add_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum, f]
        congr 1
        simp only [Finset.mul_sum]
        exact sum_comm
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        change _ ≤ 8 / Real.log R * relativeEntropy univ p (poolUniformPattern M k)
        convert mul_le_mul_of_nonneg_left hpre (by norm_num : (0 : ℝ) ≤ 2) using 1
        ring
  have htail (j : ℕ) (hj : j ≤ k) :
      Last.avg M 0 (fun σ => f σ j) ≤ 2 * (j : ℝ) * Real.exp (-(j : ℝ)/8) := by
    by_cases hj₀ : j = 0
    · subst j
      simp [f]
    have hjp := Nat.pos_of_ne_zero hj₀
    let S := poolFixedCut M k t j
    let F (X : Finset (Fin M)) : ℝ := if j ≤ (X ∩ S).card then 1 else 0
    let G (Q : Finset (Fin M)) : ℝ := if ((Q ∩ S).card : ℝ) ≤ t^2*j then 1 else 0
    have hcut := pool_switch_cut_tails (M := (univ : Finset (Fin M))) (S := S)
      (subset_univ S) hjp hj (by simpa using hL) ht (by simpa [← hR] using hcap)
      (by simpa using pool_fixed_cut_card M k j hj (hjp.trans_le hj) (by linarith : 1 ≤ t))
    have hstep (σ : Equiv.Perm (Fin M)) :
        f σ j ≤ (j : ℝ) *
          ((∑ x, poolOrderLaw p σ x * F (membershipRow x)) + smean univ L G) := by
      calc
        _ ≤ ∑ h, w σ h * ((j : ℝ) *
            (F (membershipRow (Prod.fst ∘ h)) + G (membershipRow (poolMembership ∘ h)))) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hw σ h)
          dsimp only [poolTailEvent, F, G, S]
          by_cases hX : j ≤ (membershipRow (Prod.fst ∘ h) ∩ poolFixedCut M k t j).card <;>
            by_cases hQ : ((membershipRow (poolMembership ∘ h) ∩ poolFixedCut M k t j).card : ℝ) ≤ t^2*j <;>
            simp [hX,hQ]
          linarith [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by
          simp only [mul_left_comm _ (j : ℝ), ← mul_sum]
          congr 1
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · have he := sum_projected_weight (fun h : Fin M → PoolStepOutcome => Prod.fst ∘ h)
                (w σ) (F ∘ membershipRow)
            simp only [Function.comp_apply] at he
            rw [he]
            exact sum_congr rfl fun x _ => by
              rw [show (∑ h, if Prod.fst ∘ h = x then w σ h else 0) = poolOrderLaw p σ x from
                (pool_process_original s R _ (pool_order_law p hp σ) M x).trans (prefix_law_full _ _)]
          · have he := sum_projected_weight (fun h : Fin M → PoolStepOutcome => poolMembership ∘ h)
                (w σ) (G ∘ membershipRow)
            simp only [Function.comp_apply] at he
            rw [he, ← pool_uniform_pattern_average]
            exact sum_congr rfl fun x _ => by
              rw [show (∑ h, if poolMembership ∘ h = x then w σ h else 0) = poolUniformPattern M L x from
                pool_process_pool_law s R _ hL x]
    refine (Last.avg_mono (fun σ _ => hstep σ)).trans ?_
    rw [Last.avg_mul, Last.avg_add, Last.avg_const, pool_random_order_marginal p hp hRank F]
    have hF : smean univ k F ≤ Real.exp (-(j : ℝ)/8) := by
      convert hcut.1 using 2
      simp [F, sprob, smean]
    have hG : smean univ L G ≤ Real.exp (-(j : ℝ)/8) := hcut.2
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hF hG) (Nat.cast_nonneg (α := ℝ) j)]
  have havg : Last.avg M 0 (fun σ => poolMissExpectation s R (poolOrderLaw p σ)) ≤ C + poolTailConstant := by
    refine (Last.avg_mono (fun σ _ => hpath σ)).trans ?_
    rw [Last.avg_add, Last.avg_const, Last.avg_sum]
    refine add_le_add le_rfl ((sum_le_sum fun j hj => htail j (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_)
    exact pool_tail_summable.sum_le_tsum _ (fun j _ => by positivity)
  rw [Last.avg_eq] at havg
  obtain ⟨σ,_,hσ⟩ := exists_le_of_expect_le (univ_nonempty : (univ : Finset (Last.sides M 0)).Nonempty) havg
  exact ⟨σ.1,hσ⟩

end WindowCompare
