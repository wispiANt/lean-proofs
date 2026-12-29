module
public import Critical.CentralBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem large_near (r N : ℕ) {γ : ℝ} (g : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {c : Fin r → ℕ},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε → (∑ m, c m)+1 = n →
    1/4-√ε ≤ score p (block n c) → N ≤ n ∧ |cdf n (1/3) (c i)-1/2| < γ := by
  let u := 1/(2*(3:ℝ)^N)
  have v : 0 < u := by unfold u; positivity
  filter_upwards [near_block r,(eps_zero.sqrt.const_mul 10).eventually
    (gt_mem_nhds (show 10*√0 < (min u γ)^2 by rw [sqrt_zero,mul_zero]; positivity))]
    with ε h b
  intro n p i j c hp ne x y e z
  have w := (h hp ne x y e z).2.2.trans_lt b
  have a : |cdf n (1/3) (c i)-1/2| < min u γ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [sq_abs]
  refine ⟨?_,a.trans_le (min_le_right _ _)⟩
  by_contra! d
  have q : 1/(2*(3:ℝ)^n) ≤ |cdf n (1/3) (c i)-1/2| := by
    simpa [cdf] using odd_gap (by decide : Odd 3) (ball (univ : PointSet n) (c i))
  exact ((q.trans_lt a).trans_le (min_le_left _ _)).not_ge
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) d.le) (by norm_num)))

theorem block_shape (r : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {c : Fin r → ℕ},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε → (∑ m, c m)+1 = n →
    1/4-√ε ≤ score p (block n c) → ∑ m ∈ One.rest i j, c m = 0 := by
  obtain ⟨K,γ,w,g,H⟩ := central_band
  obtain ⟨N,l⟩ := eventually_atTop.1 H
  obtain ⟨ρ,u,f⟩ := no_extra w
  filter_upwards [near_block r,large_near r N (lt_min g (by norm_num : (0:ℝ)<1/10)),f,
    (eps_zero.sqrt.const_mul 10).eventually (gt_mem_nhds (by simpa using u))] with ε h q t z
  intro n p i j c hp ne x y e b
  obtain ⟨m,d,_⟩ := h hp ne x y e b
  obtain ⟨v,a⟩ := q hp ne x y e b
  obtain ⟨s,r⟩ := l n v
  have j' := rare_failure hp (One.rest i j) n c
  rw [rest_share hp ne y] at j'
  have V : c i + (c j + ∑ m ∈ One.rest i j, c m) = ∑ m, c m := by
    rw [One.rest,add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),add_sum_erase _ _ (mem_univ _)]
  apply t (b := c j) (a := c i) (n := n) (by omega) (j'.trans (d.trans z.le)) m
    (by linarith [(abs_lt.mp (a.trans_le (min_le_right _ _))).2]) _ r
  by_contra! o
  have v : cdf n (1/3) (c i) ≤ μ (1/3) (cutoff n (n*(1/3)-√n)) :=
    mass_mono (by constructor <;> norm_num) (cutoff_eq.symm.subset.trans (cutoff_mono n o.le))
  linarith [(abs_lt.mp (a.trans_le (min_le_left _ _))).1]
end Critical.Obstruction
