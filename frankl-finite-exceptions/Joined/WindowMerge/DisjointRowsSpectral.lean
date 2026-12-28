module

public import Joined.Last.LevelsD

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowMerge

noncomputable section

private theorem disjoint_degree_zero_of_centered {Λ : Type*} [DecidableEq Λ]
    (I : Finset Λ) (b : ℕ) (g : Finset Λ → ℝ)
    (h : ∑ X ∈ I.powersetCard b, g X = 0) : pr I b 0 (res I b g) = 0 := by
  rw [pr_apply,V_zero]
  have hz : res I b g ∈ (V I b 1)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    have hsub : V I b 1 ≤ (Submodule.span ℝ {res I b g})ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨J,⟨_,hJ⟩,rfl⟩
      have hempty : J = ∅ := Finset.card_eq_zero.1 (by omega)
      subst J
      apply (Submodule.mem_orthogonal _ _).2
      intro y hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [inner_smul_left,inner_res]
      simp [sub,h]
    intro y hy
    have hz := (Submodule.mem_orthogonal _ _).1 (hsub hy) (res I b g) (Submodule.mem_span_singleton_self _)
    rw [← real_inner_comm]
    exact hz
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hz]
  simp

/-- Disjoint averaging contracts the centered mean-square norm by
the degree-one multiplier. All higher multipliers are bounded by
the first one. -/
theorem centered_disjoint_average_ms {Λ : Type*} [DecidableEq Λ]
    (I : Finset Λ) (a b : ℕ) (hab : a+b ≤ I.card) (ha : a < I.card) (hb : b < I.card)
    (g : Finset Λ → ℝ) (hg : ∑ X ∈ I.powersetCard b, g X = 0) :
    ms I a (dis I b g) ≤
      (((a:ℝ)/(I.card-b:ℕ))*((b:ℝ)/(I.card-a:ℕ)))*ms I b g := by
  let c := (a:ℝ)/(I.card-b:ℕ)
  let d := (b:ℝ)/(I.card-a:ℕ)
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hc₁ : c ≤ 1 := (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hb)).2
    (by exact_mod_cast (show a ≤ I.card-b by omega))
  have hd₁ : d ≤ 1 := (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt ha)).2
    (by exact_mod_cast (show b ≤ I.card-a by omega))
  rw [ms_dis hab,ms_split (B := b),← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  by_cases hj : j = 0
  · subst j
    simp [disjoint_degree_zero_of_centered I b g hg]
  · have hpos : 1 ≤ j := Nat.pos_of_ne_zero hj
    have hc := (cf_le (j := j) (show b+a ≤ I.card by omega) hb).trans
      ((pow_le_pow_of_le_one hc₀ hc₁ hpos).trans_eq (pow_one c))
    have hd := (cf_le (j := j) hab ha).trans ((pow_le_pow_of_le_one hd₀ hd₁ hpos).trans_eq (pow_one d))
    have he : tsq b a I.card j ≤ c*d := by
      exact mul_le_mul hc hd (cf_nonneg _ _ _ _) hc₀
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

private theorem slice_abs_pairing_le_ms {Λ : Type*} [DecidableEq Λ]
    (I : Finset Λ) (a : ℕ) (ha : a ≤ I.card) (f g : Finset Λ → ℝ) :
    |𝔼 X ∈ I.powersetCard a, f X*g X| ≤ Real.sqrt (ms I a f)*Real.sqrt (ms I a g) := by
  have hc : (0:ℝ) < I.card.choose a := by exact_mod_cast Nat.choose_pos ha
  rw [expect_eq_sum_div_card,card_powersetCard,← inner_res,abs_div,abs_of_pos hc]
  have h := div_le_div_of_nonneg_right (abs_real_inner_le_norm (res I a f) (res I a g)) hc.le
  refine h.trans_eq ?_
  rw [ms_eq,ms_eq,Real.sqrt_div (sq_nonneg _),Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_mul_div_comm,← sq,Real.sq_sqrt hc.le]

/-- For two disjoint uniform rows, a centered test on the second
row has its covariance with the first bounded by the product of
the two L² norms and the first harmonic multiplier. -/
theorem centered_disjoint_rows_covariance {Λ : Type*} [DecidableEq Λ]
    (I : Finset Λ) (a b : ℕ) (hab : a+b ≤ I.card) (ha : a < I.card) (hb : b < I.card)
    (f g : Finset Λ → ℝ) (hg : ∑ X ∈ I.powersetCard b, g X = 0) :
    |Last.Lev.realExpect (I.powersetCard a) (fun X => f X*dis I b g X)| ≤
      Real.sqrt (((a:ℝ)/(I.card-b:ℕ))*((b:ℝ)/(I.card-a:ℕ))) *
        Real.sqrt (ms I a f)*Real.sqrt (ms I b g) := by
  let c := ((a:ℝ)/(I.card-b:ℕ))*((b:ℝ)/(I.card-a:ℕ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp := centered_disjoint_average_ms I a b hab ha hb g hg
  refine (slice_abs_pairing_le_ms I a (by omega) f (dis I b g)).trans ?_
  change _ ≤ Real.sqrt c*Real.sqrt (ms I a f)*Real.sqrt (ms I b g)
  calc
    _ ≤ Real.sqrt (ms I a f)*Real.sqrt (c*ms I b g) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hc]; ring

end
end WindowMerge
