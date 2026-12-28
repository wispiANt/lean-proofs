module

public import FixedProof.Exchange.Transpositions

@[expose] public section

/-! Triangle inequalities for the two terminal exchange envelopes. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [DecidableEq α]

noncomputable def norm₂ (f : Ω → ℝ) : ℝ := √(EE fun w => f w ^ 2)

theorem norm₂_nonneg (f : Ω → ℝ) : 0 ≤ norm₂ f := Real.sqrt_nonneg _

theorem norm₂_sq (f : Ω → ℝ) : norm₂ f ^ 2 = EE (fun w => f w ^ 2) :=
  Real.sq_sqrt (EE_nonneg fun _ => sq_nonneg _)

theorem norm₂_mono {f g : Ω → ℝ} (h : ∀ w, |f w| ≤ |g w|) : norm₂ f ≤ norm₂ g := by
  unfold norm₂
  refine Real.sqrt_le_sqrt (EE_mono fun w => ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h w) 2

theorem norm₂_scale (c : ℝ) (f : Ω → ℝ) : norm₂ (fun w => c * f w) = |c| * norm₂ f := by
  unfold norm₂
  simp only [mul_pow, EE_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem norm₂_add (f g : Ω → ℝ) : norm₂ (fun w => f w + g w) ≤ norm₂ f + norm₂ g := by
  have h : (fun w => (f w + g w) ^ 2) =
      fun w => f w ^ 2 + (2 * (f w * g w) + g w ^ 2) := by
    funext w
    ring
  refine (Real.sqrt_le_iff.2 ⟨add_nonneg (norm₂_nonneg _) (norm₂_nonneg _), ?_⟩)
  rw [h, EE_add, EE_add, EE_mul, ← norm₂_sq, ← norm₂_sq]
  have c : EE (fun w => f w * g w) ≤ norm₂ f * norm₂ g := EΩ_cs f g
  nlinarith

theorem norm₂_sqrt_mul {f g : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) :
    norm₂ (fun w => √(f w) * √(g w)) ≤ √(norm₂ f * norm₂ g) := by
  unfold norm₂ at *
  apply Real.sqrt_le_sqrt
  simp_rw [mul_pow, Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)]
  exact EΩ_cs f g

variable (η : Equiv.Perm α →* Equiv.Perm Ω)

theorem swapGam_nonneg (f : Ω → ℝ) (w : Ω) : 0 ≤ swapGam η f w :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem swapDir_add (f g : Ω → ℝ) (w : Ω) :
    swapDir η (fun v => f v + g v) w = swapDir η f w + swapDir η g w := by
  unfold swapDir
  simp only [add_sub_add_comm, expect_add_distrib]

theorem swapDir_scale (c : ℝ) (f : Ω → ℝ) (w : Ω) :
    swapDir η (fun v => c * f v) w = c * swapDir η f w := by
  unfold swapDir
  simp only [← mul_sub, ← mul_expect]

theorem swapGam_scale (c : ℝ) (f : Ω → ℝ) (w : Ω) :
    swapGam η (fun v => c * f v) w = c ^ 2 * swapGam η f w := by
  unfold swapGam
  simp only [← mul_sub, mul_pow, ← mul_expect]

theorem gam_norm_add [Nonempty α] (f g : Ω → ℝ) :
    √(norm₂ (swapGam η (fun w => f w + g w))) ≤
      √(norm₂ (swapGam η f)) + √(norm₂ (swapGam η g)) := by
  let F := swapGam η f
  let G := swapGam η g
  have F0 : ∀ w, 0 ≤ F w := swapGam_nonneg η f
  have G0 : ∀ w, 0 ≤ G w := swapGam_nonneg η g
  have pt (w : Ω) : swapGam η (fun v => f v + g v) w ≤
      F w + (2 * (√(F w) * √(G w)) + G w) := by
    let df := fun p : α × α => f (η (Equiv.swap p.1 p.2) w) - f w
    let dg := fun p : α × α => g (η (Equiv.swap p.1 p.2) w) - g w
    have e : swapGam η (fun v => f v + g v) w =
        EE (fun p => df p ^ 2 + (2 * (df p * dg p) + dg p ^ 2)) := by
      unfold EE swapGam
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
      dsimp [df, dg]
      ring
    have eF : EE (fun p => df p ^ 2) = F w := by
      unfold EE F swapGam
      rw [← univ_product_univ, expect_product]
    have eG : EE (fun p => dg p ^ 2) = G w := by
      unfold EE G swapGam
      rw [← univ_product_univ, expect_product]
    rw [e, EE_add, EE_add, EE_mul, eF, eG]
    have cs := EΩ_cs df dg
    change EE (fun p => df p * dg p) ≤ √(EE fun p => df p ^ 2) * √(EE fun p => dg p ^ 2) at cs
    rw [eF, eG] at cs
    linarith
  have h := norm₂_mono (f := swapGam η (fun w => f w + g w))
    (g := fun w => F w + (2 * (√(F w) * √(G w)) + G w)) (fun w => by
      rw [abs_of_nonneg (swapGam_nonneg η _ _), abs_of_nonneg (add_nonneg (F0 w) (add_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (G0 w)))]
      exact pt w)
  have u := norm₂_add F (fun w => 2 * (√(F w) * √(G w)) + G w)
  have v := norm₂_add (fun w => 2 * (√(F w) * √(G w))) G
  rw [norm₂_scale, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at v
  have m := norm₂_sqrt_mul F0 G0
  have f0 := norm₂_nonneg F
  have g0 := norm₂_nonneg G
  have e : (√(norm₂ F) + √(norm₂ G)) ^ 2 =
      norm₂ F + (2 * √(norm₂ F * norm₂ G) + norm₂ G) := by
    rw [Real.sqrt_mul f0]
    nlinarith [Real.sq_sqrt f0, Real.sq_sqrt g0]
  apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [e]
  linarith

theorem norm₂_sum {I : Type*} (J : Finset I) (f : I → Ω → ℝ) :
    norm₂ (fun w => ∑ i ∈ J, f i w) ≤ ∑ i ∈ J, norm₂ (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [norm₂, EE_const]
  | insert i J hi ih =>
    simp only [sum_insert hi]
    exact (norm₂_add _ _).trans (add_le_add_right ih _)

theorem swapDir_sum {I : Type*} (J : Finset I) (f : I → Ω → ℝ) (w : Ω) :
    swapDir η (fun v => ∑ i ∈ J, f i v) w = ∑ i ∈ J, swapDir η (f i) w := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [swapDir]
  | insert i J hi ih =>
    simp only [sum_insert hi, swapDir_add, ih]

set_option maxHeartbeats 500000 in
theorem gam_norm_sum [Nonempty α] {I : Type*} (J : Finset I) (f : I → Ω → ℝ) :
    √(norm₂ (swapGam η (fun w => ∑ i ∈ J, f i w))) ≤
      ∑ i ∈ J, √(norm₂ (swapGam η (f i))) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [swapGam, norm₂, EE_const]
  | insert i J hi ih =>
    simp only [sum_insert hi]
    exact (gam_norm_add η _ _).trans (add_le_add_right ih _)

theorem shift_dir (c : ℝ) (f : Ω → ℝ) (w : Ω) :
    swapDir η (fun v => c + f v) w = swapDir η f w := by simp [swapDir]

theorem shift_gam (c : ℝ) (f : Ω → ℝ) (w : Ω) :
    swapGam η (fun v => c + f v) w = swapGam η f w := by
  unfold swapGam
  simp only [add_sub_add_left_eq_sub]

end Exchange
