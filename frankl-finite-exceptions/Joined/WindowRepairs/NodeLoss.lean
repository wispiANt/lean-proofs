module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Joined.WindowRepairs.Sequence
public import Joined.WindowRepairs.TiltForm

@[expose] public section

/-! The loss at one node of the tree: the integral over the displacement of the probability of
an event of pools, with the weight `1+|s|^h`. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge MeasureTheory
open scoped BigOperators Topology

/-- `∫_{|s| ≤ S} (1+|s|^h) P_s(E) ds`. The part `1` is the loss of the mean of the cutoff, the
part `|s|^h` the loss of its `h`-th absolute moment up to the factor `h`. -/
noncomputable def nodeLoss {N : ℕ} (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (l d S : ℝ) (h : ℕ) (E : Row N → Prop) : ℝ :=
  ∫ s in Set.Icc (-S) S, (1+|s|^h)*
    tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) fun U => ind (E U)

section
variable {N K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
  [DecidableEq O] {v : Fin N → ℝ} {l d a τ : ℝ}

/-- Positivity of the pool law for clipped pairs. -/
theorem tilt_nonneg {t : ℝ} (hl : 0 < l) (hv : ∀ i j, |t/l*(v i-v j)| ≤ 1)
    {f : Row N → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  have h := tilted_pool_nonneg (K := K) (I := I) (O := O) (fun i => t/l*v i) l l hl.le
    (abs_of_pos hl).le f hf (fun i j => by rw [← mul_sub]; exact hv i j)
  convert h using 1
  unfold tiltedPoolExpect
  have hs (j : ℕ) : (1:(PoolPositions K I O ≃ Fin N) → ℝ)+(t/l) • poolSlot v j =
      1+(l/l) • poolSlot (fun i => t/l*v i) j := by
    funext p
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_self hl.ne',one_mul,poolSlot]
    split_ifs
    · rw [mul_sub]
    · rw [mul_zero]
  simp only [hs]

/-- 12.2(b), (d) for an event of pools with a score in `[0,C₀a]`. -/
theorem tilt_event {G : Row N → ℝ} {k : ℕ} {e σ C₀ s : ℝ} (ha : 0 < a)
    (hσ : 2*a/5 ≤ σ) (hσ₁ : σ ≤ a) (hG : rowAvg k univ (fun U => |G U-1|^2) ≤ e)
    {E : Row N → Prop} (hE : ∀ U, E U → 0 ≤ score v U ∧ score v U ≤ C₀*a) :
    rowAvg k univ (fun U => ind (E U)*(G U*proxy v σ s U)) ≤
      Real.exp (2*C₀^2*a)*Real.exp (-(s^2/(4*a)))*
        (2*rowAvg k univ (fun U => ind (E U))+e) := by
  have hσ₀ : 0 < σ := by linarith [show 0 < 2*a/5 by positivity]
  let A := Real.exp (2*C₀^2*a)*Real.exp (-(s^2/(4*a)))
  have hA : 0 < A := by positivity
  calc
    _ ≤ rowAvg k univ (fun U => A*(2*ind (E U)+|G U-1|^2)) := by
      refine rowAvg_mono fun U _ _ => ?_
      by_cases hU : E U
      swap
      · rw [ind_false hU]; simp only [zero_mul,mul_zero,zero_add]; positivity
      rw [ind_true hU,one_mul,mul_one]
      obtain ⟨hW,hW₁⟩ := hE U hU
      set W := score v U
      have hp : proxy v σ s U ≤ A := by
        unfold proxy; simp only [A]
        rw [← Real.exp_add,Real.exp_le_exp]
        have h₁ : -(s*W+s^2/2)/σ = W^2/(2*σ)-(s+W)^2/(2*σ) := by field_simp; ring
        have hWW : W^2 ≤ (C₀*a)^2 := pow_le_pow_left₀ hW hW₁ 2
        have h₂ : W^2/(2*σ) ≤ 5/4*C₀^2*a := by
          rw [div_le_iff₀ (by positivity)]
          calc
            W^2 ≤ (C₀*a)^2 := hWW
            _ = 5/4*C₀^2*a*(2*(2*a/5)) := by ring
            _ ≤ _ := by gcongr
        have h₃ : (s+W)^2/(2*a) ≤ (s+W)^2/(2*σ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have h₄ : s^2/(4*a)-C₀^2*a/2 ≤ (s+W)^2/(2*a) := by
          rw [le_div_iff₀ (by positivity)]
          have : (s^2/(4*a)-C₀^2*a/2)*(2*a) = s^2/2-(C₀*a)^2 := by field_simp; ring
          rw [this]; nlinarith [sq_nonneg (s+2*W)]
        rw [h₁]
        have : 0 ≤ C₀^2*a := by positivity
        linarith
      have hp₀ : 0 < proxy v σ s U := Real.exp_pos _
      have hGU : G U ≤ 2+|G U-1|^2 := by
        have := le_abs_self (G U-1)
        nlinarith [sq_nonneg (|G U-1|-1)]
      calc
        G U*proxy v σ s U ≤ (2+|G U-1|^2)*proxy v σ s U :=
          mul_le_mul_of_nonneg_right hGU hp₀.le
        _ ≤ (2+|G U-1|^2)*A := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := mul_comm _ _
    _ = A*(2*rowAvg k univ (fun U => ind (E U))+rowAvg k univ (fun U => |G U-1|^2)) := by
      rw [rowAvg_mul,rowAvg_add,rowAvg_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hA.le

end

/-- The weights of the normal law with variance `2a`. -/
noncomputable def gauss (a : ℝ) (h j : ℕ) : ℝ :=
  ∫ s : ℝ, (1+|s|^h)*(1+|s|)^j*Real.exp (-(s^2/(4*a)))

theorem weight_le {a : ℝ} (ha : 0 < a) (h j : ℕ) (s : ℝ) :
    (1+|s|^h)*(1+|s|)^j*Real.exp (-(s^2/(4*a))) ≤
      (1+h.factorial)*j.factorial*Real.exp (1+8*a)*Real.exp (-(1/(8*a))*s^2) := by
  have hs := abs_nonneg s
  have h₁ : 1+|s|^h ≤ (1+h.factorial)*Real.exp |s| := by
    have h₂ : (1:ℝ) ≤ Real.exp |s| := Real.one_le_exp hs
    have h₃ := Real.pow_div_factorial_le_exp |s| hs h
    rw [div_le_iff₀ (by positivity)] at h₃
    linarith
  have h₂ : (1+|s|)^j ≤ j.factorial*Real.exp (1+|s|) := by
    have h₃ := Real.pow_div_factorial_le_exp (1+|s|) (by positivity) j
    rw [div_le_iff₀ (by positivity)] at h₃
    linarith
  have h₃ : |s|+(1+|s|)-s^2/(4*a) ≤ (1+8*a)-1/(8*a)*s^2 := by
    have : 2*|s| ≤ s^2/(8*a)+8*a := by
      rw [← sq_abs s]
      have : |s|^2/(8*a)+8*a-2*|s| = (|s|-8*a)^2/(8*a) := by field_simp; ring
      nlinarith [show 0 ≤ (|s|-8*a)^2/(8*a) by positivity]
    have h₄ : s^2/(4*a) = s^2/(8*a)+1/(8*a)*s^2 := by field_simp; ring
    rw [h₄]; linarith
  calc
    _ ≤ ((1+h.factorial)*Real.exp |s|)*(j.factorial*Real.exp (1+|s|))*
        Real.exp (-(s^2/(4*a))) := by gcongr
    _ = (1+h.factorial)*j.factorial*Real.exp (|s|+(1+|s|)-s^2/(4*a)) := by
      rw [sub_eq_add_neg,Real.exp_add (|s|+(1+|s|)),Real.exp_add |s| (1+|s|)]; ring
    _ ≤ (1+h.factorial)*j.factorial*Real.exp ((1+8*a)-1/(8*a)*s^2) := by gcongr
    _ = _ := by rw [mul_assoc _ (Real.exp _),← Real.exp_add]; congr 2; ring

theorem gauss_integrable {a : ℝ} (ha : 0 < a) (h j : ℕ) :
    Integrable fun s : ℝ => (1+|s|^h)*(1+|s|)^j*Real.exp (-(s^2/(4*a))) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 1/(8*a)) (by positivity)).const_mul
    ((1+h.factorial)*j.factorial*Real.exp (1+8*a))) ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ =>
      (1+|s|^h)*(1+|s|)^j*Real.exp (-(s^2/(4*a)))).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact weight_le ha h j s

theorem gauss_nonneg (a : ℝ) (h j : ℕ) : 0 ≤ gauss a h j :=
  integral_nonneg fun s => by positivity

theorem gauss_le {a : ℝ} (ha : 1 ≤ a) (h : ℕ) :
    gauss a h 0 ≤ (1+h.factorial)*(Real.exp (1+8*a)*(8*a*Real.pi)) := by
  have ha₀ : 0 < a := by linarith
  have h₁ := integral_mono (gauss_integrable ha₀ h 0)
    ((integrable_exp_neg_mul_sq (b := 1/(8*a)) (by positivity)).const_mul
    ((1+h.factorial)*(0:ℕ).factorial*Real.exp (1+8*a))) (weight_le ha₀ h 0)
  refine h₁.trans ?_
  rw [integral_const_mul,integral_gaussian]
  have h₂ : √(Real.pi/(1/(8*a))) ≤ 8*a*Real.pi := by
    have h₃ : Real.pi/(1/(8*a)) = 8*a*Real.pi := by field_simp
    rw [h₃,Real.sqrt_le_left (by positivity)]
    have h₄ : 1 ≤ 8*a*Real.pi := by nlinarith [Real.pi_gt_three]
    exact le_self_pow₀ h₄ two_ne_zero
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one]
  rw [mul_assoc]
  gcongr

/-- The loss at a node of fixed size from the uniform probability of the event. -/
theorem node_loss_bound (a R γ C₀ : ℝ) (h : ℕ) (ha : 1 ≤ a) (hR : 0 ≤ R) (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1/5) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {N K : ℕ} {I : Type u₁} {O : Type u₂}
      [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (l d : ℝ),
      PoolData K I O v l d a τ → l = γ*a*d → ∀ E : Row N → Prop,
        (∀ U, E U → 0 ≤ score v U ∧ score v U ≤ C₀*a) →
        nodeLoss K I O v l d (R*√(Real.log (1/τ))) h E ≤
          2*Real.exp (2*C₀^2*a)*gauss a h 0*
            rowAvg (K+Fintype.card I) univ (fun U => ind (E U))+B*τ^2 := by
  have ha₀ : 0 < a := by linarith
  obtain ⟨B₀,hB₀,hform⟩ := tilt_form.{u₁,u₂} a R γ ha hγ hγ₁
  let A := Real.exp (2*C₀^2*a)
  have hA : 0 < A := Real.exp_pos _
  have hg₁ := gauss_nonneg a h 28
  refine ⟨A*B₀*gauss a h 28+1,by positivity,?_⟩
  have hclip : ∀ᶠ τ : ℝ in 𝓝[>] 0, 2*R*√τ ≤ γ := by
    have h₁ : Tendsto (fun τ : ℝ => 2*R*√τ) (𝓝[>] 0) (𝓝 (2*R*√0)) :=
      ((Real.continuous_sqrt.const_mul _).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero,mul_zero] at h₁
    exact h₁.eventually_le_const hγ
  filter_upwards [hform,hclip,eventually_mem_nhdsWithin] with τ hτ hc hτ₀
  have hτ₀ : 0 < τ := hτ₀
  intro N K I O _ _ _ _ v l d hP hl E hE
  have hd := hP.d_pos
  have hl₀ : 0 < l := by rw [hl]; positivity
  set S := R*√(Real.log (1/τ))
  set k := K+Fintype.card I
  let P := rowAvg k univ fun U : Row N => ind (E U)
  have hP₀ : 0 ≤ P := rowAvg_nonneg fun _ _ _ => ind_nonneg _
  have hkN : (k:ℝ) ≤ 3/5*N := by have := hP.part; linarith
  have hN₀ : (0:ℝ) < N := by
    have h₁ := hP.size
    have : (0:ℝ) < k := by change (0:ℝ) < ((K+Fintype.card I:ℕ):ℝ); rw [h₁]; positivity
    linarith
  have hσe : (k:ℝ)*(N-k)/(N*d) = a*(1-k/N) := by
    have h₁ : (k:ℝ) = a*d := hP.size
    calc
      _ = (k/d)*((N-k)/N) := by field_simp
      _ = _ := by rw [h₁]; field_simp
  have hkk : (k:ℝ)/N ≤ 3/5 := by rw [div_le_iff₀ hN₀]; exact hkN
  have hkk₀ : (0:ℝ) ≤ k/N := by positivity
  have hS (s : ℝ) (hs : |s| ≤ S) :
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (fun U => ind (E U)) ≤
        A*Real.exp (-(s^2/(4*a)))*(2*P+B₀*((1+|s|)^14*τ)^2) := by
    obtain ⟨G,h₁,h₂⟩ := hτ (O := O) v l s d hP hl hs
    rw [h₁]
    refine tilt_event ha₀ ?_ ?_ h₂ hE
    · rw [hσe]; nlinarith
    · rw [hσe]; nlinarith
  have hτs : τ*√(Real.log (1/τ)) ≤ √τ := by
    have h₁ : Real.log (1/τ) ≤ 1/τ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc
      _ ≤ τ*√(1/τ) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hτ₀.le
      _ = √τ := by
        rw [Real.sqrt_div zero_le_one,Real.sqrt_one,mul_one_div]
        exact Real.div_sqrt
  have hpos (s : ℝ) (hs : |s| ≤ S) :
      0 ≤ tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (fun U => ind (E U)) := by
    refine tilt_nonneg hl₀ (fun i j => ?_) fun U => ind_nonneg _
    have h₁ : |v i-v j| ≤ 2*τ := by linarith [abs_sub (v i) (v j),hP.bound i,hP.bound j]
    have h₂ : |-s*d/l| = |s|/(γ*a) := by
      rw [hl,abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by positivity : 0 < γ*a*d)]
      field_simp
    rw [abs_mul,h₂,div_mul_eq_mul_div,div_le_one (by positivity)]
    have hR' : R*(τ*√(Real.log (1/τ))) ≤ R*√τ := mul_le_mul_of_nonneg_left hτs hR
    calc
      |s| * |v i-v j| ≤ S*(2*τ) := by
        exact mul_le_mul hs h₁ (abs_nonneg _) ((abs_nonneg _).trans hs)
      _ = 2*(R*(τ*√(Real.log (1/τ)))) := by simp only [S]; ring
      _ ≤ γ := by linarith
      _ ≤ γ*a := le_mul_of_one_le_right hγ.le ha
  let g (s : ℝ) := A*(2*P)*((1+|s|^h)*(1+|s|)^0*Real.exp (-(s^2/(4*a))))+
    A*B₀*τ^2*((1+|s|^h)*(1+|s|)^28*Real.exp (-(s^2/(4*a))))
  have hgi : Integrable g := ((gauss_integrable ha₀ h 0).const_mul _).add
    ((gauss_integrable ha₀ h 28).const_mul _)
  have hg₀ : ∀ s, 0 ≤ g s := fun s => by positivity
  have h₁ : nodeLoss K I O v l d S h E ≤ ∫ s in Set.Icc (-S) S, g s := by
    refine integral_mono_of_nonneg ?_ hgi.integrableOn ?_
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => ?_)
      exact mul_nonneg (by positivity) (hpos s (abs_le.mpr hs))
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => ?_)
      refine (mul_le_mul_of_nonneg_left (hS s (abs_le.mpr hs)) (by positivity)).trans
        (le_of_eq ?_)
      simp only [g]; ring
  have h₂ : ∫ s in Set.Icc (-S) S, g s ≤ ∫ s, g s :=
    setIntegral_le_integral hgi (Eventually.of_forall hg₀)
  refine h₁.trans (h₂.trans ?_)
  have h₃ : ∫ s, g s = A*(2*P)*gauss a h 0+A*B₀*τ^2*gauss a h 28 := by
    simp only [g]
    rw [integral_add ((gauss_integrable ha₀ h 0).const_mul _)
      ((gauss_integrable ha₀ h 28).const_mul _),integral_const_mul,integral_const_mul]
    rfl
  rw [h₃]
  change _ ≤ 2*A*gauss a h 0*P+_
  nlinarith [sq_nonneg τ]

end WindowRepairs
