module

public import Joined.Leaf.Row

@[expose] public section

/-! The linear mean of one row under a design differs from its value on a uniform chain by a
multiple of the budget (33.3: the triple has different coefficients than the pairs, so the
common value must cancel before the change is estimated). -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

theorem tilt_nonneg (q : ℝ) (v : ℝ≥0) (x : ℝ) : 0 ≤ normalizedTilt q v x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem tilt_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) {v : ℝ≥0} (hv : (v:ℝ) ≤ 1) (x : ℝ) :
    normalizedTilt q v x ≤ 5 := by
  unfold normalizedTilt
  have h₁ : √(1+q*v) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := mul_le_mul hq' hv v.2 (by norm_num)
    change q*(v:ℝ) ≤ _ at this
    linarith
  have h₂ : Real.exp (-(q*x^2)/2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have := mul_nonneg hq (sq_nonneg x); linarith
  calc _ ≤ 5*1 := mul_le_mul h₁ h₂ (Real.exp_pos _).le (by norm_num)
    _ = 5 := by norm_num

theorem gauss_lipschitz {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) (x y : ℝ) :
    |Real.exp (-(q*x^2)/2)-Real.exp (-(q*y^2)/2)| ≤ 5*|x-y| := by
  have hd (z : ℝ) : HasDerivAt (fun z => Real.exp (-(q*z^2)/2))
      (Real.exp (-(q*z^2)/2)*(-(q*(2*z))/2)) z := by
    have h := (((hasDerivAt_pow 2 z).const_mul q).neg.div_const 2).exp
    simpa using h
  have hb (z : ℝ) : ‖Real.exp (-(q*z^2)/2)*(-(q*(2*z))/2)‖ ≤ 5 := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₁ : |(-(q*(2*z))/2)| = q*|z| := by
      rw [show -(q*(2*z))/2 = -(q*z) by ring,abs_neg,abs_mul,abs_of_nonneg hq]
    rw [h₁]
    have h₂ := Real.add_one_le_exp (q*z^2/2)
    have h₃ : q*|z| ≤ 5*(q*z^2/2+1) := by
      have h₄ : 0 ≤ q*(|z|-1)^2 := mul_nonneg hq (sq_nonneg _)
      have h₅ : 0 ≤ (|z|-1/5)^2 := sq_nonneg _
      nlinarith [sq_abs z,mul_nonneg hq (sq_nonneg (5*|z|-1)),mul_nonneg hq (abs_nonneg z)]
    have h₆ : Real.exp (-(q*z^2)/2)*Real.exp (q*z^2/2) = 1 := by
      rw [← Real.exp_add]; simp; ring
    calc _ ≤ Real.exp (-(q*z^2)/2)*(5*Real.exp (q*z^2/2)) := by
          refine mul_le_mul_of_nonneg_left (h₃.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
      _ = 5 := by linear_combination 5*h₆
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem tilt_lipschitz {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) {v : ℝ≥0} (hv : (v:ℝ) ≤ 1) (x y : ℝ) :
    |normalizedTilt q v x-normalizedTilt q v y| ≤ 25*|x-y| := by
  unfold normalizedTilt
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h₁ : √(1+q*v) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := mul_le_mul hq' hv v.2 (by norm_num)
    change q*(v:ℝ) ≤ _ at this
    linarith
  calc _ ≤ 5*(5*|x-y|) := mul_le_mul h₁ (gauss_lipschitz hq hq' x y) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Change of the variance. -/
theorem tilt_variance {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) (v w : ℝ≥0) (x : ℝ) :
    |normalizedTilt q v x-normalizedTilt q w x| ≤ 24*|(v:ℝ)-w| := by
  unfold normalizedTilt
  rw [← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h₂ : Real.exp (-(q*x^2)/2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have := mul_nonneg hq (sq_nonneg x); linarith
  have hv := mul_nonneg hq v.2
  have hw := mul_nonneg hq w.2
  change 0 ≤ q*(v:ℝ) at hv
  change 0 ≤ q*(w:ℝ) at hw
  have h₁ : |√(1+q*v)-√(1+q*w)| ≤ 24*|(v:ℝ)-w| := by
    have a₁ : 1 ≤ √(1+q*v) := Real.one_le_sqrt.mpr (by linarith)
    have a₂ : 1 ≤ √(1+q*w) := Real.one_le_sqrt.mpr (by linarith)
    have a₃ : (√(1+q*v)-√(1+q*w))*(√(1+q*v)+√(1+q*w)) = q*(v-w) := by
      have b₁ := Real.sq_sqrt (by linarith : 0 ≤ 1+q*v)
      have b₂ := Real.sq_sqrt (by linarith : 0 ≤ 1+q*w)
      linear_combination b₁-b₂
    have a₄ := congrArg abs a₃
    rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_pos (by linarith : 0 < √(1+q*v)+√(1+q*w))] at a₄
    calc _ ≤ |√(1+q*v)-√(1+q*w)| * (√(1+q*v)+√(1+q*w)) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = q*|(v:ℝ)-w| := a₄
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (abs_nonneg _)
  calc _ ≤ 24*|(v:ℝ)-w| * 1 := mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)
    _ = _ := mul_one _

/-- Cauchy's inequality for a law on a finite set. -/
theorem law_cauchy {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {A E : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (h₁ : ∑ x, w x*f x^2 ≤ A^2) (h₂ : ∑ x, w x*g x^2 ≤ E^2) :
    ∑ x, w x*(|f x| * |g x|) ≤ A*E := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x => √(w x)*|f x|) fun x => √(w x)*|g x|
  have e₁ : ∑ x, (√(w x)*|f x|)^2 = ∑ x, w x*f x^2 :=
    sum_congr rfl fun x _ => by rw [mul_pow,Real.sq_sqrt (hw x),sq_abs]
  have e₂ : ∑ x, (√(w x)*|g x|)^2 = ∑ x, w x*g x^2 :=
    sum_congr rfl fun x _ => by rw [mul_pow,Real.sq_sqrt (hw x),sq_abs]
  have e₃ : ∑ x, (√(w x) * |f x|) * (√(w x) * |g x|) = ∑ x, w x*(|f x| * |g x|) :=
    sum_congr rfl fun x _ => by
      calc _ = √(w x)*√(w x)*(|f x| * |g x|) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hw x)]
  rw [e₁,e₂,e₃] at hcs
  refine (abs_le_of_sq_le_sq' (hcs.trans ?_) (by positivity)).2
  rw [mul_pow]
  exact mul_le_mul h₁ h₂ (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)) (sq_nonneg _)

variable {a : Parameters} {b : Split a} {D : Design b} {Q₀ : Row b.N}

section Input
variable {N : ℕ} {r : RowPlace D Q₀ (clipM b N) (clipL b)} {X : Parts b}
  {p : PrecisionScore a.n} {B : Family a.n} {δ C R : ℝ}

/-- The second moment of the cutoff under the design. -/
theorem cutoff_second {τ M₂ : ℝ} (h : RowInput r X p B δ C τ M₂) (hC : 1 ≤ C) (hτ : τ ≤ R)
    (hR : 1 ≤ R) (hS : 0 ≤ p.scale) :
    ∑ x : D.Outcome, D.mass x*((recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ))^2 ≤
      (2*R*C*p.scale)^2 := by
  have hc := recoveryCutoff_clipFree (b := b) p B N δ
  have h₁ := h.sum_le (F := fun o => (recoveryCutoff b p B N δ o:ℝ)^2) (hc.comp₂ hc fun t _ => t^2)
    (h.uniform.cutoff 2 (by simp)) (E := (C*p.scale^2)^2) (by
      have := h.uniform.cutoff 4 (by simp)
      simp only [← pow_mul]
      refine this.trans ?_
      have : C*p.scale^4 ≤ C^2*p.scale^4 := by gcongr; nlinarith
      calc _ ≤ _ := this
        _ = _ := by ring)
  rw [Real.sqrt_sq (by positivity)] at h₁
  refine h₁.trans ?_
  have h₂ : τ*(C*p.scale^2) ≤ R*(C*p.scale^2) := by gcongr
  have h₃ : C*p.scale^2 ≤ R*(C*p.scale^2) := le_mul_of_one_le_left (by positivity) hR
  have h₄ : R*C*p.scale^2 ≤ (R*C)^2*p.scale^2 := by
    gcongr
    have := one_le_mul_of_one_le_of_one_le hR hC
    nlinarith
  nlinarith

/-- **The linear mean of one row**: under the design it is the uniform value up to `O(B)`. -/
theorem linear_near (h : RowInput r X p B δ C (R*p.budget b/p.scale) (R*p.budget b/b.P))
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hS : 0 < p.scale) (hU : 1 ≤ p.budget b) (hUS : p.budget b ≤ p.scale)
    (hSP : p.scale ≤ b.P) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) {v : ℝ≥0} (hv : (v:ℝ) ≤ 1) :
    |∑ x : D.Outcome, D.mass x*((recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ)*
        normalizedTilt q v (RowInput.freeScore r X p x)) -
      expectation (univ : Finset (ChainOrders b)) (fun o => (recoveryCutoff b p B N δ o:ℝ)*
        normalizedTilt q v (centralScore p o/b.P))| ≤ 55*(R^2*C)*p.budget b := by
  set U := p.budget b
  set S := p.scale
  have hP : 0 < b.P := by linarith
  have hτ : R*U/S ≤ R := by rw [div_le_iff₀ hS]; gcongr
  have hsC : √C ≤ C := (Real.sqrt_le_sqrt (by nlinarith : C ≤ C^2)).trans_eq (Real.sqrt_sq (by linarith))
  let F : ChainOrders b → ℝ := fun o => (recoveryCutoff b p B N δ o:ℝ)*normalizedTilt q v (centralScore p o/b.P)
  have hF : ClipFree (clipM b N) (clipL b) F :=
    (recoveryCutoff_clipFree p B N δ).comp₂ (centralScore_clipFree p _ _)
      fun t z => t*normalizedTilt q v (z/b.P)
  have ht := h.transfer F hF
  rw [← D.sum_mass h.pos_w h.pos_v] at ht
  have hF₂ : expectation (univ : Finset (ChainOrders b)) (fun o => (F o)^2) ≤ (5*C*S)^2 := by
    refine (expectation_mono _ (g := fun o => 25*(recoveryCutoff b p B N δ o:ℝ)^2) fun o _ => ?_).trans ?_
    · simp only [F]
      rw [mul_pow,mul_comm]
      have h₁ := tilt_nonneg q v (centralScore p o/b.P)
      have h₂ := tilt_le hq hq' hv (centralScore p o/b.P)
      have : (normalizedTilt q v (centralScore p o/b.P))^2 ≤ 25 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · rw [expectation_const_mul]
      have := h.uniform.cutoff 2 (by simp)
      have h₃ : C*S^2 ≤ C^2*S^2 := by gcongr; nlinarith
      change _ ≤ C*S^2 at this
      nlinarith
  have h₁ : |(∑ x : D.Outcome, D.mass x*F (r.chain x.1 x.2))-expectation univ F| ≤ 5*(R*C)*U := by
    refine ht.trans ?_
    calc _ ≤ R*U/S*(5*C*S) := by
          refine mul_le_mul_of_nonneg_left ?_ h.tau_nonneg
          rw [Real.sqrt_le_left (by positivity)]; exact hF₂
      _ = _ := by field_simp
  have h₂ : |∑ x : D.Outcome, D.mass x*((recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ)*
        normalizedTilt q v (RowInput.freeScore r X p x)) -
      ∑ x : D.Outcome, D.mass x*F (r.chain x.1 x.2)| ≤ 50*(R^2*C)*U := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hc := law_cauchy D.mass (fun x => (recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ))
      (fun x => rowDelta D X p.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P) h.mass_nonneg
      (by positivity) h.delta_nonneg (cutoff_second h hC hτ hR hS.le) h.delta
    calc _ ≤ ∑ x : D.Outcome, 25*(D.mass x*(|(recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ)| *
          |rowDelta D X p.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P|)) := by
          refine sum_le_sum fun x _ => ?_
          rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (h.mass_nonneg x)]
          have hl := tilt_lipschitz hq hq' hv (RowInput.freeScore r X p x)
            (centralScore p (r.chain x.1 x.2)/b.P)
          have e : RowInput.freeScore r X p x-centralScore p (r.chain x.1 x.2)/b.P =
              -(rowDelta D X p.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P) := by
            unfold RowInput.freeScore; ring
          rw [e,abs_neg] at hl
          have := mul_le_mul_of_nonneg_left hl
            (mul_nonneg (h.mass_nonneg x) (abs_nonneg (recoveryCutoff b p B N δ (r.chain x.1 x.2):ℝ)))
          linarith
      _ ≤ 25*(2*R*C*S*(R*U/b.P)) := by rw [← mul_sum]; gcongr
      _ = 50*(R^2*C)*U*(S/b.P) := by field_simp; ring
      _ ≤ 50*(R^2*C)*U*1 := by gcongr; exact (div_le_one hP).mpr hSP
      _ = _ := mul_one _
  have h₃ : 5*(R*C)*U ≤ 5*(R^2*C)*U := by gcongr; nlinarith
  calc _ ≤ _ := abs_sub_le _ (∑ x : D.Outcome, D.mass x*F (r.chain x.1 x.2)) _
    _ ≤ 50*(R^2*C)*U+5*(R*C)*U := add_le_add h₂ h₁
    _ ≤ _ := by linarith

/-- The mean of the central score of one row under the design is `O(B)`. -/
theorem central_small (h : RowInput r X p B δ C (R*p.budget b/p.scale) (R*p.budget b/b.P))
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hS : 0 < p.scale) (hU : 1 ≤ p.budget b) :
    |∑ x : D.Outcome, D.mass x*centralScore p (r.chain x.1 x.2)| ≤ R*C*p.budget b := by
  have ht := h.transfer (centralScore p) (centralScore_clipFree p _ _)
  rw [← D.sum_mass h.pos_w h.pos_v,h.uniform.center,sub_zero] at ht
  refine ht.trans ?_
  calc _ ≤ R*p.budget b/p.scale*(C*p.scale) := by
        refine mul_le_mul_of_nonneg_left ?_ h.tau_nonneg
        rw [Real.sqrt_le_left (by positivity)]
        refine (h.uniform.score 2 (by simp)).trans ?_
        rw [mul_pow]; gcongr; nlinarith
    _ = _ := by field_simp

end Input

end WindowMean
