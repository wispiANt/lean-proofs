module

public import Joined.WindowHomogeneous.CountMean
public import Joined.WindowHomogeneous.CutoffRead
public import Joined.WindowHomogeneous.PositivePart

@[expose] public section

/-! `E(T-V₀)²` as an integral over the path, and `E(T_H-V₀)² = O(τ)` for the threshold test. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

/-- `E[X(L,A)f(A_s)]`. -/
noncomputable def testMean (d m : ℕ) (v : Fin N → ℝ) (s : ℝ) (X : ℕ → Finset (Fin N) → ℝ)
    (f : Finset (Fin N) → ℝ) : ℝ :=
  pathMean d m v s fun n p p' => X n (referencePool p)*f (referencePool p')

/-- `2sE f(A_s)-2E[V₀f(A_s)]`. -/
noncomputable def gain (d m : ℕ) (v : Fin N → ℝ) (s : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  2*s*testMean d m v s (fun _ _ => 1) f-2*testMean d m v s (fun _ U => ∑ i ∈ U, v i) f

omit [NeZero d] in
theorem pathMean_continuous (v : Fin N → ℝ) (Φ : PathFn d m N) :
    Continuous fun s => pathMean d m v s Φ := by
  classical
  have hw (n : ℕ) (p : RowPos d m ≃ Fin N) (b : Marks d n) :
      Continuous fun s => markWeight (pathRate d s) v p b := by
    unfold markWeight swapProb pathRate
    refine continuous_finsetProd _ fun i _ => ?_
    split_ifs <;> fun_prop
  unfold pathMean arrMean
  refine continuous_finsetSum _ fun n _ => Continuous.mul continuous_const
    (Continuous.div_const (continuous_finsetSum _ fun p _ =>
      continuous_finsetSum _ fun b _ => (hw n p b).mul continuous_const) _)

omit [NeZero d] in
theorem gain_continuous (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) :
    Continuous fun s => gain d m v s f := by
  have h₁ (X : ℕ → Finset (Fin N) → ℝ) : Continuous fun s => testMean d m v s X f :=
    pathMean_continuous v _
  have h₂ := h₁ fun _ _ => 1
  have h₃ := h₁ fun _ U => ∑ i ∈ U, v i
  unfold gain
  exact ((continuous_const.mul continuous_id).mul h₂).sub (continuous_const.mul h₃)

omit [NeZero d] in
theorem testMean_sub (X : ℕ → Finset (Fin N) → ℝ) (f g : Finset (Fin N) → ℝ) :
    testMean d m v s X (fun U => f U-g U) = testMean d m v s X f-testMean d m v s X g := by
  unfold testMean
  rw [← pathMean_sub]; congr 1; funext n p p'; ring

omit [NeZero d] in
theorem gain_sub (f g : Finset (Fin N) → ℝ) :
    gain d m v s (fun U => f U-g U) = gain d m v s f-gain d m v s g := by
  unfold gain; rw [testMean_sub,testMean_sub]; ring

theorem testMean_one (v : Fin N → ℝ) (s : ℝ) (f : Finset (Fin N) → ℝ) :
    testMean d m v s (fun _ _ => 1) f = rowMean d m v (rowRate d) s f := by
  unfold testMean
  simp only [one_mul]
  rw [pathMean_final v s fun _ p => f (referencePool p),finalMean_pool]

omit [NeZero d] in
theorem testMean_start (v : Fin N → ℝ) (s : ℝ) (X : ℕ → Finset (Fin N) → ℝ) :
    testMean d m v s X (fun _ => 1) = cntMean d m X := by
  unfold testMean
  simp only [mul_one]
  exact pathMean_start v s fun n p => X n (referencePool p)

theorem setMean_linear (h : RowScores d m N v τ) (g : Fin N → ℝ) (hg : ∑ x, g x = 0) :
    setMean d m (fun U => ∑ i ∈ U, g i) = 0 := by
  have := h.nonempty
  unfold setMean
  have e : (fun p : RowPos d m ≃ Fin N => ∑ i ∈ referencePool p, g i) =
      fun p => ∑ q : RowPos d m, (if q ∈ rowSlots d m then 1 else 0)*g (p q) := by
    funext p
    rw [score_eq g p]; unfold rowScore
    simp [sum_ite_mem]
  rw [e,arrMean_sum]
  refine sum_eq_zero fun q _ => ?_
  rw [arrMean_mul,arrMean_label g q,hg]; simp

theorem gain_one (h : RowScores d m N v τ) (s : ℝ) : gain d m v s (fun _ => 1) = 2*s := by
  have := h.nonempty
  unfold gain
  rw [testMean_start,testMean_start,cntMean_one,cntMean_one,setMean_const,
    setMean_linear h v h.sum]; ring

omit [NeZero d] in
theorem gain_neg (v : Fin N → ℝ) (s : ℝ) (f : Finset (Fin N) → ℝ) :
    gain d m (-v) (-s) f = -gain d m v s f := by
  unfold gain testMean
  rw [pathMean_neg,pathMean_neg]
  have hm := pathMean_mul (d := d) (m := m) v s (fun n p p' =>
    (∑ i ∈ referencePool p, v i)*f (referencePool p')) (-1)
  have e : (fun (n : ℕ) (p p' : RowPos d m ≃ Fin N) =>
      (∑ i ∈ referencePool p, (-v) i)*f (referencePool p')) = fun n p p' =>
        -1*((∑ i ∈ referencePool p, v i)*f (referencePool p')) := by
    funext n p p'; simp only [Pi.neg_apply,sum_neg_distrib]; ring
  rw [e,hm]; ring

section read
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Finset (Fin N) → ℝ}
variable {L : Ω → ℕ} {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ}

theorem CutoffRead.start' (h : CutoffRead d m v R f μ L U₀ T) (H : ℕ → Finset (Fin N) → ℝ) :
    ∫ ω, H (L ω) (U₀ ω) ∂μ = cntMean d m H := h.start H

theorem CutoffRead.integrable (h : CutoffRead d m v R f μ L U₀ T) (H : ℕ → Finset (Fin N) → ℝ)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) : Integrable (fun ω => H (L ω) (U₀ ω)*Ψ (T ω)) μ := by
  have := h.prob
  obtain ⟨C,hC₀,hC⟩ := h.bdd H
  obtain ⟨B,hB⟩ : ∃ B, ∀ s ∈ Set.Icc (-R) R, ‖Ψ s‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn hΨ.continuousOn
  refine Integrable.of_bound ((h.data H).mul (hΨ.measurable.comp h.meas)).aestronglyMeasurable
    (C*B) (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hC ω) (hB _ (Set.mem_Icc.mpr (abs_le.mp (h.clip ω)))) (norm_nonneg _) hC₀

/-- `E[X(T-V₀)]` for `X = X(L,A)`. -/
theorem CutoffRead.mean (h : CutoffRead d m v R f μ L U₀ T) (X : ℕ → Finset (Fin N) → ℝ) :
    ∫ ω, X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i) ∂μ =
      -(R*cntMean d m X)-cntMean d m (fun n U => X n U*∑ i ∈ U, v i)+
        ∫ s in (-R)..R, testMean d m v s X f := by
  have h₁ := h.moment X (Ψ := fun s => s) (ψ := fun _ => 1) hasDerivAt_id continuous_const
  have i₁ := h.integrable X (Ψ := fun s => s) continuous_id
  have i₂ := h.integrable (fun n U => X n U*∑ i ∈ U, v i) (Ψ := fun _ => 1) continuous_const
  have e : (fun ω => X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i)) = fun ω =>
      X (L ω) (U₀ ω)*T ω-X (L ω) (U₀ ω)*(∑ i ∈ U₀ ω, v i)*1 := by funext ω; ring
  rw [e,integral_sub i₁ i₂,h₁,h.start']
  simp only [mul_one,one_mul]
  rw [h.start' fun n U => X n U*∑ i ∈ U, v i]
  unfold testMean; ring

/-- `E(T-V₀)²` as an integral over the path. -/
theorem CutoffRead.square (h : CutoffRead d m v R f μ L U₀ T) (hv : RowScores d m N v τ) :
    ∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ = R^2+setMean d m (fun U => (∑ i ∈ U, v i)^2)+
      ∫ s in (-R)..R, gain d m v s f := by
  have := hv.nonempty
  have h₁ := h.moment (fun _ _ => 1) (Ψ := fun s => s^2) (ψ := fun s => 2*s)
    (fun s => by simpa using hasDerivAt_pow 2 s) (by fun_prop)
  have h₂ := h.mean fun _ U => ∑ i ∈ U, v i
  have i₁ := h.integrable (fun _ _ => 1) (Ψ := fun s => s^2) (by fun_prop)
  have i₂ := (h.integrable (fun _ U => ∑ i ∈ U, v i) (Ψ := fun s => s) continuous_id).sub
    (h.integrable (fun _ U => (∑ i ∈ U, v i)^2) (Ψ := fun _ => 1) continuous_const)
  have i₃ := h.integrable (fun _ U => (∑ i ∈ U, v i)^2) (Ψ := fun _ => 1) continuous_const
  have e : (fun ω => (T ω-∑ i ∈ U₀ ω, v i)^2) = fun ω => 1*(T ω)^2-
      2*((∑ i ∈ U₀ ω, v i)*T ω-(∑ i ∈ U₀ ω, v i)^2*1)-(∑ i ∈ U₀ ω, v i)^2*1 := by
    funext ω; ring
  have e₂ : (fun ω => (∑ i ∈ U₀ ω, v i)*T ω-(∑ i ∈ U₀ ω, v i)^2*1) =
      fun ω => (∑ i ∈ U₀ ω, v i)*(T ω-∑ i ∈ U₀ ω, v i) := by funext ω; ring
  have j₁ : ∫ ω, (1*(T ω)^2-2*((∑ i ∈ U₀ ω, v i)*T ω-(∑ i ∈ U₀ ω, v i)^2*1)-
      (∑ i ∈ U₀ ω, v i)^2*1) ∂μ = (∫ ω, 1*(T ω)^2 ∂μ)-
        2*(∫ ω, ((∑ i ∈ U₀ ω, v i)*T ω-(∑ i ∈ U₀ ω, v i)^2*1) ∂μ)-
          ∫ ω, (∑ i ∈ U₀ ω, v i)^2*1 ∂μ := by
    have k₁ := integral_sub (i₁.sub (i₂.const_mul 2)) i₃
    have k₂ := (integral_sub i₁ (i₂.const_mul 2)).trans
      (congrArg (fun z => (∫ ω, 1*(T ω)^2 ∂μ)-z) (integral_const_mul 2 _))
    exact k₁.trans (congrArg (fun z => z-∫ ω, (∑ i ∈ U₀ ω, v i)^2*1 ∂μ) k₂)
  rw [e,j₁,h₁]
  rw [e₂,h₂,h.start' fun _ _ => 1]
  simp only [mul_one]
  rw [h.start' fun _ U => (∑ i ∈ U, v i)^2,cntMean_one,cntMean_one,cntMean_one,setMean_const,
    setMean_linear hv v hv.sum]
  have c₁ := pathMean_continuous (d := d) (m := m) v fun n p p' => 1*f (referencePool p')
  have c₂ := pathMean_continuous (d := d) (m := m) v fun n p p' =>
    (∑ i ∈ referencePool p, v i)*f (referencePool p')
  have h₃ : ∫ s in (-R)..R, gain d m v s f =
      (∫ s in (-R)..R, 2*s*pathMean d m v s fun n p p' => 1*f (referencePool p'))-
        2*∫ s in (-R)..R, testMean d m v s (fun _ U => ∑ i ∈ U, v i) f := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
    · rfl
    · exact Continuous.intervalIntegrable ((continuous_const.mul continuous_id).mul c₁) _ _
    · exact Continuous.intervalIntegrable (continuous_const.mul c₂) _ _
  rw [h₃]
  have e₃ : setMean d m (fun U => (∑ i ∈ U, v i)*∑ i ∈ U, v i) =
      setMean d m (fun U => (∑ i ∈ U, v i)^2) := by congr 1; funext U; ring
  have e₄ : cntMean d m (fun _ U => (∑ i ∈ U, v i)^2) =
      setMean d m (fun U => (∑ i ∈ U, v i)^2) := cntMean_one _
  rw [e₃,e₄]; ring

end read

/-- `12.4(b)` for `gain`. -/
theorem gain_translate (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1)
    (f : Finset (Fin N) → ℝ) :
    |gain d m v s f+2*rowMean d m v (rowRate d) s (fun U => f U*∑ i ∈ U, v i)| ≤
      38*|s| *τ*Real.sqrt (rowMean d m v (rowRate d) s fun U => (f U)^2) := by
  have h₁ := score_translate h hs fun _ p => f (referencePool p)
  have e₁ : finalMean d m v s (fun _ p => f (referencePool p)*(arrScore v p+s)) =
      rowMean d m v (rowRate d) s (fun U => f U*∑ i ∈ U, v i)+
        s*rowMean d m v (rowRate d) s f := by
    have e₀ : finalMean d m v s (fun _ p => f (referencePool p)*(arrScore v p+s)) = _ :=
      finalMean_pool v s fun U => f U*((∑ i ∈ U, v i)+s)
    rw [e₀,← rowMean_mul v _ s rowRate_floor.le,
      ← rowMean_add v _ s rowRate_floor.le]
    congr 1; funext U; ring
  have e₂ : pathMean d m v s (fun _ p p' => f (referencePool p')*arrScore v p) =
      testMean d m v s (fun _ U => ∑ i ∈ U, v i) f := by
    unfold testMean arrScore; congr 1; funext n p p'; ring
  rw [e₁,e₂,finalMean_pool v s fun U => (f U)^2] at h₁
  unfold gain
  rw [testMean_one]
  have h₂ : 2*s*rowMean d m v (rowRate d) s f-2*testMean d m v s (fun _ U => ∑ i ∈ U, v i) f+
      2*rowMean d m v (rowRate d) s (fun U => f U*∑ i ∈ U, v i) =
      -2*(testMean d m v s (fun _ U => ∑ i ∈ U, v i) f-
        (rowMean d m v (rowRate d) s (fun U => f U*∑ i ∈ U, v i)+
          s*rowMean d m v (rowRate d) s f)) := by ring
  rw [h₂,abs_mul,abs_neg,abs_two]
  linarith

end WindowHomogeneous
