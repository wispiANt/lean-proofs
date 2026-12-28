module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- A centered random variable in the unit Taylor window has its
exponential moment bounded by the exponential of its second moment. -/
theorem finite_centered_exp {ι : Type*} (S : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hmass : ∑ i ∈ S, w i = 1)
    (hcenter : ∑ i ∈ S, w i * z i = 0) (hclip : ∀ i ∈ S, |z i| ≤ 1) :
    (∑ i ∈ S, w i * Real.exp (z i)) ≤ Real.exp (∑ i ∈ S, w i * (z i)^2) := by
  calc
    _ ≤ ∑ i ∈ S, w i * (1 + z i + (z i)^2) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hclip i hi))
      linarith
    _ = 1 + ∑ i ∈ S, w i * (z i)^2 := by
      simp [mul_add, Finset.sum_add_distrib, hmass, hcenter]
    _ ≤ _ := by
      simpa [add_comm] using Real.add_one_le_exp (∑ i ∈ S, w i * (z i)^2)

/-- Conditional on unordered pairs, the centered score of the chosen
orientations has a product MGF. Each factor pays only its pair's squared gap. -/
theorem independent_orientation_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (gap : ι → ℝ) (θ : ℝ) (hclip : ∀ i, |θ * gap i| ≤ 1) :
    (∑ b : ι → Bool, (∏ i, if b i then p i else 1-p i) *
      Real.exp (∑ i, θ * gap i * ((if b i then 1 else 0) - p i))) ≤
      Real.exp (∑ i, p i * (1-p i) * (θ * gap i)^2) := by
  let w (i : ι) (b : Bool) := if b then p i else 1-p i
  let z (i : ι) (b : Bool) := θ * gap i * ((if b then 1 else 0)-p i)
  change (∑ b : ι → Bool, (∏ i, w i (b i)) * Real.exp (∑ i, z i (b i))) ≤ _
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => w i b * Real.exp (z i b))]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · refine Finset.sum_nonneg fun b _ => ?_
    have hw : 0 ≤ w i b := by
      cases b
      · exact sub_nonneg.mpr (hp i).2
      · exact (hp i).1
    exact mul_nonneg hw (Real.exp_nonneg _)
  · have hw (b : Bool) : 0 ≤ w i b := by
      cases b
      · exact sub_nonneg.mpr (hp i).2
      · exact (hp i).1
    have hmass : ∑ b : Bool, w i b = 1 := by simp [Fintype.sum_bool, w]
    have hcenter : ∑ b : Bool, w i b * z i b = 0 := by
      simp [Fintype.sum_bool, w, z]
      ring
    have hsize (b : Bool) : |z i b| ≤ 1 := by
      have hsmall : |(if b then (1 : ℝ) else 0)-p i| ≤ 1 := by
        apply abs_le.mpr
        cases b <;> constructor <;> simp <;> linarith [(hp i).1, (hp i).2]
      dsimp only [z]
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)).trans
        (by simpa using hclip i)
    have h := finite_centered_exp Finset.univ (w i) (z i)
      (fun b _ => hw b) hmass hcenter (fun b _ => hsize b)
    convert h using 2
    simp [Fintype.sum_bool, w, z]
    ring

/-- A tilted pair picks the first score with probability
`(1+c*(x-y))/2`. Its exponential moment is bounded by the midpoint
term, the exact mean drift, and one quarter of the squared scaled gap. -/
theorem tilted_pair_exp (x y c θ : ℝ)
    (hc : |c*(x-y)| ≤ 1) (hθ : |θ*(x-y)| ≤ 1) :
    ((1+c*(x-y))*Real.exp (θ*x)+(1+c*(y-x))*Real.exp (θ*y))/2 ≤
      Real.exp (θ*((x+y)/2)+(θ*c/2+θ^2/4)*(x-y)^2) := by
  let p := (1+c*(x-y))/2
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hc
    dsimp [p]
    constructor <;> linarith
  let μ := p*x+(1-p)*y
  let w (b : Bool) := if b then p else 1-p
  let z (b : Bool) := θ*((if b then x else y)-μ)
  have hw (b : Bool) : 0 ≤ w b := by cases b <;> simp [w, hp.1, hp.2]
  have hmass : ∑ b : Bool, w b = 1 := by simp [Fintype.sum_bool, w]
  have hzero : ∑ b : Bool, w b*z b = 0 := by simp [Fintype.sum_bool, w, z, μ]; ring
  have hsmall (b : Bool) : |z b| ≤ 1 := by
    have he : z b = θ*(x-y)*((if b then 1 else 0)-p) := by cases b <;> simp [z, μ] <;> ring
    rw [he, abs_mul]
    have h : |(if b then (1 : ℝ) else 0)-p| ≤ 1 := by
      apply abs_le.mpr
      cases b <;> constructor <;> simp <;> linarith [hp.1,hp.2]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by simpa using hθ)
  have hs := finite_centered_exp Finset.univ w z (fun b _ => hw b) hmass hzero (fun b _ => hsmall b)
  have hsq : (∑ b : Bool, w b*(z b)^2) = p*(1-p)*(θ*(x-y))^2 := by
    simp [Fintype.sum_bool,w,z,μ]
    ring
  have hvar : (∑ b : Bool, w b*(z b)^2) ≤ (θ*(x-y))^2/4 := by
    rw [hsq]
    nlinarith only [mul_le_mul_of_nonneg_right (show p*(1-p) ≤ 1/4 by nlinarith only [sq_nonneg (p-1/2)])
      (sq_nonneg (θ*(x-y)))]
  have hmgf := mul_le_mul_of_nonneg_left (hs.trans (Real.exp_le_exp.mpr hvar)) (Real.exp_nonneg (θ*μ))
  calc
    _ = Real.exp (θ*μ)*(∑ b : Bool, w b * Real.exp (z b)) := by
      simp [Fintype.sum_bool, w, z, mul_add]
      rw [mul_left_comm (Real.exp (θ*μ)) p, mul_left_comm (Real.exp (θ*μ)) (1-p),
        ← Real.exp_add, ← Real.exp_add]
      rw [show θ*μ+θ*(x-μ)=θ*x by ring, show θ*μ+θ*(y-μ)=θ*y by ring]
      dsimp [p]
      ring
    _ ≤ _ := hmgf.trans_eq (by rw [← Real.exp_add]; congr 1; dsimp [μ,p]; ring)

end
end WindowMerge
