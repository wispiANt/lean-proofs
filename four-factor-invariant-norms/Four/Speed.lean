module

public import Four.Moving
public import Four.Calculus
public import Four.DerivSlope
public import Four.Base

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace UI4.Path
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
local notation "M" => Mat (Fin n × d) ℂ
variable (U : unitaryGroup d ℂ) (x : d → ℝ) (D : Matrix (Fin n × d) d ℂ)
  (J : Mat d ℂ)

def score (t : ℝ) :=
  let X := moving U x D 1 t
  cycle (moving U x D J t) X X X

def speed (i : d) (t : ℝ) := if t < x i^4 then
    (8*t)⁻¹ * Deriv.slope (moving U x D 1 t) (moving U x D J t) (ray U x D i) (height t)
  else 0

lemma score_eq (t : ℝ) :
    score U x D J t = tr (J * Small.compressed (D * clip U x t)) := by
  simp only [score,cycle,moving_eq,Matrix.mul_one]
  exact trace_lift _ _ _

variable {U x D J}
lemma clip_bound (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i) (t : ℝ) :
    (D * clip U x t)ᴴ * (D * clip U x t) ≤ height t • (1 : Mat d ℂ) := by
  rw [clip_size U x hx e,← Three.spec_const]
  exact Three.spec_le _ fun i => min_le_right _ _

lemma score_deriv (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : 0 < t) (hne : ∀ i, t ≠ x i ^ 4) (J : Mat d ℂ) :
    HasDerivAt (score U x D J) (∑ i, speed U x D J i t) t := by
  let X := moving U x D 1 t
  let V := rays U x D t
  have xv : X * V = height t • V := by
    unfold V rays
    rw [Matrix.mul_sum,Finset.smul_sum]
    exact sum_congr rfl fun i hi => moving_top e hx ht hi
  have v : Vᴴ = V := by
    unfold V rays
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i hi => (ray_proj e
      ((height_pos ht).trans ((above (hx i) ht.le).mp (mem_filter.mp hi).2)).ne').adj
  have u : Xᴴ = X := by simp only [X,moving_eq,Matrix.mul_one,conjTranspose_mul,
    conjTranspose_conjTranspose]
  have vx : V * X = height t • V := by
    simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,v,u] using congrArg conjTranspose xv
  have f := moving_deriv e hx ht hne 1
  rw [vx,xv,← add_smul,← two_mul] at f
  convert cycle_deriv (moving_deriv e hx ht hne J) f f f using 1 <;> try rfl
  simp only [speed,← sum_filter,← Finset.mul_sum,← Deriv.slope_sum]
  simp only [V,active,rays,Deriv.slope,Deriv.scale₁,Deriv.scale₂,Deriv.scale₃,Deriv.scale₄]
  ring

variable {P Q : Mat d ℂ}
lemma speed_bound (p : Cyclic n) (hn : 8 ≤ n)
    (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i) (hp : Proj P) (hq : Proj Q)
    {t : ℝ} (ht : 0 < t) {i : d} (hi : t < x i ^ 4) :
    speed U x D (P-Q) i t ≤ 1 ∧
    (speed U x D (P-Q) i t = 1 → ∀ a, a ≠ 0 →
      p.twist a (D * clip U x t * (D * clip U x t)ᴴ) * ray U x D i = 0) := by
  have z := ((height_pos ht).trans ((above (hx i) ht.le).mp hi)).ne'
  obtain ⟨a,b,c,d'⟩ := gram_bounds hp hq (height_pos ht) (clip_bound e hx t)
  have g := moving_top e hx ht (i := i) (mem_filter.mpr ⟨mem_univ _, hi⟩)
  rw [moving_eq,Matrix.mul_one] at g
  have w := Deriv.slope_bound p hn (height_pos ht) a b c d' (ray_proj e z) g
  rw [ray_trace e z,mul_one,height_pow ht.le] at w
  rw [speed,ite_eq_left hi,moving_eq,moving_eq,Matrix.mul_one]
  have pos : 0 < 8*t := by positivity
  rw [inv_mul_le_iff₀ pos,mul_one]
  refine ⟨w.1,fun eq => w.2 ?_⟩
  simpa only [mul_inv_cancel_left₀ pos.ne',mul_one] using congrArg (fun z => (8*t) * z) eq

end
end UI4.Path
