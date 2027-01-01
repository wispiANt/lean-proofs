module
public import ExtentGap.Binary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap
variable {α : Type} {n : ℕ}

def scale (n : ℕ) : ℝ := (Real.sqrt (2 ^ n))⁻¹

def phase (b : Bool) : ℂ := sign b

def wave (f : Bits n → Bool) (x : Bits n) : ℂ := scale n * phase (f x)

def joint (f : Bits n → Bool) (p : Bits n × Bits n) : ℂ :=
  wave f p.1 * wave f p.2

def atom (f : Bits n → Bool) (a : Bits n) (p : Bits n × Bits n) : ℂ :=
  (scale n : ℂ) * fiber f a p.1 p.2

/-- Affine phase normal form. A product of coordinate i-phases reduces to
one parity i-phase and quadratic signs by Boolean carries. -/
def Stabilizer (op : α → α → α) (s : α → ℂ) : Prop :=
  ∃ (k : ℕ) (e : Bits k → α) (l q : Bits k → Bool),
    Affine op e ∧ (∀ x y, l (add x y) = (l x ^^ l y)) ∧ Quadratic q ∧
    (∀ x, s (e x) = scale k * phase (q x) * (if l x then Complex.I else 1)) ∧
    ∀ p, p ∉ Set.range e → s p = 0

theorem atom_stabilizer {f : Bits n → Bool} (hf : Cubic f) (a : Bits n) :
    Stabilizer pairAdd (atom f a) := by
  refine ⟨n, graph a, fun _ => false, diff a f, graph_affine a,
    fun _ _ => rfl, hf a, ?_, ?_⟩
  · intro x
    simp [atom, graph, fiber, phase, sign, Int.cast_ite, mul_ite]
    split <;> simp_all
  · rintro ⟨x,y⟩ h
    have hne : add x a ≠ y := fun he => h ⟨x, Prod.ext rfl he⟩
    simp [atom, fiber, hne]

theorem expansion (f : Bits n → Bool) (p : Bits n × Bits n) :
    joint f p = ∑ a, (scale n : ℂ) * atom f a p := by
  simp [joint, wave, atom, fiber_coeff, phase, Int.cast_ite,
    ← mul_assoc, mul_comm, mul_ite]

def costs (op : α → α → α) (v : α → ℂ) : Set ℝ :=
  {r | ∃ (k : ℕ) (s : Fin k → α → ℂ) (c : Fin k → ℂ),
    (∀ i, Stabilizer op (s i)) ∧ (∀ p, v p = ∑ i, c i * s i p) ∧
    r = ∑ i, ‖c i‖}

def extent (op : α → α → α) (v : α → ℂ) : ℝ := (sInf (costs op v)) ^ 2

theorem cost_nonneg {op : α → α → α} {v : α → ℂ} {r : ℝ}
    (hr : r ∈ costs op v) : 0 ≤ r := by
  obtain ⟨_, _, c, _, _, rfl⟩ := hr
  exact Finset.sum_nonneg fun i _ => norm_nonneg (c i)

theorem cost_bound {op : α → α → α} {v : α → ℂ} {r : ℝ}
    (hr : r ∈ costs op v) : extent op v ≤ r ^ 2 := by
  have hl : ∀ x ∈ costs op v, 0 ≤ x := fun _ => cost_nonneg
  exact pow_le_pow_left₀ (le_csInf ⟨_, hr⟩ hl) (csInf_le ⟨0, hl⟩ hr) 2

theorem joint_extent {f : Bits n → Bool} (hf : Cubic f) :
    extent pairAdd (joint f) ≤ 2 ^ n := by
  have h : Real.sqrt (2 ^ n) ∈ costs pairAdd (joint f) := by
    let e := (Fintype.equivFin (Bits n)).symm
    refine ⟨_, fun i => atom f (e i), fun _ => (scale n : ℂ),
      fun _ => atom_stabilizer hf _, ?_, ?_⟩
    · intro p
      rw [expansion]
      exact (Equiv.sum_comp e (fun a => (scale n : ℂ) * atom f a p)).symm
    · have hp : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity
      simp [Bits, scale, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      rw [← div_eq_mul_inv, eq_div_iff hp.ne', ← sq, Real.sq_sqrt (by positivity)]
  exact (cost_bound h).trans_eq (Real.sq_sqrt (by positivity))

end ExtentGap
