module
public import FiskMinors.Defs
@[expose] public noncomputable section
open Polynomial
namespace Fisk

def shift : Module.End ℂ (ℕ → ℂ) where
  toFun c d := c (d+1) + c (if d=0 then 1 else d-1)
  map_add' c b := by ext d : 1; simp; ring
  map_smul' a c := by ext d : 1; simp [mul_add]

def seed (d : ℕ) : ℂ := if d=0 then 1 else 0

def moment (u : ℕ → ℝ) (N : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ∑ j ∈ Finset.range (N+1), (u j : ℂ) •
    ((LinearMap.proj (2*j)).comp ((LinearMap.applyₗ seed).comp (aeval shift).toLinearMap))

theorem moment_apply (u : ℕ → ℝ) (N : ℕ) (p : ℂ[X]) :
    moment u N p = ∑ j ∈ Finset.range (N+1), (u j : ℂ) * (aeval shift p seed) (2*j) := by
  simp [moment, LinearMap.sum_apply]
end Fisk
