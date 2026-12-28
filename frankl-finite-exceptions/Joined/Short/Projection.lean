module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Joined.PrivateProjectionEnergy
public import Joined.Short.FamilyTests

@[expose] public section

/-! The linear projection of the cutoff exists. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ}

/-- Every function on a finite set has a best linear approximation from a finite-dimensional
space of functions. -/
theorem exists_linear_projection {Ω V : Type*} [Fintype Ω] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (l : V →ₗ[ℝ] (Ω → ℝ)) (T : Ω → ℝ) :
    ∃ c : V, ∀ d : V, ∑ o, (T o - l c o) * l d o = 0 := by
  let e : EuclideanSpace ℝ Ω ≃ₗ[ℝ] (Ω → ℝ) := (EuclideanSpace.equiv Ω ℝ).toLinearEquiv
  let W := LinearMap.range (e.symm.toLinearMap ∘ₗ l)
  obtain ⟨v, hv, w, hw, hT⟩ := W.exists_add_mem_mem_orthogonal (e.symm T)
  obtain ⟨c, rfl⟩ := hv
  refine ⟨c, fun d => ?_⟩
  have h := (Submodule.mem_orthogonal W w).mp hw _ ⟨d, rfl⟩
  have hw' : w = e.symm (T - l c) := by
    rw [map_sub, hT]
    change w = _ + w - e.symm (l c)
    rw [add_sub_assoc, add_comm, sub_add]
    change w = w - (e.symm (l c) - e.symm (l c))
    rw [sub_self, sub_zero]
  rw [hw', EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← h]
  simp only [dotProduct]
  exact sum_congr rfl fun o _ => rfl

/-- The coefficients centred on both parts. -/
def centredSpace (b : Split a) : Submodule ℝ (Fin a.n → ℝ) where
  carrier := {c | CenteredOnParts b c}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro c d ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    constructor <;> simp only [Pi.add_apply, sum_add_distrib, *, add_zero]
  smul_mem' := by
    rintro k c ⟨h₁, h₂⟩
    constructor <;> simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, *, mul_zero]

/-- The central score as a linear map of the coefficients. -/
noncomputable def scoreMap (b : Split a) : centredSpace b →ₗ[ℝ] (ChainOrders b → ℝ) where
  toFun c o := score c.1 ((chainOfOrders o).row 0)
  map_add' c d := by
    funext o; simp only [score, Submodule.coe_add, Pi.add_apply, sum_add_distrib]
  map_smul' k c := by
    funext o
    simp only [score, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]

/-- `T = μ + Z + R` with `R` orthogonal to the constants and the central scores. -/
theorem exists_projected (hf : (familyTests b D M L).Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : b.K ≤ b.m) (hO : b.g ≤ b.N) :
    ∃ (μ : ℝ) (c : Fin a.n → ℝ), (familyTests b D M L).Projected μ c := by
  let T (o : ChainOrders b) : ℝ := familyCutoff b D M L o
  obtain ⟨c, hc⟩ := exists_linear_projection (scoreMap b) T
  let X : Finset (ChainOrders b) := univ
  let Z (d : Fin a.n → ℝ) (o : ChainOrders b) := score d ((chainOfOrders o).row 0)
  have hZ (d : Fin a.n → ℝ) (hd : CenteredOnParts b d) : expectation X (Z d) = 0 := by
    have h := (private_central_score_moments (familyTests b D M L) hf hm hK hg hI hO d hd).1
    rwa [familyTests_average] at h
  have h₁ : expectation X (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine ⟨expectation X T, c.1, c.2, ?_, fun d hd => ?_⟩
  · refine (familyTests_average_cutoff (D := D) (M := M) (L := L)
      fun o t => (t : ℝ) - expectation X T - Z c.1 o).trans ?_
    have e : (fun o => T o - expectation X T - Z c.1 o) =
        fun o => T o + ((-expectation X T) * 1 + (-1) * Z c.1 o) := by funext o; ring
    change expectation X (fun o => T o - expectation X T - Z c.1 o) = 0
    rw [e, expectation_add', expectation_add', expectation_mul', expectation_mul', h₁, hZ _ c.2]
    ring
  · refine (familyTests_average_cutoff (D := D) (M := M) (L := L)
      fun o t => ((t : ℝ) - expectation X T - Z c.1 o) * Z d o).trans ?_
    have e : (fun o => (T o - expectation X T - Z c.1 o) * Z d o) =
        fun o => (T o - Z c.1 o) * Z d o + (-expectation X T) * Z d o := by funext o; ring
    change expectation X (fun o => (T o - expectation X T - Z c.1 o) * Z d o) = 0
    rw [e, expectation_add', expectation_mul', hZ d hd, mul_zero, add_zero]
    have h := hc ⟨d, hd⟩
    unfold expectation
    change (∑ o, (T o - Z c.1 o) * Z d o) = 0 at h
    rw [h, zero_div]

end WindowShort
