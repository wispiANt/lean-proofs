module
public import Critical.FirstOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ}

theorem density_meas (p : Fin r → ℝ) (P : Data r) (i) : Measurable (density p P i) :=
  (index_meas.comp (terminal_meas _ _ _)).div_const _

theorem density_int (p : Fin r → ℝ) (P : Data r) (i) : Integrable (density p P i) (law (p i)) := by
  apply Integrable.div_const
  refine (integrable_const (φ 0)).mono' (index_meas.comp (terminal_meas p P i)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Real.norm_of_nonneg (index_nonneg _)]
  unfold index; split
  · exact phi_max _
  exact (phi_pos _).le

theorem alternative (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t) :
    ∃ L : ℝ, (∀ i, intensity p P i = L) ∧ (0 < L ∨ (L = 0 ∧
      ∀ i, ∀ᵐ x ∂law (p i), terminal p P i x = 0 ∨ terminal p P i x = 1)) := by
  let i₀ : Fin r := ⟨0,by have := hp.rows; omega⟩
  have b (i) : 0 < σ (p i)*P 0 i ∅ := mul_pos (sigma_pos (hp.valid i)) (root_pos hp v e i)
  have n (i) : 0 ≤ density p P i := fun _ => div_nonneg (index_nonneg _) (b i).le
  have z := intensity_equal hp v e
  refine ⟨_,fun i => z i i₀,?_⟩
  rcases (show 0 ≤ intensity p P i₀ from integral_nonneg (n i₀)).eq_or_lt with a|a
  · refine Or.inr ⟨a.symm,fun i => ?_⟩
    have g := (integral_eq_zero_iff_of_nonneg (n i) (density_int p P i)).mp ((z i i₀).trans a.symm)
    filter_upwards [g] with x hx
    obtain ⟨l,u⟩ := terminal_mem p P i x
    rcases l.eq_or_lt with f|f
    · exact Or.inl f.symm
    rcases u.eq_or_lt with d|d
    · exact Or.inr d
    exact ((div_pos (index_pos.mpr ⟨f,d⟩) (b i)).ne' hx).elim
  exact Or.inl a

def marginal (p : Fin r → ℝ) (P : Data r) (L : ℝ) (i) :=
  (law (p i)).withDensity (fun x => ENNReal.ofReal (density p P i x/L))

theorem marginal_ac (p : Fin r → ℝ) (P : Data r) (L : ℝ) (i) :
    marginal p P L i ≪ law (p i) := withDensity_absolutelyContinuous _ _

structure Positive (p : Fin r → ℝ) (t : ℕ) (P : Data r) (L : ℝ) : Prop where
  hp : Parameters p
  adm : Admissible p t P
  opt : root P = M p t
  pos : 0 < L
  mass : ∀ i, intensity p P i = L

namespace Positive
variable (g : Positive p t P L)
include g

theorem denom (i) : 0 < σ (p i)*P 0 i ∅ :=
  mul_pos (sigma_pos (g.hp.valid i)) (root_pos g.hp g.adm g.opt i)

theorem nonneg (i) (x) : 0 ≤ density p P i x/L :=
  div_nonneg (div_nonneg (index_nonneg _) (g.denom i).le) g.pos.le

theorem prob (i) : IsProbabilityMeasure (marginal p P L i) := by
  constructor
  rw [marginal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((density_int p P i).div_const L)
      (Eventually.of_forall (g.nonneg i)),integral_div]
  rw [show (∫ x, density p P i x ∂law (p i)) = L from g.mass i,div_self g.pos.ne',ENNReal.ofReal_one]

omit g in
theorem inside (i) : ∀ᵐ x ∂marginal p P L i, terminal p P i x ∈ interiorMass := by
  rw [marginal,ae_withDensity_iff ((density_meas p P i).div_const L).ennreal_ofReal]
  refine Eventually.of_forall fun x hx => ?_
  by_contra m
  exact hx (by simp [density,index,m])

theorem expectation (i) (f : Ω → ℝ) : (∫ x, f x ∂marginal p P L i) =
    (∫ x, density p P i x * f x ∂law (p i))/L := by
  rw [marginal,integral_withDensity_eq_integral_toReal_smul
    ((density_meas p P i).div_const L).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
  simp only [ENNReal.toReal_ofReal (g.nonneg i _),smul_eq_mul,div_mul_eq_mul_div]

theorem tests {u : Cells r d} (w : Allowed t u) :
    (∑ i, ∫ x, u i (pref d x) ∂marginal p P L i) ≤ 0 := by
  simp_rw [g.expectation,← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (linear_test g.hp g.adm g.opt w) g.pos.le
end Positive
end Critical.Contact
