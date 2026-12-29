module
public import Critical.Speed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {u : Cells r d}

theorem root_pos (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t) (i) :
    0 < P 0 i ∅ :=
  (G_pos p).trans_le ((G_le_M hp t).trans (e.ge.trans
    (Cert.prod_coord (x := fun j => P 0 j ∅) (fun _ => v.cube.1 _ _ _) (fun _ => v.cube.2 _ _ _) i)))

theorem perturbed_zero (hp : Parameters p) (v : Admissible p t P) (u : Cells r d) (b : ℝ) (i) :
    perturbed p P u b 0 i = P 0 i ∅ := by
  simpa only [perturbed,zero_mul,add_zero,warp_base] using
    (show (∫ x, terminal p P i x ∂law (p i)) = P 0 i ∅ from terminal_mean hp v i)

theorem first_order (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t)
    (g : Allowed t u) (b : ℝ) :
    (∑ i, (∫ x, index (terminal p P i x) * (b*Function.invFun Φ (terminal p P i x) +
        u i (pref d x)/σ (p i)) ∂law (p i)) / P 0 i ∅) ≤ 0 := by
  let f := fun i h => perturbed p P u b h i
  have z (i) : f i 0 = P 0 i ∅ := perturbed_zero hp v _ _ _
  have w (i) : 0 < f i 0 := (root_pos hp v e i).trans_eq (z i).symm
  have a := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (perturbed_deriv p P u b i).log (w i).ne'
  simp_rw [perturbed_zero hp v] at a
  have h : ∀ᶠ y in 𝓝 (0:ℝ), ∀ i, 0 < f i y :=
    eventually_all.mpr fun i => (perturbed_deriv p P u b i).continuousAt.eventually (lt_mem_nhds (w i))
  have m : ∀ᶠ y in 𝓝 (0:ℝ), 0 < 1+y*b :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num)
  apply le_of_tendsto a.tendsto_slope_zero_right
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,m.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy my ly
  have l : 0 < y := ly
  rw [zero_add,smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr l.le)
  apply sub_nonpos.mpr
  change (∑ i, log (f i y)) ≤ ∑ i, log (f i 0)
  rw [← log_prod (fun i _ => (hy i).ne'),← log_prod (fun i _ => (w i).ne')]
  simp_rw [z]
  exact log_le_log (prod_pos fun i _ => hy i) ((variation hp v g my l.le).trans e.ge)

def density (p : Fin r → ℝ) (P : Data r) (i : Fin r) (x : Ω) :=
  index (terminal p P i x)/(σ (p i)*P 0 i ∅)

def intensity (p : Fin r → ℝ) (P : Data r) (i : Fin r) :=
  ∫ x, density p P i x ∂law (p i)

theorem linear_test (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t)
    (g : Allowed t u) : (∑ i, ∫ x, density p P i x * u i (pref d x) ∂law (p i)) ≤ 0 := by
  refine (le_of_eq ?_).trans (first_order hp v e g 0)
  refine sum_congr rfl fun i _ => ?_
  rw [← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold density
  simp only [zero_mul,zero_add]
  ring

theorem intensity_equal (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t) (i j) :
    intensity p P i = intensity p P j := by
  suffices g : ∀ i j, intensity p P i ≤ intensity p P j from le_antisymm (g i j) (g j i)
  intro i j
  let u : Cells r 0 := fun k _ => (if i=k then 1 else 0) - (if j=k then 1 else 0)
  have a : Allowed t u := fun _ _ => by simp [u,sum_sub_distrib]
  have y := linear_test hp v e a
  simp only [u,integral_mul_const] at y
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true] at y
  exact sub_nonpos.mp y
end Critical.Contact
