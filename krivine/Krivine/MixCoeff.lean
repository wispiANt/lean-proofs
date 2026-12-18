module
public import Krivine.MixAlgebra

@[expose] public section

noncomputable section
namespace Krivine.Mix
open PowerSeries Filter Topology Finset

def forward (x y : ℝ) (N : ℕ) : PowerSeries ℂ :=
  ∑ ij ∈ support N, (weight x y N ij : ℂ) • Probe.F (node N ij)

lemma coeff_forward (x y : ℝ) (N k : ℕ) :
    coeff k (forward x y N) =
      (((∑ ij ∈ support N, weight x y N ij * node N ij ^ (k/2)) * scale k : ℝ):ℂ) := by
  rw [forward, map_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [map_smul, smul_eq_mul, atom_coeff, ← Complex.ofReal_mul, mul_assoc]

theorem coeff_limit (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) :
    Tendsto (fun N => coeff n (∑ ij ∈ support N,
      (weight x y N ij : ℂ) • Probe.F (node N ij))) atTop
      (𝓝 ((coeff n (f x y):ℝ):ℂ)) := by
  change Tendsto (fun N => coeff n (forward x y N)) _ _
  simp_rw [coeff_forward, forward_coeff]
  exact (Complex.continuous_ofReal.tendsto _).comp
    ((node_limit x y hx hy (n/2)).mul (tendsto_const_nhds (x := scale n)))

theorem forward_zero (x y : ℝ) (N : ℕ) :
    constantCoeff (forward x y N) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_forward]
  simp [scale]

theorem forward_one (x y : ℝ) (N : ℕ) :
    coeff 1 (forward x y N) = 1 := by
  rw [coeff_forward]
  norm_num [scale, rise, weight_sum]

end Krivine.Mix
