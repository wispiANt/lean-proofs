module

public import Joined.Location.CellDiffuse
public import Joined.Location.CellProjection
public import Joined.Location.HomogeneousRegression
public import Joined.Location.RegressionOrder

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- The regression of a cell-averaged test is constant on every cell. -/
theorem cell_test_regression_constant {L d : ℕ} (cell : Fin L → ℕ) (g : Test L)
    (x y : Fin L) (h : cell x = cell y) :
    _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell g) x =
      _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell g) y := by
  let M : Row L := univ
  let π := Equiv.swap x y
  have hMap : M.map π.toEmbedding = M :=
    _root_.Location.swap_preserves_population M (mem_univ _) (mem_univ _)
  have hG : (fun X => cellAverageTest cell g (X.map π.toEmbedding)) = cellAverageTest cell g :=
    funext (cell_average_swap cell g x y h)
  have hh := _root_.Location.regression_coeff_permutation M d π hMap (cellAverageTest cell g) x
  rw [hG,show π x = y from Equiv.swap_apply_left x y] at hh
  exact hh

/-- The maximum of a cellwise constant sequence tends to zero if its
normalized energy tends to zero and all cells have positive variance mass. -/
theorem cellwise_max_tendsto {L d : ℕ → ℕ}
    (cell : (i : ℕ) → Fin (L i) → ℕ) (v : (i : ℕ) → Fin (L i) → ℝ)
    (m : ℝ) (hm : 0 < m)
    (hData : ∀ᶠ i in atTop, 0 < d i ∧ d i < L i ∧
      (∀ x : Fin (L i), m ≤ vfac (univ : Row (L i)) (d i)*
        (((univ : Row (L i)).filter fun y => cell i y = cell i x).card:ℝ)) ∧
      ∀ x y, cell i x = cell i y → v i x = v i y)
    (hNorm : Tendsto (fun i => vfac (univ : Row (L i)) (d i)*(∑ x, (v i x)^2)) atTop (𝓝 0)) :
    Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hSmall := hNorm.eventually (gt_mem_nhds (show 0 < m*(ε/2)^2 by positivity))
  filter_upwards [hData,hSmall] with i hi hN
  let M : Row (L i) := univ
  let V := vfac M (d i)
  have hd : d i < M.card := by simpa [M] using hi.2.1
  have hV : 0 ≤ V := (vfac_pos hi.1 hd).le
  have hB (x : Fin (L i)) : |v i x| ≤ ε/2 := by
    let I := M.filter fun y => cell i y = cell i x
    have he : (∑ y ∈ I, (v i y)^2) = (I.card:ℝ)*(v i x)^2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun y hy => by rw [hi.2.2.2 y x (mem_filter.mp hy).2]
    have hSub : (∑ y ∈ I, (v i y)^2) ≤ ∑ y ∈ M, (v i y)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hPay := mul_le_mul_of_nonneg_right (hi.2.2.1 x) (sq_nonneg (v i x))
    have hh : m*(v i x)^2 ≤ V*(∑ y ∈ M, (v i y)^2) := by
      rw [he] at *
      exact (hPay.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hSub hV)
    have hN' : V*(∑ y ∈ M, (v i y)^2) < m*(ε/2)^2 := hN
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
      rw [sq_abs]
      exact (le_of_lt (lt_of_mul_lt_mul_left (hh.trans_lt hN') hm.le)))
  have hMax : maxAbs (v i) ≤ ε/2 := by
    unfold maxAbs
    rw [← Real.coe_toNNReal _ (by positivity : 0 ≤ ε/2)]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => Real.toNNReal_mono (hB x))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold maxAbs; positivity)]
  exact hMax.trans_lt (by linarith only [hε])

end Window.Location

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- The cell regression has a diffuse maximum whenever it is close in
slice energy to a diffuse cell score. -/
theorem cell_regression_max_limit {r d : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (cell : (i : ℕ) → Fin (r i*d i) → ℕ)
    (v : (i : ℕ) → Fin (r i*d i) → ℝ) (f : (i : ℕ) → Test (r i*d i))
    (m : ℝ) (hm : 0 < m)
    (hCell : ∀ᶠ i in atTop,
      (∀ x : Fin (r i*d i), m ≤ vfac (univ : Row (r i*d i)) (d i)*
        (((univ : Row (r i*d i)).filter fun y => cell i y = cell i x).card:ℝ)) ∧
      ∀ x y, cell i x = cell i y → v i x = v i y)
    (hData : ∀ᶠ i in atTop, (∑ x, v i x) = 0 ∧
      ∀ X ∈ slice (r i*d i) (d i), cellAverageTest (cell i) (f i) X ∈ Set.Icc 0 1)
    (hNorm : Tendsto (fun i => (∑ x, (v i x)^2)/(r i:ℝ)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (r i*d i) (d i))
      (fun X => |cellAverageTest (cell i) (f i) X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    Tendsto (fun i => maxAbs (_root_.Location.regressionCoeff (univ : Row (r i*d i))
      (d i) (cellAverageTest (cell i) (f i)))) atTop (𝓝 0) := by
  let g i := cellAverageTest (cell i) (f i)
  let b i := _root_.Location.regressionCoeff (univ : Row (r i*d i)) (d i) (g i)
  let E i := vfac (univ : Row (r i*d i)) (d i)*(∑ x, (v i x)^2)
  let c (i : ℕ) (x : Fin (r i*d i)) := (1/√(E i))*v i x
  let u (i : ℕ) (x : Fin (r i*d i)) := b i x-c i x
  obtain ⟨hE,hU⟩ := homogeneous_regression_limit hr hd v g hData hNorm hMax hFit
  have hU' : Tendsto (fun i => vfac (univ : Row (r i*d i)) (d i)*(∑ x, (u i x)^2)) atTop (𝓝 0) := hU
  have hUMax := cellwise_max_tendsto (d := d) cell u m hm
    (by
      filter_upwards [hCell,hr.eventually_ge_atTop 2,hd.eventually_gt_atTop 0] with i hi hRi hDi
      have hL : d i < r i*d i := by
        have := Nat.mul_le_mul_right (d i) hRi
        omega
      refine ⟨hDi,hL,hi.1,fun x y he => ?_⟩
      simp only [u,b,c,g,cell_test_regression_constant (cell i) (f i) x y he,hi.2 x y he]) hU'
  have hCoef : Tendsto (fun i => 1/√(E i)) atTop (𝓝 1) := by
    simpa only [Pi.div_def,Function.comp_def,Real.sqrt_one,div_one] using
      (tendsto_const_nhds (x := (1:ℝ))).div (Real.continuous_sqrt.continuousAt.tendsto.comp hE)
        (by norm_num : √(1:ℝ) ≠ 0)
  have hUp : Tendsto (fun i => maxAbs (u i)+2*maxAbs (v i)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hUMax.add (hMax.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (.of_forall fun i => by unfold maxAbs; positivity) ?_
  filter_upwards [hCoef.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i hi
  have hCoef' : |1/√(E i)| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; exact hi.le
  have hSup (w : Fin (r i*d i) → ℝ) (x : Fin (r i*d i)) : |w x| ≤ maxAbs w := by
    have h : (|w x|).toNNReal ≤ univ.sup (fun j => (|w j|).toNNReal) :=
      le_sup (f := fun j => (|w j|).toNNReal) (mem_univ _)
    simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
  have hPoint (x : Fin (r i*d i)) : |b i x| ≤ maxAbs (u i)+2*maxAbs (v i) := by
    have h := abs_add_le (u i x) (c i x)
    have he : u i x+c i x = b i x := by unfold u; ring
    rw [he] at h
    refine h.trans (add_le_add (hSup _ _) ?_)
    unfold c
    rw [abs_mul]
    exact mul_le_mul hCoef' (hSup _ _) (abs_nonneg _) (by norm_num)
  change maxAbs (b i) ≤ _
  unfold maxAbs
  rw [← Real.coe_toNNReal (↑(univ.sup fun x => |u i x|.toNNReal)+2*↑(univ.sup fun x => |v i x|.toNNReal))
    (by positivity)]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => Real.toNNReal_mono (hPoint x))

end Window.Location
