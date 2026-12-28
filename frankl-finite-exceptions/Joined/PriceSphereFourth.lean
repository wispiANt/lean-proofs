module

public import Joined.PriceDirectionSupport

@[expose] public section

/-! Fourth moments of the rotationally invariant section directions. -/

open Set MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

private theorem sphere_coord_abs_le {n : ℕ} (i : Fin n) {x : Vec n} (hx : ‖x‖ = 1) :
    |x i| ≤ 1 := by
  simpa [Real.norm_eq_abs, hx] using PiLp.norm_apply_le x i

private theorem sphere_inner_four_integrable {n : ℕ} (hn : 0 < n) (u : Vec n) :
    Integrable (fun x => (inner ℝ u x)^4) (priceSphereLaw n) := by
  refine (memLp_top_of_bound (by fun_prop) (‖u‖^4) ?_).integrable le_top
  filter_upwards [priceSphereLaw_ae_unit hn] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hx] using abs_real_inner_le_norm u x) 4

private theorem sphere_coord_mixed_integrable {n : ℕ} (i j : Fin n) :
    Integrable (fun x : Vec n => (x i)^2 * (x j)^2) (priceSphereLaw n) := by
  refine (memLp_top_of_bound (by fun_prop) 1 ?_).integrable le_top
  filter_upwards [priceSphereLaw_ae_unit i.isLt.pos] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h₁ := pow_le_pow_left₀ (abs_nonneg (x i)) (sphere_coord_abs_le i hx) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg (x j)) (sphere_coord_abs_le j hx) 2
  nlinarith [mul_le_mul h₁ h₂ (sq_nonneg |x j|) (by norm_num : (0:ℝ) ≤ 1^2)]

/-- The fourth coordinate moment is exactly 3/(n(n+2)). -/
theorem priceSphereLaw_coordinate_fourth {n : ℕ} (i : Fin n) :
    (∫ x : Vec n, (x i)^4 ∂priceSphereLaw n) = 3/((n : ℝ)*(n+2)) := by
  let ν := priceSphereLaw n
  let e (j : Fin n) : Vec n := EuclideanSpace.single j 1
  let A := ∫ x : Vec n, (x i)^4 ∂ν
  have hn : 0 < n := i.isLt.pos
  have henorm (j : Fin n) : ‖e j‖ = 1 := by simp [e]
  have heproj (j : Fin n) (x : Vec n) : inner ℝ (e j) x = x j := by
    simp [e, EuclideanSpace.inner_single_left]
  have hsame (u v : Vec n) (h : ‖u‖ = ‖v‖) :
      (∫ x, (inner ℝ u x)^4 ∂ν) = ∫ x, (inner ℝ v x)^4 ∂ν := by
    have hU : AEMeasurable (fun x => inner ℝ u x) ν := (innerSL ℝ u).continuous.measurable.aemeasurable
    have hV : AEMeasurable (fun x => inner ℝ v x) ν := (innerSL ℝ v).continuous.measurable.aemeasurable
    have he := priceSphereLaw_projection_eq u v h
    have h₁ := integral_map hU (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^4)
      (ν.map (fun x => inner ℝ u x)))
    have h₂ := integral_map hV (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^4)
      (ν.map (fun x => inner ℝ v x)))
    rw [← h₁, ← h₂, he]
  have hcoord (j : Fin n) : (∫ x : Vec n, (x j)^4 ∂ν) = A := by
    simpa only [heproj] using hsame (e j) (e i) ((henorm j).trans (henorm i).symm)
  have hmix (j : Fin n) (hij : i ≠ j) :
      (∫ x : Vec n, (x i)^2 * (x j)^2 ∂ν) = A/3 := by
    let U := e i + e j
    let V := e i - e j
    let W := Real.sqrt 2 • e i
    have horth : inner ℝ (e i) (e j) = 0 := by simp [e, EuclideanSpace.inner_single_left, hij]
    have hnormU : ‖U‖ = Real.sqrt 2 := by
      have hh : ‖U‖^2 = 2 := by
        dsimp [U]
        rw [norm_add_sq_real,horth,henorm,henorm]
        norm_num
      rw [← hh, Real.sqrt_sq (norm_nonneg _)]
    have hnormV : ‖V‖ = Real.sqrt 2 := by
      have hh : ‖V‖^2 = 2 := by
        dsimp [V]
        rw [norm_sub_sq_real,horth,henorm,henorm]
        norm_num
      rw [← hh, Real.sqrt_sq (norm_nonneg _)]
    have hnormW : ‖W‖ = Real.sqrt 2 := by
      dsimp [W]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), henorm, mul_one]
    have hW (x : Vec n) : (inner ℝ W x)^4 = 4*(x i)^4 := by
      dsimp [W]
      rw [real_inner_smul_left, heproj, mul_pow,
        show (Real.sqrt 2)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num]
    have hU := hsame U W (hnormU.trans hnormW.symm)
    have hV := hsame V W (hnormV.trans hnormW.symm)
    simp_rw [hW, integral_const_mul] at hU hV
    have hsum (x : Vec n) : (inner ℝ U x)^4 + (inner ℝ V x)^4 =
        2*(x i)^4 + 12*((x i)^2*(x j)^2) + 2*(x j)^4 := by
      dsimp [U,V]
      rw [inner_add_left, inner_sub_left, heproj, heproj]
      ring
    have h₁ : Integrable (fun x : Vec n => (x i)^4) ν := by
      simpa only [heproj] using sphere_inner_four_integrable hn (e i)
    have h₂ : Integrable (fun x : Vec n => (x j)^4) ν := by
      simpa only [heproj] using sphere_inner_four_integrable hn (e j)
    have hmix := sphere_coord_mixed_integrable i j
    have heq := congrArg (fun f : Vec n → ℝ => ∫ x, f x ∂ν) (funext hsum)
    simp only at heq
    rw [integral_add (sphere_inner_four_integrable hn U) (sphere_inner_four_integrable hn V), hU, hV] at heq
    have hform : (∫ x : Vec n, 2*(x i)^4 + 12*((x i)^2*(x j)^2) + 2*(x j)^4 ∂ν) =
        2*A + 12*(∫ x : Vec n, (x i)^2*(x j)^2 ∂ν) + 2*A := by
      calc
        _ = (∫ x : Vec n, 2*(x i)^4 + 12*((x i)^2*(x j)^2) ∂ν) +
            (∫ x : Vec n, 2*(x j)^4 ∂ν) :=
          integral_add ((h₁.const_mul 2).add (hmix.const_mul 12)) (h₂.const_mul 2)
        _ = _ := by
          have hout := integral_add (h₁.const_mul 2) (hmix.const_mul 12)
          rw [hout, integral_const_mul, integral_const_mul, integral_const_mul, hcoord j]
    rw [hform] at heq
    dsimp [A] at *
    linarith
  have hunit := priceSphereLaw_ae_unit hn
  have hint : (∫ x : Vec n, ∑ j, (x i)^2*(x j)^2 ∂ν) = 1/n := by
    rw [← priceSphereLaw_coordinate_second i]
    apply integral_congr_ae
    filter_upwards [hunit] with x hx
    rw [← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow, mul_one]
  rw [integral_finsetSum _ (fun j _ => sphere_coord_mixed_integrable i j),
    ← sum_erase_add _ _ (mem_univ i)] at hint
  have hs : (∑ j ∈ (univ : Finset (Fin n)).erase i,
      ∫ x : Vec n, (x i)^2 * (x j)^2 ∂ν) = (n-1 : ℕ)*(A/3) := by
    calc
      _ = ∑ _j ∈ (univ : Finset (Fin n)).erase i, A/3 :=
        sum_congr rfl (fun j hj => hmix j (Ne.symm (mem_erase.mp hj).1))
      _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul]
  rw [hs, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hint
  have hdiag : (∫ x : Vec n, (x i)^2 * (x i)^2 ∂ν) = A := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  rw [hdiag] at hint
  change A = _
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  apply (eq_div_iff (by positivity : (n : ℝ)*(n+2) ≠ 0)).mpr
  have he := (eq_div_iff hN.ne').mp hint
  nlinarith

end Diffuse
