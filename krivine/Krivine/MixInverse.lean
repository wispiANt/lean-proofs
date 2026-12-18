module
public import Krivine.MixCoeff

@[expose] public section
namespace Krivine.Mix
open PowerSeries Filter Topology Finset

theorem leading_pow {F : PowerSeries ℂ} (h0 : constantCoeff F = 0)
    (h1 : coeff 1 F = 1) (n : ℕ) : coeff n (F^n) = 1 := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr h0
  have hq₀ : constantCoeff q = 1 := by
    rw [hq] at h1
    simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff_apply] using
      (coeff_X_pow_mul q 1 0).symm.trans (by simpa using h1 : coeff (0+1) (X^1*q) = 1)
  rw [hq, mul_pow]
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply, map_pow, hq₀, one_pow] using
    (coeff_X_pow_mul (q^n) n 0)

theorem triangular {F c : PowerSeries ℂ} (h0 : constantCoeff F = 0)
    (h1 : coeff 1 F = 1) (hc : subst F c = X) (n : ℕ) :
    coeff n c = coeff n (X : PowerSeries ℂ) -
      ∑ j ∈ range n, coeff j c * coeff n (F^j) := by
  have he : coeff n (X : PowerSeries ℂ) =
      ∑ j ∈ range (n+1), coeff j c * coeff n (F^j) := by
    rw [← hc, coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
    change _ = ∑ j ∈ range (n+1), coeff j c • coeff n (F^j)
    apply finsum_eq_sum_of_support_subset
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    have hnj : n < j := by omega
    have hz : coeff n (F^j) = 0 := by
      apply coeff_of_lt_order
      exact lt_of_lt_of_le (by exact_mod_cast hnj : (n : WithTop ℕ) < j)
        (le_order_pow_of_constantCoeff_eq_zero j h0)
    apply hj
    rw [hz, smul_zero]
  rw [he, sum_range_succ, leading_pow h0 h1, mul_one, add_sub_cancel_left]

theorem power_limit {F : PowerSeries ℂ} {G : ℕ → PowerSeries ℂ}
    (h : ∀ j, Tendsto (fun N => coeff j (G N)) atTop (𝓝 (coeff j F))) (k n : ℕ) :
    Tendsto (fun N => coeff n (G N ^ k)) atTop (𝓝 (coeff n (F ^ k))) := by
  induction k generalizing n with
  | zero => simp only [pow_zero]; exact tendsto_const_nhds
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    apply tendsto_finsetSum
    exact fun ij _ => (ih ij.1).mul (h ij.2)

theorem left_inverse_limit {F c : PowerSeries ℂ} {G d : ℕ → PowerSeries ℂ}
    (h0 : constantCoeff F = 0) (h1 : coeff 1 F = 1) (hc : subst F c = X)
    (hg0 : ∀ N, constantCoeff (G N) = 0) (hg1 : ∀ N, coeff 1 (G N) = 1)
    (hd : ∀ N, subst (G N) (d N) = X)
    (h : ∀ j, Tendsto (fun N => coeff j (G N)) atTop (𝓝 (coeff j F))) (n : ℕ) :
    Tendsto (fun N => coeff n (d N)) atTop (𝓝 (coeff n c)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he (N : ℕ) := triangular (hg0 N) (hg1 N) (hd N) n
    simp_rw [he, triangular h0 h1 hc n]
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum
    exact fun j hj => (ih j (mem_range.mp hj)).mul (power_limit h j n)

theorem inverse_limit {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    {c : PowerSeries ℝ} (hc : Inverts x y c)
    {d : ℕ → PowerSeries ℂ} (hd : ∀ N, subst (forward x y N) (d N) = X) (n : ℕ) :
    Tendsto (fun N => coeff n (d N)) atTop (𝓝 ((coeff n c : ℝ):ℂ)) := by
  obtain ⟨h0,h1,_⟩ := Krivine.forward x y
  have hz : constantCoeff ((f x y).map Complex.ofRealHom) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  have ho : coeff 1 ((f x y).map Complex.ofRealHom) = 1 := by
    rw [coeff_map, h1, map_one]
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hm := (PowerSeries.map_subst hs (h := Complex.ofRealHom) c).symm
  rw [hc.2.2] at hm
  change subst ((f x y).map Complex.ofRealHom) (c.map Complex.ofRealHom) =
    (X : PowerSeries ℝ).map Complex.ofRealHom at hm
  rw [map_X] at hm
  have hl := left_inverse_limit hz ho hm (forward_zero x y) (forward_one x y) hd (by
    intro j
    rw [coeff_map]
    exact coeff_limit x y hx hy j) n
  rw [coeff_map] at hl
  exact hl

end Krivine.Mix
