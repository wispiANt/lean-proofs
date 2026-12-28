module

public import Chord.RoundingCutoff
public import Chord.BinomialStrict
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace Chord

noncomputable def quotaSlope (n k : ℕ) (x : ℝ) : ℝ :=
  binomialSlope n k (x/(n+1 : ℕ))

noncomputable def quotaVariance (d : ℕ) (x : ℝ) : ℝ := x*(1-x/d)

noncomputable def quotaGap (n k : ℕ) (p x : ℝ) : ℝ :=
  p-binCDF (n+1) k (x/(n+1 : ℕ))

noncomputable def roundingUpper (n k : ℕ) (p x : ℝ) : ℝ :=
  quotaVariance (n+1) x * quotaSlope n k x + (x-(k+1))*quotaGap n k p x

theorem hasDerivAt_quotaGap {n k : ℕ} (hk : k ≤ n) (p x : ℝ) :
    HasDerivAt (quotaGap n k p) (quotaSlope n k x) x := by
  let d : ℝ := (n+1 : ℕ)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have ht : HasDerivAt (fun x : ℝ => x/d) (1/d) x := (hasDerivAt_id x).div_const _
  have h := (hasDerivAt_const x p).sub ((binCDF_hasDerivAt hk (x/d)).comp x ht)
  convert h using 1
  · rfl
  · change quotaSlope n k x = 0 - (-d * binomialSlope n k (x/d)) * (1/d)
    change binomialSlope n k (x/d) = _
    field_simp
    ring

theorem hasDerivAt_quotaSlope {n k : ℕ} {x : ℝ}
    (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    HasDerivAt (quotaSlope n k)
      (quotaSlope n k x * ((k : ℝ)/x - (n-k : ℕ)/((n+1 : ℕ)-x))) x := by
  let d : ℝ := (n+1 : ℕ)
  have hd₀ : 0 < d := lt_trans hx hd
  have hq : x/d ≠ 0 := (div_pos hx hd₀).ne'
  have hr : 1-x/d ≠ 0 := (sub_pos.mpr ((div_lt_one hd₀).mpr hd)).ne'
  have hD : d-x ≠ 0 := (sub_pos.mpr hd).ne'
  have ht : HasDerivAt (fun y : ℝ => y/d) (1/d) x := (hasDerivAt_id x).div_const _
  have ha := ht.pow k
  have hb := ((hasDerivAt_const x (1 : ℝ)).sub ht).pow (n-k)
  have h := (ha.mul hb).const_mul (n.choose k : ℝ)
  have pow_deriv (j : ℕ) {y : ℝ} (hy : y ≠ 0) :
      (j : ℝ)*y^(j-1) = y^j*(j/y) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ]
      field_simp
  convert h using 1
  · funext y
    simp only [quotaSlope, binomialSlope, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    change (n.choose k : ℝ)*(y/d)^k*(1-y/d)^(n-k) =
      (n.choose k : ℝ)*((y/d)^k*(1-y/d)^(n-k))
    ring
  · change (n.choose k : ℝ)*(x/d)^k*(1-x/d)^(n-k) *
        ((k : ℝ)/x - (n-k : ℕ)/(d-x)) =
      (n.choose k : ℝ) * ((k*(x/d)^(k-1)*(1/d))*(1-x/d)^(n-k) +
        (x/d)^k*((n-k : ℕ)*(1-x/d)^(n-k-1)*(0-1/d)))
    rw [pow_deriv k hq, pow_deriv (n-k) hr]
    field_simp; ring

theorem hasDerivAt_quotaVariance {d : ℕ} {x : ℝ} :
    HasDerivAt (quotaVariance d) (1-2*x/d) x := by
  have h := (hasDerivAt_id x).mul
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const (d : ℝ)))
  convert h using 1
  · rfl
  · change 1-2*x/(d : ℝ) = 1*(1-x/(d : ℝ)) + x*(0-1/(d : ℝ))
    ring

theorem hasDerivAt_roundingUpper {n k : ℕ} (hk : k ≤ n) (p : ℝ)
    {x : ℝ} (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    HasDerivAt (roundingUpper n k p)
      (quotaGap n k p x - (x/(n+1 : ℕ))*quotaSlope n k x) x := by
  let d : ℝ := (n+1 : ℕ)
  have hd₀ : d ≠ 0 := (lt_trans hx hd).ne'
  have hdel : d-x ≠ 0 := (sub_pos.mpr hd).ne'
  have hq := hasDerivAt_quotaGap hk p x
  have hs := hasDerivAt_quotaSlope (n := n) (k := k) hx hd
  have h := ((hasDerivAt_quotaVariance (d := n+1)).mul hs).add
    (((hasDerivAt_id x).sub_const ((k : ℝ)+1)).mul hq)
  have hc : (↑(n-k) : ℝ) = n-k := Nat.cast_sub hk
  convert h using 1
  · rfl
  · simp only [id_eq, one_mul, quotaVariance, hc]
    change quotaGap n k p x - (x/d)*quotaSlope n k x = _
    field_simp
    dsimp [d]
    push_cast
    ring

theorem hasDerivAt_roundingUpper_slope {n k : ℕ} (hk : k ≤ n) (p : ℝ)
    {x : ℝ} (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    HasDerivAt (fun x => quotaGap n k p x - (x/(n+1 : ℕ))*quotaSlope n k x)
      ((n-k : ℕ)*quotaSlope n k x/((n+1 : ℕ)-x)) x := by
  let d : ℝ := (n+1 : ℕ)
  have hd₀ : d ≠ 0 := (lt_trans hx hd).ne'
  have hdel : d-x ≠ 0 := (sub_pos.mpr hd).ne'
  have ht : HasDerivAt (fun x : ℝ => x/d) (1/d) x := (hasDerivAt_id x).div_const _
  have h := (hasDerivAt_quotaGap hk p x).sub
    (ht.mul (hasDerivAt_quotaSlope (n := n) (k := k) hx hd))
  convert h using 1
  change (n-k : ℕ)*quotaSlope n k x/(d-x) =
    quotaSlope n k x - (1/d*quotaSlope n k x + (x/d)*(quotaSlope n k x *
      ((k : ℝ)/x-(n-k : ℕ)/(d-x))))
  rw [Nat.cast_sub hk]
  field_simp
  dsimp [d]
  push_cast
  ring

theorem roundingUpper_strictConvex {n k : ℕ} (hk : k < n) (p : ℝ) :
    StrictConvexOn ℝ (Set.Ioo 0 ((n+1 : ℕ) : ℝ)) (roundingUpper n k p) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioo _ _)
  · intro x hx
    exact (hasDerivAt_roundingUpper hk.le p hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hx' : Set.Ioo 0 ((n+1 : ℕ) : ℝ) ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have heq : deriv (roundingUpper n k p) =ᶠ[nhds x]
        fun y => quotaGap n k p y - (y/(n+1 : ℕ))*quotaSlope n k y :=
      Filter.eventually_of_mem hx' fun _ hy =>
        (hasDerivAt_roundingUpper hk.le p hy.1 hy.2).deriv
    have h := (hasDerivAt_roundingUpper_slope hk.le p hx.1 hx.2).congr_of_eventuallyEq heq
    change 0 < deriv (deriv (roundingUpper n k p)) x
    rw [h.deriv]
    have hd : (0 : ℝ) < (n+1 : ℕ) := hx.1.trans hx.2
    have hs : 0 < quotaSlope n k x := by
      unfold quotaSlope binomialSlope
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk.le))
        (pow_pos (div_pos hx.1 hd) _)) (pow_pos (sub_pos.mpr ((div_lt_one hd).mpr hx.2)) _)
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)) hs) (sub_pos.mpr hx.2)

end Chord
