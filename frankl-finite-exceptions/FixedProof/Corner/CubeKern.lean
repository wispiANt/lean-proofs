module

public import FixedProof.Critical.Tilt
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-! Theorem 8 (b), first part. `R k q = ∫ z in 0..1, z^(k+M) / (q + (1-q) z)^(M+1)` and its differential equation
`q (1-q) R' = (k + (M+1) q) R - 1`. The finite sums `K n` built from it have the derivative
`dens a b · (L n + D n)` in `q` and vanish at `0` and `1`. -/
open MeasureTheory Set Filter Critical
open scoped Topology
namespace Corner.Cube
noncomputable section
variable {q a b : ℝ} {M k n : ℕ}

def ker (M k : ℕ) (q z : ℝ) : ℝ := z^(k+M) / (q+(1-q)*z)^(M+1)
def R (M k : ℕ) (q : ℝ) : ℝ := ∫ z in (0:ℝ)..1, ker M k q z

theorem quot_cont {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h0 : ∀ z ∈ s, g z ≠ 0) :
    ContinuousOn (fun z => f z / g z) s := hf.div hg h0

theorem base_pos (hq : 0 < q) (hq1 : q < 1) {z : ℝ} (hz : 0 ≤ z) : 0 < q+(1-q)*z := by
  have : 0 ≤ (1-q)*z := mul_nonneg (by linarith) hz
  linarith

theorem ker_cont (hq : 0 < q) (hq1 : q < 1) : ContinuousOn (ker M k q) (Icc 0 1) := by
  unfold ker
  exact quot_cont (by fun_prop) (by fun_prop) fun z hz => (pow_pos (base_pos hq hq1 hz.1) _).ne'

theorem ker_int (hq : 0 < q) (hq1 : q < 1) : IntervalIntegrable (ker M k q) volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact ker_cont hq hq1)

theorem R_nonneg (hq : 0 < q) (hq1 : q < 1) : 0 ≤ R M k q :=
  intervalIntegral.integral_nonneg zero_le_one fun z hz =>
    div_nonneg (pow_nonneg hz.1 _) (pow_pos (base_pos hq hq1 hz.1) _).le

/-- The derivative of `ker` in `q`. -/
def ker' (M k : ℕ) (q z : ℝ) : ℝ := -((M+1)*z^(k+M)*(1-z))/(q+(1-q)*z)^(M+2)

theorem ker'_cont (hq : 0 < q) (hq1 : q < 1) : ContinuousOn (ker' M k q) (Icc 0 1) := by
  unfold ker'
  exact quot_cont (by fun_prop) (by fun_prop) fun z hz => (pow_pos (base_pos hq hq1 hz.1) _).ne'

theorem ker'_int (hq : 0 < q) (hq1 : q < 1) : IntervalIntegrable (ker' M k q) volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact ker'_cont hq hq1)

theorem ker_deriv {x z : ℝ} (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) :
    HasDerivAt (fun x => ker M k x z) (ker' M k x z) x := by
  have X0 := base_pos hx hx1 hz
  have d1 : HasDerivAt (fun x : ℝ => x+(1-x)*z) (1-z) x := by
    refine ((hasDerivAt_id x).add (((hasDerivAt_id x).const_sub 1).mul_const z)).congr_deriv ?_
    ring
  have d2 := d1.fun_pow (M+1)
  have d3 := (hasDerivAt_const x (z^(k+M))).fun_div d2 (pow_pos X0 _).ne'
  refine d3.congr_deriv ?_
  unfold ker'
  rw [add_tsub_cancel_right]
  push_cast
  have X1 := X0.ne'
  generalize x+(1-x)*z = X at *
  field_simp
  ring

theorem prim_deriv {z : ℝ} (hq : 0 < q) (hq1 : q < 1) (hz : 0 < z) :
    HasDerivAt (fun z => z^(k+M+1)/(q+(1-q)*z)^(M+1)) ((k+(M+1)*q)*ker M k q z - q*(1-q)*ker' M k q z) z := by
  have X0 := base_pos hq hq1 hz.le
  have d1 := hasDerivAt_pow (k+M+1) z
  have d2 := (((hasDerivAt_id z).const_mul (1-q)).const_add q).fun_pow (M+1)
  refine (d1.fun_div d2 (pow_pos X0 _).ne').congr_deriv ?_
  simp only [ker, ker', id, add_tsub_cancel_right]
  push_cast
  obtain ⟨X, hX⟩ : ∃ X, X = q+(1-q)*z := ⟨_, rfl⟩
  rw [← hX] at X0 ⊢
  have X1 := X0.ne'
  field_simp
  rw [hX]
  ring

theorem parts_R (hq : 0 < q) (hq1 : q < 1) :
    (k+(M+1)*q)*R M k q - q*(1-q)*(∫ z in (0:ℝ)..1, ker' M k q z) = 1 := by
  have P := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun z => z^(k+M+1)/(q+(1-q)*z)^(M+1)) zero_le_one
    (quot_cont (by fun_prop) (by fun_prop) fun z hz => (pow_pos (base_pos hq hq1 hz.1) _).ne')
    (fun z hz => prim_deriv hq hq1 hz.1) (((ker_int hq hq1).const_mul _).sub ((ker'_int hq hq1).const_mul _))
  rw [intervalIntegral.integral_sub ((ker_int hq hq1).const_mul _) ((ker'_int hq hq1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at P
  unfold R
  rw [P]
  simp

theorem R_deriv (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (R M k) (((k+(M+1)*q)*R M k q - 1)/(q*(1-q))) q := by
  have hp : 0 < 1-q := by linarith
  have near {x : ℝ} (hx : x ∈ Metric.ball q (min (q/2) (1-q))) : q/2 < x ∧ x < 1 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have := min_le_left (q/2) (1-q); have := min_le_right (q/2) (1-q)
    exact ⟨by linarith,by linarith⟩
  have nh : Metric.ball q (min (q/2) (1-q)) ∈ 𝓝 q := Metric.ball_mem_nhds _ (lt_min (by linarith) hp)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun x z => ker M k x z) (F' := fun x z => ker' M k x z) (x₀ := q)
    (bound := fun _ => (M+1)/(q/2)^(M+2)) nh ?_ (ker_int hq hq1) ?_ ?_ ?_ ?_
  · refine h.2.congr_deriv ?_
    have := parts_R (M := M) (k := k) hq hq1
    rw [eq_div_iff (by positivity)]
    linarith
  · filter_upwards [nh] with x hx
    have := near hx
    have c := ker_int (M := M) (k := k) (show 0 < x by linarith) this.2
    exact (intervalIntegrable_iff.mp c).aestronglyMeasurable
  · exact (intervalIntegrable_iff.mp (ker'_int hq hq1)).aestronglyMeasurable
  · refine .of_forall fun z hz x hx => ?_
    rw [uIoc_of_le zero_le_one] at hz
    have nx := near hx
    have hz0 := hz.1.le
    have X0 := base_pos (show 0 < x by linarith) nx.2 hz0
    have X1 : q/2 ≤ x+(1-x)*z := by
      have : 0 ≤ (1-x)*z := mul_nonneg (by linarith) hz0
      linarith
    have z1 : 0 ≤ 1-z := by linarith [hz.2]
    unfold ker'
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) X1 _)
    have e1 : z^(k+M) ≤ 1 := pow_le_one₀ hz0 hz.2
    have e2 : z^(k+M)*(1-z) ≤ 1 := mul_le_one₀ e1 z1 (by linarith)
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) e2
  · exact intervalIntegrable_const
  · refine .of_forall fun z hz x hx => ?_
    rw [uIoc_of_le zero_le_one] at hz
    have nx := near hx
    exact ker_deriv (by linarith) nx.2 hz.1.le

/-- A bound that survives `q → 0`. -/
theorem R_le (hq : 0 < q) (hq1 : q < 1) {e : ℝ} (he : 0 < e) (heM : e ≤ M+1) : R M k q ≤ q^(-e)/e := by
  have hM : (0:ℝ) ≤ M := M.cast_nonneg
  have i : ∫ z in (0:ℝ)..1, q^(-e) * z^(e-1) = q^(-e)/e := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith))]
    simp [Real.zero_rpow he.ne', div_eq_mul_inv]
  rw [← i]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (ker_int hq hq1)
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _) fun z hz => ?_
  have hz0 := hz.1
  have X0 := base_pos hq hq1 hz0.le
  have x1 : q ≤ q+(1-q)*z := by have : 0 ≤ (1-q)*z := mul_nonneg (by linarith) hz0.le; linarith
  have x2 : z ≤ q+(1-q)*z := by nlinarith [hz.2]
  unfold ker
  rw [div_le_iff₀ (pow_pos X0 _)]
  have k1 : q^e * z^((M:ℝ)+1-e) ≤ (q+(1-q)*z)^(M+1) := by
    calc _ ≤ (q+(1-q)*z)^e * (q+(1-q)*z)^((M:ℝ)+1-e) := by
          have := Real.rpow_le_rpow hq.le x1 he.le
          have := Real.rpow_le_rpow hz0.le x2 (show 0 ≤ (M:ℝ)+1-e by linarith)
          gcongr
      _ = _ := by rw [← Real.rpow_add X0, ← Real.rpow_natCast]; push_cast; ring_nf
  have p1 := Real.rpow_pos_of_pos hq (-e)
  have p2 := Real.rpow_pos_of_pos hz0 (e-1)
  calc z^(k+M) ≤ z^M := pow_le_pow_of_le_one hz0.le hz.2.le (by omega)
    _ = q^(-e)*z^(e-1) * (q^e * z^((M:ℝ)+1-e)) := by
        have h1 : q^(-e)*q^e = 1 := by rw [← Real.rpow_add hq]; simp
        have h2 : z^(e-1)*z^((M:ℝ)+1-e) = z^M := by rw [← Real.rpow_add hz0, ← Real.rpow_natCast]; ring_nf
        rw [← h2]
        calc _ = 1*(z^(e-1)*z^((M:ℝ)+1-e)) := by ring
          _ = _ := by rw [← h1]; ring
    _ ≤ _ := by gcongr

def Ln (M n : ℕ) (q : ℝ) : ℝ := ∑ k ∈ Finset.range n, (R M k q - R M k (1-q))
def Dn (n : ℕ) (a b : ℝ) : ℝ := ∑ k ∈ Finset.range n, (1/(b+k) - 1/(a+k))
def Kn (M n : ℕ) (a b q : ℝ) : ℝ := q^a*(1-q)^b * ∑ k ∈ Finset.range n, (R M k q/(a+k) + R M k (1-q)/(b+k))

theorem Kn_deriv (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hab : a+b = M+1) :
    HasDerivAt (Kn M n a b) (dens a b q * (Ln M n q + Dn n a b)) q := by
  have hp : 0 < 1-q := by linarith
  have d1 := (Real.hasDerivAt_rpow_const (p := a) (.inl hq.ne')).mul
    (((hasDerivAt_id q).const_sub 1).rpow_const (p := b) (.inl hp.ne'))
  have d2 : HasDerivAt (fun q => ∑ k ∈ Finset.range n, (R M k q/(a+k) + R M k (1-q)/(b+k)))
      (∑ k ∈ Finset.range n, (((k+(M+1)*q)*R M k q - 1)/(q*(1-q))/(a+k)
        + -(((k+(M+1)*(1-q))*R M k (1-q) - 1)/(q*(1-q)))/(b+k))) q := by
    refine HasDerivAt.fun_sum fun k _ => ((R_deriv hq hq1).div_const _).add (HasDerivAt.div_const ?_ _)
    have := (R_deriv (M := M) (k := k) hp (by linarith)).comp q ((hasDerivAt_id q).const_sub 1)
    refine this.congr_deriv ?_
    rw [sub_sub_cancel]; ring
  refine (d1.mul d2).congr_deriv ?_
  simp only [id]
  unfold Ln Dn dens
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h1 : a+k ≠ 0 := by positivity
  have h2 : b+k ≠ 0 := by positivity
  have e1 : q^a = q^(a-1)*q := by rw [← Real.rpow_add_one hq.ne']; ring_nf
  have e2 : (1-q)^b = (1-q)^(b-1)*(1-q) := by rw [← Real.rpow_add_one hp.ne']; ring_nf
  have eM : (M:ℝ) = a+b-1 := by linarith
  simp only [Pi.mul_apply]
  rw [e1, e2, eM]
  have := hq.ne'; have := hp.ne'
  field_simp
  ring

theorem Kn_nonneg (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) : 0 ≤ Kn M n a b q := by
  have hp : 0 < 1-q := by linarith
  have := Real.rpow_pos_of_pos hq a
  have := Real.rpow_pos_of_pos hp b
  unfold Kn
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_)
  · exact div_nonneg (R_nonneg hq hq1) (by positivity)
  · exact div_nonneg (R_nonneg hp (by linarith)) (by positivity)

theorem Kn_le (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hab : a+b = M+1) :
    Kn M n a b q ≤ n*(2/a^2*(q^(a/2)*(1-q)^b) + 2/b^2*(q^a*(1-q)^(b/2))) := by
  have hp : 0 < 1-q := by linarith
  have A1 := Real.rpow_pos_of_pos hq (a/2)
  have B1 := Real.rpow_pos_of_pos hp (b/2)
  have ea : q^a = q^(a/2)*q^(a/2) := by rw [← Real.rpow_add hq]; ring_nf
  have eb : (1-q)^b = (1-q)^(b/2)*(1-q)^(b/2) := by rw [← Real.rpow_add hp]; ring_nf
  have t (k : ℕ) : R M k q/(a+k) + R M k (1-q)/(b+k) ≤ 2/a^2*(q^(a/2))⁻¹ + 2/b^2*((1-q)^(b/2))⁻¹ := by
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have r1 := R_le (M := M) (k := k) hq hq1 (e := a/2) (by linarith) (by linarith)
    have r2 := R_le (M := M) (k := k) hp (by linarith) (e := b/2) (by linarith) (by linarith)
    rw [Real.rpow_neg hq.le] at r1
    rw [Real.rpow_neg hp.le] at r2
    refine add_le_add ?_ ?_
    · calc _ ≤ (q^(a/2))⁻¹/(a/2)/a := div_le_div₀ (by positivity) r1 ha (by linarith)
        _ = _ := by field_simp
    · calc _ ≤ ((1-q)^(b/2))⁻¹/(b/2)/b := div_le_div₀ (by positivity) r2 hb (by linarith)
        _ = _ := by field_simp
  unfold Kn
  calc _ ≤ q^a*(1-q)^b * ∑ k ∈ Finset.range n, (2/a^2*(q^(a/2))⁻¹ + 2/b^2*((1-q)^(b/2))⁻¹) := by
        have := Real.rpow_pos_of_pos hq a
        have := Real.rpow_pos_of_pos hp b
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => t k) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ea, eb]; field_simp

theorem Kn_ends (ha : 0 < a) (hb : 0 < b) (hab : a+b = M+1) :
    Tendsto (Kn M n a b) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (Kn M n a b) (𝓝[<] 1) (𝓝 0) := by
  let U : ℝ → ℝ := fun q => n*(2/a^2*(q^(a/2)*(1-q)^b) + 2/b^2*(q^a*(1-q)^(b/2)))
  have Uc : Continuous U := by
    have c1 (e : ℝ) (he : 0 < e) : Continuous fun q : ℝ => q^e := Real.continuous_rpow_const he.le
    have c2 (e : ℝ) (he : 0 < e) : Continuous fun q : ℝ => (1-q)^e := (c1 e he).comp (by fun_prop)
    have := c1 (a/2) (by linarith); have := c1 a ha; have := c2 (b/2) (by linarith); have := c2 b hb
    simp only [U]; fun_prop
  have U0 : U 0 = 0 := by simp [U, Real.zero_rpow ha.ne', ha.ne']
  have U1 : U 1 = 0 := by simp [U, Real.zero_rpow hb.ne', hb.ne']
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (U0 ▸ (Uc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with q hq
    · exact Kn_nonneg hq.1 hq.2 ha hb
    · exact Kn_le hq.1 hq.2 ha hb hab
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (U1 ▸ (Uc.tendsto 1).mono_left nhdsWithin_le_nhds) ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with q hq
    · exact Kn_nonneg hq.1 hq.2 ha hb
    · exact Kn_le hq.1 hq.2 ha hb hab
end
end Corner.Cube
