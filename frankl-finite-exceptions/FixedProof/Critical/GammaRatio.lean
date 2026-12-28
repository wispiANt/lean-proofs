module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Bounds for `Γ(x+τ)/Γ(x)`, `0 ≤ τ ≤ 1`, by a power of one linear factor. -/
open Set Filter
open scoped Topology
namespace Critical
variable {x τ : ℝ}

theorem gamma_lower (hx : 1 - τ < x) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (x+τ-1)^τ * Real.Gamma x ≤ Real.Gamma (x+τ) := by
  have hy : 0 < x+τ-1 := by linarith
  have hx0 : 0 < x := by linarith
  have hz : 0 < x+τ := by linarith
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · rw [Real.rpow_one, Real.Gamma_add_one hx0.ne']; simp
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hy hz h0' (sub_pos.mpr h1') (by ring)
  rw [show τ*(x+τ-1)+(1-τ)*(x+τ) = x by ring] at h
  have e : Real.Gamma (x+τ) = (x+τ-1) * Real.Gamma (x+τ-1) := by
    rw [← Real.Gamma_add_one hy.ne']; ring_nf
  have g := Real.Gamma_pos_of_pos hy
  calc _ ≤ (x+τ-1)^τ * (Real.Gamma (x+τ-1)^τ * Real.Gamma (x+τ)^(1-τ)) := by gcongr
    _ = Real.Gamma (x+τ)^τ * Real.Gamma (x+τ)^(1-τ) := by
      rw [← mul_assoc, ← Real.mul_rpow hy.le g.le, ← e]
    _ = _ := by rw [← Real.rpow_add (Real.Gamma_pos_of_pos hz)]; simp

theorem gamma_upper (hx : 0 < x) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Real.Gamma (x+τ) ≤ x^τ * Real.Gamma x := by
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · rw [Real.rpow_one, Real.Gamma_add_one hx.ne']
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (show 0 < x+1 by linarith) (sub_pos.mpr h1') h0' (by ring)
  rw [show (1-τ)*x+τ*(x+1) = x+τ by ring, Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at h
  refine h.trans_eq ?_
  have : Real.Gamma x^(1-τ) * Real.Gamma x^τ = Real.Gamma x := by
    rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx)]; simp
  linear_combination x^τ * this

/-- The step `x → x+1`, with `u = 1/(x-c)`, `c = (1-τ)/3`. -/
theorem step_ineq (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1+u)^τ ≤ 1 + τ*u/(1+(1-τ)/3*u) := by
  set m := (1-τ)/3 with hm
  have m0 : 0 ≤ m := by rw [hm]; linarith
  let g : ℝ → ℝ := fun u => Real.log (1+(τ+m)*u) - Real.log (1+m*u) - τ*Real.log (1+u)
  have pos {v : ℝ} (hv : 0 ≤ v) : 0 < 1+(τ+m)*v ∧ 0 < 1+m*v ∧ 0 < 1+v := ⟨by positivity,by positivity,by positivity⟩
  have dg (v : ℝ) (hv : 0 ≤ v) : HasDerivAt g ((τ+m)/(1+(τ+m)*v) - m/(1+m*v) - τ*(1/(1+v))) v := by
    obtain ⟨a1,a2,a3⟩ := pos hv
    have l (k : ℝ) : HasDerivAt (fun v : ℝ => 1+k*v) k v := by
      simpa using ((hasDerivAt_id v).const_mul k).const_add 1
    have l1 : HasDerivAt (fun v : ℝ => 1+v) 1 v := (hasDerivAt_id v).const_add 1
    exact (((l _).log a1.ne').sub ((l _).log a2.ne')).sub ((l1.log a3.ne').const_mul τ)
  have mono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun v hv => (dg v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (dg v (interior_subset hv).1).differentiableAt.differentiableWithinAt) fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(dg v hv.1.le).deriv]
    obtain ⟨a1,a2,a3⟩ := pos hv.1.le
    have e : (τ+m)/(1+(τ+m)*v) - m/(1+m*v) - τ*(1/(1+v)) =
        τ * v * (1-τ-2*m-m*(τ+m)*v) / ((1+(τ+m)*v)*(1+m*v)*(1+v)) := by field_simp; ring
    rw [e]
    have : 0 ≤ 1-τ-2*m-m*(τ+m)*v := by
      have : (τ+m)*v ≤ 1 := by
        have : τ+m ≤ 1 := by rw [hm]; linarith
        exact mul_le_one₀ this hv.1.le hv.2.le
      nlinarith
    have := hv.1
    positivity
  have h := mono (left_mem_Icc.mpr zero_le_one) ⟨hu,hu1⟩ hu
  obtain ⟨a1,a2,a3⟩ := pos hu
  simp only [g, mul_zero, add_zero, Real.log_one, sub_self] at h
  have e : 1 + τ*u/(1+m*u) = (1+(τ+m)*u)/(1+m*u) := by field_simp; ring
  rw [e, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow a3, Real.log_div a1.ne' a2.ne']
  linarith

theorem gamma_step (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : 1 + (1-τ)/3 ≤ x) :
    x * (x+1-(1-τ)/3)^τ ≤ (x+τ) * (x-(1-τ)/3)^τ := by
  set c := (1-τ)/3 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hy : 0 < x-c := by linarith
  have h := step_ineq h0 h1 (u := 1/(x-c)) (by positivity) ((div_le_one hy).mpr (by linarith))
  rw [← hc] at h
  have e : 1 + τ*(1/(x-c))/(1+c*(1/(x-c))) = (x+τ)/x := by
    have : 0 < x := by linarith
    have h2 : 1+c*(1/(x-c)) = x/(x-c) := by field_simp; ring
    rw [h2]; field_simp
  have e2 : x+1-c = (x-c)*(1+1/(x-c)) := by field_simp; ring
  have hx0 : 0 < x := by linarith
  rw [e, le_div_iff₀ hx0] at h
  rw [e2, Real.mul_rpow hy.le (by positivity)]
  have := Real.rpow_nonneg hy.le τ
  calc _ = ((1+1/(x-c))^τ * x) * (x-c)^τ := by ring
    _ ≤ _ := by gcongr

/-- `Γ(x+τ)/Γ(x) ≤ (x - (1-τ)/3)^τ` for `x ≥ 1 + (1-τ)/3`. -/
theorem gamma_sharp (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : 1 + (1-τ)/3 ≤ x) :
    Real.Gamma (x+τ) ≤ (x-(1-τ)/3)^τ * Real.Gamma x := by
  set c := (1-τ)/3 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  let R : ℝ → ℝ := fun x => Real.Gamma (x+τ) / ((x-c)^τ * Real.Gamma x)
  have up (y : ℝ) (hy : 1+c ≤ y) : R y ≤ R (y+1) := by
    have p1 : 0 < y := by linarith
    have p2 : 0 < y-c := by linarith
    have p3 : 0 < y+1-c := by linarith
    have g1 := Real.Gamma_pos_of_pos p1
    have g2 := Real.Gamma_pos_of_pos (show 0 < y+τ by linarith)
    simp only [R]
    rw [show y+1+τ = y+τ+1 by ring, Real.Gamma_add_one (by positivity), Real.Gamma_add_one p1.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := gamma_step h0 h1 (hc ▸ hy)
    rw [← hc] at this
    calc _ = Real.Gamma (y+τ) * Real.Gamma y * (y*(y+1-c)^τ) := by ring
      _ ≤ Real.Gamma (y+τ) * Real.Gamma y * ((y+τ)*(y-c)^τ) := by gcongr
      _ = _ := by ring
  have upn (n : ℕ) : R x ≤ R (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((up (x+n) (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)).trans_eq ?_)
      push_cast; ring_nf
  have bound (n : ℕ) : R x ≤ (1 + c/(x+n-c))^τ := by
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    refine (upn n).trans ?_
    have p1 : 0 < x+n := by linarith
    have p2 : 0 < x+n-c := by linarith
    simp only [R]
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos p2 _) (Real.Gamma_pos_of_pos p1)), ← mul_assoc,
      ← Real.mul_rpow (by positivity) p2.le, show (1+c/(x+n-c))*(x+n-c) = x+n by field_simp; ring]
    exact gamma_upper p1 h0 h1
  have lim : Tendsto (fun n : ℕ => (1 + c/(x+n-c))^τ) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + c/(x+n-c)) atTop (𝓝 (1+0)) := by
      refine tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds ?_)
      have := tendsto_natCast_atTop_atTop (R := ℝ)
      exact (tendsto_atTop_add_const_left _ (x-c) this).congr fun n => by ring
    rw [add_zero] at this
    simpa using this.rpow_const (p := τ) (.inl one_ne_zero)
  have h := ge_of_tendsto' lim bound
  simp only [R] at h
  rwa [div_le_one (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos (by linarith)))] at h
end Critical
