module

public import BoundProof.First45.Ratios

@[expose] public section

open Finset
namespace First45
variable {τ T₁ : ℝ}

theorem Reg.x_ge {C r t n N d j : ℕ} (H : Reg τ T₁ C r t n N d) (h1 : 1 ≤ τ) (hj : r*j < N) :
    0 < (N:ℝ) - r*j ∧ τ ≤ r*((d:ℝ)-j)/(N-r*j) := by
  have h2 : (r:ℝ)*j < N := by exact_mod_cast hj
  have h3 : (0:ℝ) < N - r*j := by linarith
  refine ⟨h3, ?_⟩
  rw [le_div_iff₀ h3]
  have := H.lo
  have h4 : (0:ℝ) ≤ r*j := by positivity
  nlinarith

/-- far to the right the rank sizes decrease geometrically -/
theorem tail_ratio (h1 : 1 < τ) (hT : 0 < T₁) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ Z : ℕ, 1 ≤ Z ∧ ∃ C : ℕ, ∀ r t n N d : ℕ,
    Reg τ T₁ C r t n N d → ∀ j, Z*t ≤ r*(j+1) → r*(j+1) ≤ N → j+1 ≤ d → Wt r t N d (j+1) ≤ ρ * Wt r t N d j := by
  set ρ₀ := τ * Real.exp (1-τ) with hρ₀
  have p0 : 0 < ρ₀ := by positivity
  have p1 : ρ₀ < 1 := by
    have h2 := Real.add_one_lt_exp (x := τ-1) (by linarith)
    have h3 : ρ₀ = τ / Real.exp (τ-1) := by rw [hρ₀, show 1 - τ = -(τ-1) by ring, Real.exp_neg]; rfl
    rw [h3, div_lt_one (Real.exp_pos _)]; linarith
  set ρ := (1+ρ₀)/2 with hρ
  set s := Real.log (ρ/ρ₀)/2 with hs
  have s0 : 0 < s := by
    have : 0 < Real.log (ρ/ρ₀) := Real.log_pos (by rw [lt_div_iff₀ p0]; linarith)
    linarith
  have hsρ : Real.exp s * Real.exp s * ρ₀ = ρ := by
    rw [← Real.exp_add, hs, add_halves, Real.exp_log (by positivity)]; field_simp
  obtain ⟨X, hX1, hX⟩ := xexp_small (c := Real.exp (-2)/4) (by positivity)
  obtain ⟨Z, hZ⟩ := exists_nat_ge (1/s)
  set K := X*(T₁/(τ-1)+1) with hK
  have hτ : 0 < τ - 1 := by linarith
  have K0 : 0 < K := by positivity
  obtain ⟨C, hC⟩ := exists_nat_ge (K/s)
  refine ⟨ρ, by positivity, by linarith, Z+1, by omega, C+1, fun r t n N d H j hj hjN hjd => ?_⟩
  have r0 := H.r0; have hr3 := H.r3
  have hrj : r*(j+1) = r*j + r := Nat.mul_succ _ _
  obtain ⟨hM, hx⟩ := H.x_ge h1.le (j := j) (by omega)
  have hrat := ratio_le (t := t) hr3 hjN hjd _ rfl
  set M : ℝ := (N:ℝ) - r*j with hMd
  set x : ℝ := r*((d:ℝ)-j)/M with hxd
  have hW := Wt_nonneg (r := r) (t := t) (N := N) (d := d) (j := j)
  have hj1 : (0:ℝ) < r*((j:ℝ)+1) := by positivity
  have f1 : ((t:ℝ)+r*(j+1))/(r*(j+1)) ≤ 1 + 1/((Z:ℝ)+1) := by
    rw [add_div, div_self hj1.ne', add_comm, add_le_add_iff_left, div_le_div_iff₀ hj1 (by positivity)]
    have : ((Z:ℝ)+1)*t ≤ r*(j+1) := by exact_mod_cast hj
    linarith
  have hMr : (r:ℝ) ≤ M := by
    have : (r:ℝ)*j + r ≤ N := by exact_mod_cast (by omega : r*j + r ≤ N)
    linarith
  have hdj : (0:ℝ) ≤ (d:ℝ) - j := by
    have : (j:ℝ) + 1 ≤ d := by exact_mod_cast hjd
    linarith
  rcases le_total X x with hc | hc
  · by_cases hdM : (d:ℝ) - j ≤ M
    · refine hrat.trans (mul_le_mul_of_nonneg_right ?_ hW)
      have f2 : x * Real.exp (1 - x + (r/M + (d-j)/M)) ≤ 1/4 := by
        calc _ ≤ x * Real.exp (1 - x + 2) := by
              have : (r:ℝ)/M ≤ 1 := by rw [div_le_one hM]; exact hMr
              have : ((d:ℝ)-j)/M ≤ 1 := by rw [div_le_one hM]; exact hdM
              have : 0 ≤ x := by linarith
              gcongr; linarith
          _ = (x * Real.exp (1-x)) * Real.exp 2 := by rw [Real.exp_add, mul_assoc]
          _ ≤ (Real.exp (-2)/4) * Real.exp 2 := by gcongr; exact hX x hc
          _ = 1/4 := by rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
      have f3 : 1 + 1/((Z:ℝ)+1) ≤ 2 := by
        have : 1/((Z:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ Z := Nat.cast_nonneg _; linarith
        linarith
      have f4 : 0 ≤ x * Real.exp (1 - x + (r/M + (d-j)/M)) := by have : 0 ≤ x := by linarith
                                                                 positivity
      calc _ ≤ 2 * (1/4) := mul_le_mul (f1.trans f3) f2 f4 (by norm_num)
        _ ≤ ρ := by linarith
    · have : Wt r t N d (j+1) = 0 := by
        have h4 : N < d - j + r*j := by
          have : (N:ℝ) < ((d - j + r*j : ℕ):ℝ) := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
          exact_mod_cast this
        unfold Wt
        rw [Nat.choose_eq_zero_of_lt (n := N - r*(j+1)) (by rw [Nat.mul_succ]; omega)]; simp
      rw [this]; positivity
  · refine hrat.trans (mul_le_mul_of_nonneg_right ?_ hW)
    have hCr : (C:ℝ) + 1 ≤ r := by exact_mod_cast H.hr
    have hMN : (τ-1)*N ≤ X*M := by
      have h5 : x*M = r*((d:ℝ)-j) := by rw [hxd]; field_simp
      have := H.lo
      nlinarith
    have hloss : (r:ℝ)/M + (d-j)/M ≤ s := by
      have h5 : (r:ℝ)/M ≤ X*(T₁/(τ-1))/(C+1) := by
        rw [div_le_div_iff₀ hM (by positivity)]
        have h6 : (r:ℝ)*(C+1) ≤ T₁*N := by exact_mod_cast H.Nbig
        have h7 : T₁*N ≤ T₁/(τ-1) * (X*M) := by
          calc T₁*N = T₁/(τ-1)*((τ-1)*N) := by field_simp
            _ ≤ _ := by gcongr
        linarith
      have h8 : ((d:ℝ)-j)/M ≤ X/(C+1) := by
        have : ((d:ℝ)-j)/M = x/r := by rw [hxd]; field_simp
        rw [this]; gcongr
      have h9 : K/((C:ℝ)+1) ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ s0] at hC; nlinarith
      calc _ ≤ X*(T₁/(τ-1))/(C+1) + X/(C+1) := add_le_add h5 h8
        _ = K/(C+1) := by rw [hK]; ring
        _ ≤ s := h9
    have f2 : x * Real.exp (1 - x + (r/M + (d-j)/M)) ≤ ρ₀ * Real.exp s := by
      have : 0 ≤ x := by linarith
      calc _ ≤ x * Real.exp (1 - x + s) := by gcongr
        _ = (x * Real.exp (1-x)) * Real.exp s := by rw [Real.exp_add, mul_assoc]
        _ ≤ _ := by gcongr; exact xexp_anti h1.le hx
    have f3 : 1 + 1/((Z:ℝ)+1) ≤ Real.exp s := by
      have h5 : 1/((Z:ℝ)+1) ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ s0] at hZ; nlinarith
      have := Real.add_one_le_exp s; linarith
    have f4 : 0 ≤ x * Real.exp (1 - x + (r/M + (d-j)/M)) := by have : 0 ≤ x := by linarith
                                                               positivity
    calc _ ≤ Real.exp s * (ρ₀ * Real.exp s) := mul_le_mul (f1.trans f3) f2 f4 (Real.exp_pos _).le
      _ = ρ := by rw [← hsρ]; ring

/-- near the end of the ground set the rank sizes decrease fast -/
theorem big_ratio {a : ℝ} (ha : 0 < a) : ∃ X : ℝ, 1 ≤ X ∧ ∀ C r t n N d j : ℕ, Reg τ T₁ C r t n N d →
    a*(t+r*(j+1)) ≤ r*(j+1) → r*(j+1) ≤ N → j+1 ≤ d → X * (N-r*j) ≤ r*((d:ℝ)-j) →
    Wt r t N d (j+1) ≤ 1/2 * Wt r t N d j := by
  obtain ⟨X, hX1, hX⟩ := xexp_small (c := a*Real.exp (-2)/2) (by positivity)
  refine ⟨X, hX1, fun C r t n N d j H hj hjN hjd hXx => ?_⟩
  have r0 := H.r0; have hr3 := H.r3
  have hrj : r*(j+1) = r*j + r := Nat.mul_succ _ _
  have hrat := ratio_le (t := t) hr3 hjN hjd _ rfl
  have hMr : (r:ℝ) ≤ N - r*j := by
    have : (r:ℝ)*j + r ≤ N := by exact_mod_cast (by omega : r*j + r ≤ N)
    linarith
  set M : ℝ := (N:ℝ) - r*j with hMd
  have hM : 0 < M := by linarith
  set x : ℝ := r*((d:ℝ)-j)/M with hxd
  have hc : X ≤ x := by rw [hxd, le_div_iff₀ hM]; exact hXx
  have hW := Wt_nonneg (r := r) (t := t) (N := N) (d := d) (j := j)
  have hj1 : (0:ℝ) < r*((j:ℝ)+1) := by positivity
  have f1 : ((t:ℝ)+r*(j+1))/(r*(j+1)) ≤ 1/a := by rw [div_le_div_iff₀ hj1 ha]; linarith
  by_cases hdM : (d:ℝ) - j ≤ M
  · refine hrat.trans (mul_le_mul_of_nonneg_right ?_ hW)
    have x0 : 0 ≤ x := by linarith
    have f2 : x * Real.exp (1 - x + (r/M + (d-j)/M)) ≤ a/2 := by
      calc _ ≤ x * Real.exp (1 - x + 2) := by
            have : (r:ℝ)/M ≤ 1 := by rw [div_le_one hM]; exact hMr
            have : ((d:ℝ)-j)/M ≤ 1 := by rw [div_le_one hM]; exact hdM
            gcongr; linarith
        _ = (x * Real.exp (1-x)) * Real.exp 2 := by rw [Real.exp_add, mul_assoc]
        _ ≤ (a*Real.exp (-2)/2) * Real.exp 2 := by gcongr; exact hX x hc
        _ = a/2 * (Real.exp (-2) * Real.exp 2) := by ring
        _ = a/2 := by rw [← Real.exp_add]; norm_num
    calc _ ≤ 1/a * (a/2) := mul_le_mul f1 f2 (by positivity) (by positivity)
      _ = 1/2 := by field_simp
  · have : Wt r t N d (j+1) = 0 := by
      have h4 : N < d - j + r*j := by
        have : (N:ℝ) < ((d - j + r*j : ℕ):ℝ) := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
        exact_mod_cast this
      unfold Wt
      rw [Nat.choose_eq_zero_of_lt (n := N - r*(j+1)) (by rw [Nat.mul_succ]; omega)]; simp
    rw [this]; positivity

/-- for few labels in the block the rank sizes grow fast -/
theorem small_ratio (h1 : 1 ≤ τ) (hT : 1 ≤ T₁) : ∃ a : ℝ, 0 < a ∧ a ≤ 1/(2*T₁) ∧ ∃ C : ℕ, ∀ r t n N d j : ℕ,
    Reg τ T₁ C r t n N d → r*((j:ℝ)+1) ≤ a*t →
    r*(j+1) ≤ N ∧ j+1 ≤ d ∧ 2 * Wt r t N d j ≤ Wt r t N d (j+1) := by
  obtain ⟨C, hC⟩ := near (2*T₁) 1 1 (by linarith) one_pos.le one_pos
  set a := min (1/(2*T₁)) (Real.exp (-(2*T₁) - 1)/2) with ha
  have a0 : 0 < a := by positivity
  refine ⟨a, a0, min_le_left _ _, 2*C+2, fun r t n N d j H hj => ?_⟩
  have r0 := H.r0; have hr3 := H.r3
  have ha1 : a*t ≤ N/2 := by
    calc _ ≤ 1/(2*T₁)*(T₁*N) := by gcongr; exact min_le_left _ _; exact H.tN
      _ = _ := by field_simp
  have hN := H.NR
  have hjN : r*(j+1) ≤ N := by exact_mod_cast (show (r:ℝ)*(j+1) ≤ N by linarith)
  have hd : 2*(j+1) ≤ d := by
    have h2 : (r:ℝ)*(2*(j+1)) ≤ r*d := by have := H.lo; nlinarith
    exact_mod_cast le_of_mul_le_mul_left h2 r0
  have hrj : r*(j+1) = r*j + r := Nat.mul_succ _ _
  refine ⟨hjN, by omega, ?_⟩
  obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d-j-1, by omega⟩
  obtain ⟨hM, hx⟩ := H.x_ge h1 (j := j) (by omega)
  have e1 : ((N - r*j : ℕ):ℝ) = N - r*j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((e+1:ℕ):ℝ) = d - j := by rw [← he, Nat.cast_sub (by omega)]
  have hMN : (N:ℝ)/2 ≤ N - r*j := by nlinarith
  have hdC := H.dC
  obtain ⟨g1, g2, g3⟩ := hC r (N-r*j) (e+1) (N-r*j-r) e (by have := H.hr; omega) (by omega) (by
      rw [e1, e2]
      have := H.hi
      have : (0:ℝ) ≤ r*j := by positivity
      nlinarith) (by
      rw [Nat.cast_sub (by omega : r ≤ N-r*j), sub_sub_cancel_left, abs_neg, abs_of_pos r0]; linarith) (by
      push_cast; rw [show (e:ℝ) - (e+1) = -1 by ring]; simp)
  have g4 := (abs_le.mp g3).1
  rw [Nat.cast_sub (by omega : r ≤ N-r*j)] at g4
  have ea : (0:ℝ) < (e+1:ℕ) := by positivity
  have eM : (0:ℝ) < (N-r*j:ℕ) := by rw [e1]; exact hM
  -- the outer factor
  have k1 : Real.exp (-(2*T₁)-1) * (1/r) * (N-r*j).choose (e+1) ≤ ((N-r*j-r).choose e : ℝ) := by
    rw [← exp_lc g2, ← exp_lc g1, show (1:ℝ)/r = Real.exp (Real.log (1/r)) by rw [Real.exp_log (by positivity)],
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have k2 : Real.log (1/r) ≤ - Real.log (((N-r*j:ℕ):ℝ)/(e+1:ℕ)) := by
      rw [← Real.log_inv, inv_div]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ r0 eM, e1, e2]
      rw [le_div_iff₀ hM] at hx; nlinarith
    have k3 : (r:ℝ)*(((e+1:ℕ):ℝ)/(N-r*j:ℕ)) ≤ 2*T₁ := by
      rw [← mul_div_assoc, div_le_iff₀ eM, e1, e2]
      have := H.hi
      have : (0:ℝ) ≤ r*j := by positivity
      nlinarith
    push_cast at g4 k2 k3 ⊢
    linarith
  -- the inner factor
  have k4 : (t:ℝ)/(j+1) * (t+r*j).choose j ≤ (t+r*(j+1)).choose (j+1) := by
    obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r-1, by omega⟩
    have h2 : ((t+r*j+q+1:ℕ):ℝ) * (t+r*j+q).choose j = (t+r*j+q+1).choose (j+1) * (j+1) := by exact_mod_cast Nat.add_one_mul_choose_eq (t+r*j+q) j
    rw [show t + r*(j+1) = t+r*j+q+1 by omega, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← h2]
    have h3 : ((t+r*j).choose j : ℝ) ≤ (t+r*j+q).choose j := by exact_mod_cast Nat.choose_le_choose j (by omega)
    have h4 : (t:ℝ) ≤ ((t+r*j+q+1:ℕ):ℝ) := by exact_mod_cast (by omega)
    gcongr
  have k5 : 2 ≤ (t:ℝ)/(j+1) * (Real.exp (-(2*T₁)-1) * (1/r)) := by
    have h2 : a ≤ Real.exp (-(2*T₁)-1)/2 := min_le_right _ _
    have h3 : (r:ℝ)*(j+1) ≤ Real.exp (-(2*T₁)-1)/2*t := hj.trans (by gcongr)
    have : (t:ℝ)/(j+1) * (Real.exp (-(2*T₁)-1) * (1/r)) = (t*Real.exp (-(2*T₁)-1))/(r*(j+1)) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]; linarith
  unfold Wt
  rw [he, show N - r*(j+1) = N - r*j - r by omega, show d-(j+1) = e by omega]
  calc 2 * (((t+r*j).choose j : ℝ) * (N-r*j).choose (e+1)) ≤
      ((t:ℝ)/(j+1) * (Real.exp (-(2*T₁)-1) * (1/r))) * (((t+r*j).choose j : ℝ) * (N-r*j).choose (e+1)) := by gcongr
    _ = ((t:ℝ)/(j+1) * (t+r*j).choose j) * (Real.exp (-(2*T₁)-1) * (1/r) * (N-r*j).choose (e+1)) := by ring
    _ ≤ _ := by gcongr

end First45
