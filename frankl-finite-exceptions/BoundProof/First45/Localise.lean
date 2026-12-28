module

public import BoundProof.First45.Errors
public import BoundProof.First45.OneClass

@[expose] public section

open Finset LastStretch One31
namespace First45
variable {τ T₁ : ℝ}

theorem geom_far {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (a L : ℕ) : ∑ i ∈ Ico a L, ρ^i ≤ ρ^a/(1-ρ) := by
  have h2 : 0 < 1 - ρ := by linarith
  rw [sum_Ico_eq_sum_range]
  have : ∀ i, ρ^(a+i) = ρ^a * ρ^i := fun i => pow_add _ _ _
  simp_rw [this]
  rw [← mul_sum, div_eq_mul_one_div]
  gcongr
  rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  gcongr
  have : 0 ≤ ρ^(L-a) := by positivity
  linarith

/-- the ranks far to the right are negligible -/
theorem far_sum (h1 : 1 < τ) (hT : 0 < T₁) : ∃ Z : ℕ, 1 ≤ Z ∧ ∀ ω : ℝ, 0 < ω → ∃ C : ℕ, ∀ r t n N d : ℕ,
    Reg τ T₁ C r t n N d → ∀ S : ℝ, (∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ S) →
    ∑ j ∈ (range (d+1)).filter (fun j => r*j ≤ N ∧ Z*t < r*j), Wt r t N d j ≤ ω*S := by
  obtain ⟨ρ, p0, p1, Z, hZ, C₀, H₀⟩ := tail_ratio h1 hT
  refine ⟨2*Z, by omega, fun ω hω => ?_⟩
  have p2 : 0 < 1 - ρ := by linarith
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (mul_pos hω p2) p1
  refine ⟨max C₀ (C+1), fun r t n N d H S hS => ?_⟩
  have hr3 := H.r3
  have H0 := H₀ r t n N d (H.mono (le_max_left _ _))
  have Ht := (H.mono (le_max_right _ _)).ht
  have hS0 : 0 ≤ S := (Wt_nonneg (j := 0)).trans (hS 0 (by simp) (Nat.zero_le _))
  -- `j₀` is the first index where the ratio bound applies
  set j₀ := Z*t/r with hj₀
  have k1 : r*j₀ ≤ Z*t := Nat.mul_div_le _ _
  have k2 : Z*t < r*(j₀+1) := by have := Nat.lt_mul_div_succ (Z*t) (show 0 < r by omega); simpa using this
  clear_value j₀
  have step : ∀ i, r*(j₀+i) ≤ N → j₀+i ≤ d → Wt r t N d (j₀+i) ≤ ρ^i * S := by
    intro i
    induction i with
    | zero => intro a b; simpa using hS _ a b
    | succ i ih =>
      intro a b
      rw [← add_assoc] at a b ⊢
      have a' : r*(j₀+i) ≤ N := (Nat.mul_le_mul_left r (by omega)).trans a
      refine (H0 (j₀+i) (k2.le.trans (Nat.mul_le_mul_left r (by omega))) a b).trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
      exact ih a' (by omega)
  have hsub : (range (d+1)).filter (fun j => r*j ≤ N ∧ 2*Z*t < r*j) ⊆
      ((Ico C (d+1)).filter fun i => r*(j₀+i) ≤ N ∧ j₀+i ≤ d).image fun i => j₀ + i := by
    intro j hj
    obtain ⟨a, b, c⟩ := mem_filter.mp hj
    have a := mem_range.mp a
    have e : j₀ + C < j := by
      refine Nat.lt_of_mul_lt_mul_left (a := r) ?_
      have h3 : r*C ≤ Z*t := by
        have h4 : (C+1)*r ≤ Z*t := Ht.trans (Nat.le_mul_of_pos_left t hZ)
        have : (C+1)*r = r*C + r := by ring
        omega
      have : 2*Z*t = Z*t+Z*t := by ring
      rw [Nat.mul_add]; omega
    exact mem_image.mpr ⟨j-j₀, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by
      have e' : j₀+(j-j₀) = j := Nat.add_sub_cancel' (by omega)
      rw [e']; exact ⟨b, by omega⟩⟩, Nat.add_sub_cancel' (by omega)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Wt_nonneg).trans ?_
  rw [sum_image fun x _ y _ h => by simpa using h]
  calc _ ≤ ∑ i ∈ (Ico C (d+1)).filter (fun i => r*(j₀+i) ≤ N ∧ j₀+i ≤ d), ρ^i * S :=
        sum_le_sum fun i hi => step i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
    _ ≤ ∑ i ∈ Ico C (d+1), ρ^i * S := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ i ∈ Ico C (d+1), ρ^i) * S := by rw [sum_mul]
    _ ≤ ω * S := by
        gcongr
        refine (geom_far p0 p1 _ _).trans ?_
        rw [div_le_iff₀ p2]; exact hC.le

/-- the layers of large error are negligible, even after a factor of the size of the localisation radius -/
theorem layer_sum {γ K₀ ω : ℝ} (h0 : 0 < γ) (hK : 0 < K₀) (hω : 0 < ω) : ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ L : ℕ,
    (3*H₀/γ + 1)^7 * ∑ l ∈ Ico H₀ L, (3*((l:ℝ)+1)/γ + 1) * (K₀ * Real.exp (-(γ*l/6))) ≤ ω := by
  -- `(3 (l + 1)/γ + 1) ≤ K₁ exp (γ l / 12)`
  set c := γ/12 with hc
  have c0 : 0 < c := by positivity
  set K₁ := 3/(γ*c) + 3/γ + 1 with hK₁
  have k1 : ∀ l : ℕ, 3*((l:ℝ)+1)/γ + 1 ≤ K₁ * Real.exp (c*l) := by
    intro l
    have h1 := Real.add_one_le_exp (c*l)
    have h2 : (0:ℝ) ≤ l := Nat.cast_nonneg _
    have h3 : 3*((l:ℝ)+1)/γ + 1 ≤ K₁ * (c*l+1) := by
      have : K₁ * (c*l+1) = 3*l/γ + 3/γ + 1 + 3/(γ*c) + (3/γ+1)*(c*l) := by rw [hK₁]; field_simp; ring
      rw [this]
      have : 0 ≤ 3/(γ*c) + (3/γ+1)*(c*l) := by positivity
      have : 3*((l:ℝ)+1)/γ = 3*l/γ + 3/γ := by ring
      linarith
    exact h3.trans (by gcongr)
  set ρ := Real.exp (-c) with hρ
  have p0 : 0 < ρ := Real.exp_pos _
  have p1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; linarith
  have hρl : ∀ l : ℕ, ρ^l = Real.exp (-(c*l)) := fun l => by rw [hρ, ← Real.exp_nat_mul]; congr 1; ring
  have hp : 0 < 1 - ρ := by linarith
  have h2 : Filter.Tendsto (fun H : ℕ => (3/γ + 1)^7 * (K₁*K₀/(1-ρ)) * ((H:ℝ)^7 * ρ^H)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_lt_one 7 p0.le p1).const_mul ((3/γ + 1)^7 * (K₁*K₀/(1-ρ)))
    rwa [mul_zero] at this
  obtain ⟨H₀, hH⟩ := Filter.eventually_atTop.mp ((h2.eventually_le_const hω).and (Filter.eventually_ge_atTop 1))
  obtain ⟨h3, h4⟩ := hH H₀ le_rfl
  have h5 : (3*(H₀:ℝ)/γ + 1)^7 ≤ (3/γ+1)^7 * (H₀:ℝ)^7 := by
    rw [← mul_pow]
    have : (1:ℝ) ≤ H₀ := by exact_mod_cast h4
    gcongr
    have : 3*(H₀:ℝ)/γ = 3/γ*H₀ := by ring
    rw [add_mul]; linarith
  have h6 : (3*(H₀:ℝ)/γ + 1)^7 * (K₁*K₀/(1-ρ)) * ρ^H₀ ≤ ω := by
    refine le_trans ?_ h3
    calc _ ≤ ((3/γ+1)^7 * (H₀:ℝ)^7) * (K₁*K₀/(1-ρ)) * ρ^H₀ := by gcongr
      _ = _ := by ring
  refine ⟨H₀, h4, fun L => le_trans ?_ h6⟩
  rw [mul_assoc]
  gcongr
  calc _ ≤ ∑ l ∈ Ico H₀ L, K₁*K₀ * ρ^l := by
        refine sum_le_sum fun l _ => ?_
        have : Real.exp (-(γ*l/6)) = ρ^l * ρ^l := by rw [hρl, ← Real.exp_add]; congr 1; rw [hc]; ring
        have e : Real.exp (c*l) * ρ^l = 1 := by rw [hρl, ← Real.exp_add]; simp
        calc _ ≤ (K₁ * Real.exp (c*l)) * (K₀ * (ρ^l * ρ^l)) := by rw [this]; gcongr; exact k1 l
          _ = K₁*K₀*ρ^l * (Real.exp (c*l) * ρ^l) := by ring
          _ = _ := by rw [e, mul_one]
    _ = K₁*K₀ * ∑ l ∈ Ico H₀ L, ρ^l := by rw [mul_sum]
    _ ≤ K₁*K₀ * (ρ^H₀/(1-ρ)) := by gcongr; exact geom_far p0 p1 _ _
    _ = _ := by ring

end First45
