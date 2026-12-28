module

public import FixedProof.Corner.DescAStep
public import FixedProof.Corner.DescADrift
public import FixedProof.Corner.DescBEnd
public import FixedProof.Corner.MainDescC

@[expose] public section

/-! **Proposition 14 (descent)**, both halves, with the statement of `descent` in the interface. From Lemma 12 (`desc_step`), the drift bound
(`desc_drift`), the recursion (`Env.desc_rec`), the comparison with the cube (`Env.leaf`) and the bad paths (`descent_bad`). -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

theorem descent (r : ℕ) {κ₀ : ℝ} (hκ : 0 < κ₀) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧ Ev r fun P =>
    ∀ (m : ℕ) (S : Fin r → Finset (Finset ℕ)), |(m : ℝ) - P.w| ≤ K * P.sg * P.w → Tm P.t m S →
    (∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + K * P.sg * P.t) →
    (∀ i, |P.XX ⟨m, P.d, S⟩ i - P.x m| ≤ K * P.sg * P.t) →
    P.SS ⟨m, P.d, S⟩ + c * P.cost κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (P.w ^ 15)⁻¹ ∧
    P.bad κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (P.w ^ 200)⁻¹ := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨κ₀, hκ, le_rfl, fun K _ => ⟨1, one_pos, Ev.of fun P => absurd P.r3 hr⟩⟩
  obtain ⟨κ₁, hκ₁, hstep⟩ := desc_step r
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = min (min κ₀ κ₁) (1 / 8) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκe]; positivity
  have κa : κ ≤ κ₀ := by rw [hκe]; exact (min_le_left _ _).trans (min_le_left _ _)
  have κb : κ ≤ κ₁ := by rw [hκe]; exact (min_le_left _ _).trans (min_le_right _ _)
  have κc : κ ≤ 1 / 8 := by rw [hκe]; exact min_le_right _ _
  clear hκe
  refine ⟨κ, κ0, κa, fun K hK => ?_⟩
  obtain ⟨c, C₁, hc, hC₁, hst⟩ := hstep κ κ0 κb
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨C₂, hC₂, hbd⟩ := dat_bounds r
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨δ, δ0, e1, e2, e3, e4, e5⟩ : ∃ δ : ℝ, 0 < δ ∧ 1000 * r * C * δ ≤ 1 ∧ 1000 * (r:ℝ) ^ 2 * δ ≤ 1 ∧ 100 * C₂ * δ ≤ 1 ∧ 1000 * K * δ ≤ 1 ∧
      8 * C₁ * δ ≤ 1 := by
    obtain ⟨δ, h0, h⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (1000 * r * C + 1000 * (r:ℝ) ^ 2 + 100 * C₂ + 1000 * K + 8 * C₁) = 1 :=
      ⟨(1000 * r * C + 1000 * (r:ℝ) ^ 2 + 100 * C₂ + 1000 * K + 8 * C₁)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
    have a1 : 0 < δ * (1000 * r * C) := by positivity
    have a2 : 0 < δ * (1000 * (r:ℝ) ^ 2) := by positivity
    have a3 : 0 < δ * (100 * C₂) := by positivity
    have a4 : 0 < δ * (1000 * K) := by positivity
    have a5 : 0 < δ * (8 * C₁) := by positivity
    exact ⟨δ, h0, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨c / 2, by positivity, ((((henv δ δ0 e1).and hbd).and hst).and ((desc_drift r K hK).and (descent_bad r K hK))).imp
    fun P ⟨⟨⟨E, hB⟩, hS⟩, hdr, hbad⟩ => ?_⟩
  obtain ⟨-, -, hα, hβ, -⟩ := hB
  intro m S hm htm hsz hrx
  have hbad := hbad κ κ0.le (by linarith) m S hm htm hsz hrx
  have hlow := hdr κ κ0.le (by linarith) m S hm htm hsz hrx
  refine ⟨?_, hbad⟩
  have N := E.N
  have h0 := N.h0; have w0 := N.w0; have t0 := P.t0; have s0 := N.sg0; have et0 := N.et0; have ep0 := N.ep0; have w100 := N.w100
  have hh : C₂ * P.h ^ 2 ≤ P.ep * P.h / 100 := by
    have a : P.h ≤ δ * P.ep := N.hs.trans N.see
    calc C₂ * P.h ^ 2 = C₂ * P.h * P.h := by ring
      _ ≤ C₂ * (δ * P.ep) * P.h := by gcongr
      _ = (100 * C₂ * δ) * (P.ep * P.h / 100) := by ring
      _ ≤ 1 * (P.ep * P.h / 100) := mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = _ := one_mul _
  have epd : P.ep ≤ δ := N.epe.trans (mul_le_of_le_one_right δ0.le (by linarith [N.et1, N.d1]))
  have epet : P.ep ≤ P.et / 100 := by
    have := N.epe; have := mul_le_mul_of_nonneg_right N.d1 et0.le; linarith
  -- the numbers of steps
  have epw : 100 ≤ P.ep * P.w := by
    have := E.sgw
    have b : P.sg ≤ P.ep := N.see.trans (mul_le_of_le_one_left ep0.le (by linarith [N.d1]))
    have := mul_le_mul_of_nonneg_right b w0.le
    linarith
  have epw1 : 1000 ≤ P.ep * P.w := by
    have a := N.sw
    have b : δ * (P.sg * P.w) ≤ δ * (δ * P.ep * P.w) := by gcongr; exact N.see
    have d : δ ≤ 1 / 1000 := by
      have : 1000 * (1 * 1) * δ ≤ 1000 * (r * C) * δ := by gcongr; linarith
      linarith
    have : δ * (δ * P.ep * P.w) ≤ 1 / 1000 * (1 / 1000 * P.ep * P.w) := by gcongr
    linarith
  set k₀ := ⌊P.ep * P.w⌋₊ with hk₀
  have k1 : (k₀ : ℝ) ≤ P.ep * P.w := Nat.floor_le (by positivity)
  have k2 : P.ep * P.w < k₀ + 1 := Nat.lt_floor_add_one _
  have Ks : K * P.sg * P.w ≤ P.ep * P.w / 1000 := by
    have : K * P.sg ≤ K * (δ * P.ep) := mul_le_mul_of_nonneg_left N.see hK.le
    have : 1000 * K * δ * P.ep ≤ 1 * P.ep := mul_le_mul_of_nonneg_right e4 ep0.le
    have := mul_le_mul_of_nonneg_right (show K * P.sg ≤ P.ep / 1000 by linarith) w0.le
    linarith
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have epw' : P.ep * P.w ≤ P.et / 100 * P.w := mul_le_mul_of_nonneg_right epet w0.le
  have etw' : P.et * P.w ≤ 1 / 100 * P.w := mul_le_mul_of_nonneg_right (N.et1.trans N.d1) w0.le
  have hkm : k₀ + 1 ≤ m := by exact_mod_cast (by linarith : (k₀:ℝ) + 1 ≤ m)
  obtain ⟨M, rfl⟩ : ∃ M, m = M + k₀ := ⟨m - k₀, by omega⟩
  have hM : 1 ≤ M := by omega
  push_cast at m1 m2
  have wht : P.w * P.h ≤ P.t := by
    have a := N.t2
    rw [le_div_iff₀ r0] at a
    have b : 1 ≤ (1 - δ) * r := by nlinarith only [r3, N.d1]
    have := mul_le_mul_of_nonneg_right b (mul_pos w0 h0).le
    linarith
  have hk : 2 * κ * P.h * k₀ ≤ P.ep * P.w * P.h / 4 := by
    calc 2 * κ * P.h * k₀ ≤ 2 * (1 / 8) * P.h * (P.ep * P.w) := by gcongr
      _ = _ := by ring
  have hkD : 2 * κ * P.h * k₀ ≤ P.ep * P.t := by
    have := mul_le_mul_of_nonneg_left wht ep0.le
    have : 0 ≤ P.ep * P.w * P.h := by positivity
    linarith
  have C₁w : 8 * C₁ ≤ P.w := by
    have := mul_le_mul_of_nonneg_left N.w1 (show 0 ≤ 8 * C₁ by linarith)
    have := mul_le_mul_of_nonneg_right e5 w0.le
    linarith
  have χ0 := N.chi_pos
  have hrec := E.desc_rec (M := M) (k₀ := k₀) (c := c) (C₁ := C₁) (e := 16 * r * P.chi) κ0.le hM
    (fun k hk => by
      have : (k:ℝ) ≤ k₀ := by exact_mod_cast hk
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    hkD hc.le hC₁ (by linarith) hS (by positivity)
    (fun x hI hx hl => by
      have hxm : (x.m:ℝ) = M := by exact_mod_cast hI.m
      have hD := hI.D1
      push_cast at hD
      exact E.leaf e2 (hα.trans hh) (hβ.trans hh) hx (by rw [hxm]; linarith) (by rw [hxm]; linarith) (by linarith) hl)
    k₀ ⟨M + k₀, P.d, S⟩ ⟨rfl, le_rfl, le_rfl, by simp⟩
  -- the factors
  set y := C₁ / P.w with hy
  have y0 : 0 < y := by positivity
  have ky : k₀ * y ≤ 1 / 8 := by
    calc k₀ * y ≤ (P.ep * P.w) * y := by gcongr
      _ = C₁ * P.ep := by rw [hy]; field_simp
      _ ≤ C₁ * δ := by gcongr
      _ ≤ _ := by linarith
  have y1 : y ≤ 1 / 8 := by rw [hy, div_le_iff₀ w0]; linarith
  have f1 : 1 / 2 ≤ (1 - y) ^ k₀ := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -y by linarith) k₀
    rw [← sub_eq_add_neg] at this
    linarith
  have f2 : (1 + 2 * C₁ / P.w) ^ k₀ ≤ 2 := by
    have a : 1 + 2 * C₁ / P.w ≤ Real.exp (2 * y) := by
      have := Real.add_one_le_exp (2 * y); rw [hy] at this ⊢; rw [mul_div_assoc]; linarith
    calc (1 + 2 * C₁ / P.w) ^ k₀ ≤ Real.exp (2 * y) ^ k₀ := by gcongr
      _ = Real.exp (2 * (k₀ * y)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
        exact this.trans (by norm_num)
  have cost0 := E.cost_nonneg κ k₀ ⟨M + k₀, P.d, S⟩
  have bad0 := E.bad_nonneg κ k₀ ⟨M + k₀, P.d, S⟩
  have low0 := E.low_nonneg κ k₀ ⟨M + k₀, P.d, S⟩
  have g1 : c / 2 * P.cost κ k₀ ⟨M + k₀, P.d, S⟩ ≤ c * (1 - y) ^ k₀ * P.cost κ k₀ ⟨M + k₀, P.d, S⟩ := by
    refine mul_le_mul_of_nonneg_right ?_ cost0
    have := mul_le_mul_of_nonneg_left f1 hc.le
    linarith
  -- the sizes
  have w1 : 1 ≤ P.w := by linarith
  have p : ∀ k, 28 ≤ k → (P.w ^ k)⁻¹ ≤ (P.w ^ 28)⁻¹ := fun k hk => inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 hk)
  have s1 : (k₀:ℝ) * (P.w ^ 30)⁻¹ ≤ (P.w ^ 28)⁻¹ := by
    have a : (k₀:ℝ) ≤ P.w := by linarith
    calc (k₀:ℝ) * (P.w ^ 30)⁻¹ ≤ P.w * (P.w ^ 30)⁻¹ := by gcongr
      _ = (P.w ^ 29)⁻¹ := by field_simp
      _ ≤ _ := p 29 (by norm_num)
  have s2 : 16 * r * P.chi ≤ (P.w ^ 28)⁻¹ := by
    have a : 16 * (r:ℝ) ≤ P.w := by
      have h1 := mul_le_mul_of_nonneg_left N.w1 (show 0 ≤ 1000 * (r:ℝ) * C by positivity)
      have h2 := mul_le_mul_of_nonneg_right e1 w0.le
      have h3 : 1000 * (r:ℝ) * 1 ≤ 1000 * r * C := by gcongr
      linarith
    calc 16 * r * P.chi ≤ P.w * P.chi := by gcongr
      _ = (P.w ^ 59)⁻¹ := by unfold Dat.chi; field_simp
      _ ≤ _ := p 59 (by norm_num)
  have s3 : P.w * (P.bad κ k₀ ⟨M + k₀, P.d, S⟩ + P.low κ k₀ ⟨M + k₀, P.d, S⟩) ≤ 2 * (P.w ^ 28)⁻¹ := by
    calc _ ≤ P.w * ((P.w ^ 200)⁻¹ + (P.w ^ 200)⁻¹) := by gcongr
      _ = 2 * (P.w ^ 199)⁻¹ := by field_simp; ring
      _ ≤ _ := by have := p 199 (by norm_num); linarith
  have q0 : 0 < (P.w ^ 28)⁻¹ := by positivity
  have s4 : 8 * (P.w ^ 28)⁻¹ ≤ (P.w ^ 15)⁻¹ := by
    have : P.w * (P.w ^ 28)⁻¹ = (P.w ^ 27)⁻¹ := by field_simp
    have a : (P.w ^ 27)⁻¹ ≤ (P.w ^ 15)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 (by norm_num))
    have := mul_le_mul_of_nonneg_right (show 8 ≤ P.w by linarith) q0.le
    linarith
  have fin := mul_le_mul f2 (add_le_add (add_le_add s1 s2) s3) (by positivity) (by norm_num)
  linarith

end Corner
