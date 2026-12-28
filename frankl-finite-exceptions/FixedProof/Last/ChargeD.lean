module

public import FixedProof.Last.ChargeC

@[expose] public section

/-! Lemma 28 (c): `U(b s) ≤ C (√p_{b s + 1} + (Λ(s) / ΣW_{≤ 0})^{.06}) Λ(s)`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem interp {p a b : ℝ} (hp : 0 ≤ p) (h1 : p ≤ a) (h2 : p ≤ b) : p ≤ a ^ (0.53 : ℝ) * b ^ (0.47 : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp
  · positivity
  have ha := hp.le.trans h1
  calc p = p ^ (0.53 : ℝ) * p ^ (0.47 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
    _ ≤ _ := by gcongr

/-- comparability constant of the near range -/
noncomputable def E₁ (r : ℕ) : ℝ := Real.exp (2000 * r ^ 2 * (4 * r) ^ 2)
theorem E₁_pos : 0 < E₁ r := Real.exp_pos _
/-- constant of the far range -/
noncomputable def C₄ (r : ℕ) : ℝ := (9216 * r ^ 4 * E₁ r ^ 2) ^ (0.53 : ℝ) * (2 * Real.exp (260 * r / v r)) ^ (0.47 : ℝ)

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem below_pos (hs : 1000000 * r * η ≤ 1) : 0 < below n d m K :=
  lt_of_lt_of_le (by have := c.W0; have := c.HH0; positivity) (c.below_ge hs)

/-- the case `h √m ≤ 100` -/
theorem charge_small (hs : 1000000 * r * η ≤ 1) (hη : 16000 * r ^ 2 * η ≤ 1) (hP : h * √(m : ℝ) ≤ 100) {s : ℕ}
    (hsH : s * HH h m ≤ 1 / 2) : upper m d K F ((r - 1) * s) ≤
      40001 * (4 * r ^ 3 * Real.exp (490000 * r) * √(acc m d F (K + ((r - 1) * s + 1))) * lower m d K F s) := by
  have r3 := c.r3; have hr := c.hr; have m0 := c.m0'; have η0 := c.η0; have P0 := c.P0; have H0 := c.HH0; have hPs := c.P_sq
  have hP1 : 16000 * (r : ℝ) ^ 2 ≤ √(m : ℝ) := by
    have h1 := c.P_inv_le
    rw [div_le_iff₀ P0] at h1
    calc 16000 * (r : ℝ) ^ 2 ≤ 16000 * r ^ 2 * (η * √m) := le_mul_of_one_le_right (by positivity) h1
      _ = 16000 * r ^ 2 * η * √m := by ring
      _ ≤ 1 * √m := by gcongr
      _ = _ := one_mul _
  obtain ⟨L, hL⟩ : ∃ L, L = ⌊(m : ℝ) / (8000 * r * (r - 1 : ℕ))⌋₊ := ⟨_, rfl⟩
  have b1 : (1 : ℝ) ≤ (r - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have b2 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  have L1 : (L : ℝ) ≤ m / (8000 * r * (r - 1 : ℕ)) := hL ▸ Nat.floor_le (by positivity)
  have L2 : (m : ℝ) / (8000 * r * (r - 1 : ℕ)) < L + 1 := hL ▸ Nat.lt_floor_add_one _
  have J1 : (((r - 1) * L : ℕ) : ℝ) ≤ m / (8000 * r) := by
    push_cast
    calc ((r - 1 : ℕ) : ℝ) * L ≤ (r - 1 : ℕ) * (m / (8000 * r * (r - 1 : ℕ))) := by gcongr
      _ = _ := by field_simp
  have mr : 256000000 * (r : ℝ) ^ 4 ≤ m := by
    calc 256000000 * (r : ℝ) ^ 4 = (16000 * r ^ 2) * (16000 * r ^ 2) := by ring
      _ ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
      _ = m := hPs
  have mr2 : 16000 * (r : ℝ) ^ 2 ≤ m := by
    have : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    calc 16000 * (r : ℝ) ^ 2 ≤ 256000000 * (r ^ 2 * r ^ 2) := by nlinarith
      _ = 256000000 * (r : ℝ) ^ 4 := by ring
      _ ≤ _ := mr
  have J2 : (m : ℝ) / (16000 * r) ≤ (((r - 1) * L : ℕ) : ℝ) := by
    push_cast
    have e : (m : ℝ) / (8000 * r) ≤ (r - 1 : ℕ) * L + r := by
      calc (m : ℝ) / (8000 * r) = (r - 1 : ℕ) * (m / (8000 * r * (r - 1 : ℕ))) := by field_simp
        _ ≤ (r - 1 : ℕ) * (L + 1) := by gcongr
        _ ≤ _ := by linarith
    have e2 : (r : ℝ) ≤ m / (16000 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have e3 : (m : ℝ) / (8000 * r) = m / (16000 * r) + m / (16000 * r) := by field_simp; norm_num
    linarith
  have hsL : s < L := by
    have e1 : (s : ℝ) ≤ √m / 2 := by
      have := c.P_le_HH
      have h2 : (s : ℝ) * (1 / √(m : ℝ)) ≤ 1 / 2 := le_trans (by gcongr) hsH
      rw [mul_one_div, div_le_iff₀ P0] at h2; linarith
    have e2 : √(m : ℝ) ≤ m / (16000 * r ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc √(m : ℝ) * (16000 * r ^ 2) ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
        _ = _ := hPs
    have e3 : (m : ℝ) / (16000 * r ^ 2) ≤ L := by
      have h1 : (m : ℝ) / (16000 * r) ≤ r * L := J2.trans (by push_cast; gcongr)
      calc (m : ℝ) / (16000 * r ^ 2) = m / (16000 * r) / r := by field_simp
        _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; linarith
    have : (s : ℝ) < L := by linarith
    exact_mod_cast this
  have near := c.near_sum hsL.le (B := Real.exp (490000 * r)) (Real.exp_pos _).le J1 fun l _ hl i hi hi' => by
    have h1 : (r - 1) * l + i ≤ (r - 1) * L := by
      calc (r - 1) * l + i ≤ (r - 1) * l + (r - 1) := by omega
        _ = (r - 1) * (l + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have h2 := c.weight_compare hP hs (j := (r - 1) * l + i) (l := l) (le_trans (by exact_mod_cast h1) J1) (by
      have : 2 * l ≤ (r - 1) * l := Nat.mul_le_mul_right _ (by omega)
      omega)
    refine h2.trans (le_of_eq ?_); congr 2; ring
  set R := 4 * r ^ 3 * Real.exp (490000 * r) * √(acc m d F (K + ((r - 1) * s + 1))) * lower m d K F s
  obtain ⟨J, hJ⟩ : ∃ J, J = (r - 1) * L := ⟨_, rfl⟩
  rw [← hJ] at near J1 J2
  have hsJ : (r - 1) * s < J := hJ ▸ Nat.mul_lt_mul_of_pos_left hsL (by omega)
  have hJd := (c.sizes J1).2.2.2
  have top : up m d K F J ≤ R := le_trans (single_le_sum (f := up m d K F) (fun _ _ => up_nonneg _) (mem_Ioc.mpr ⟨hsJ, le_rfl⟩)) near
  have tail : ∑ j ∈ Ioc J (d - K), up m d K F j ≤ 40000 * R := by
    calc ∑ j ∈ Ioc J (d - K), up m d K F j ≤ ∑ j ∈ Ioc J (d - K), Real.exp (-(1 / 20000 * ((j - J : ℕ) : ℝ))) * up m d K F J := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_Ioc] at hj
          have h1 := c.weight_far hs J1 J2 (j - J)
          rw [show K + J + (j - J) = K + j by omega] at h1
          unfold up
          rw [← mul_assoc]
          exact mul_le_mul h1 (c.acc_anti (by omega)) (acc_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (weight_nonneg _ _ _ _))
      _ = (∑ j ∈ Ioc J (d - K), Real.exp (-(1 / 20000 * ((j - J : ℕ) : ℝ)))) * up m d K F J := by rw [sum_mul]
      _ ≤ (∑ i ∈ range (d + 1), Real.exp (-(1 / 20000 * (i : ℝ)))) * up m d K F J := by
          refine mul_le_mul_of_nonneg_right ?_ (up_nonneg _)
          rw [← sum_image (s := Ioc J (d - K)) (g := fun j => j - J) (f := fun i : ℕ => Real.exp (-(1 / 20000 * (i : ℝ))))
            (fun x hx y hy h => by simp only [coe_Ioc, Set.mem_Ioc] at hx hy h; omega)]
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => (Real.exp_pos _).le
          rw [mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
          rw [mem_Ioc] at hy; rw [mem_range]; omega
      _ ≤ (2 / (1 / 20000)) * up m d K F J := by
          refine mul_le_mul_of_nonneg_right (sum_exp_le (by norm_num) (by norm_num) _) (up_nonneg _)
      _ ≤ _ := by have := up_nonneg (n := n) (m := m) (d := d) (K := K) (F := F) J; linarith
  rw [upper_sum c.hKd, ← sum_Ioc_consecutive _ hsJ.le (by omega)]
  linarith

end Cut
end Last
