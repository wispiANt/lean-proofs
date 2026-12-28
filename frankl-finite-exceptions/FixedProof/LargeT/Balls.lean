module

public import FixedProof.LargeT.Near

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j K : ℕ} {ρ a b w : ℝ}

theorem Par.Z (P : Par r c n t d ρ a b w) : 1 + c ≤ ρ ^ r ∧ ρ ^ r ≤ (1 / c) ^ r := by
  have := P.rlo; have h1 := P.rho1; have c0 := P.c0
  exact ⟨this.trans (le_self_pow₀ h1.le (by have := P.r3; omega)), pow_le_pow_left₀ (by linarith) P.rhi _⟩

theorem Par.id1 (P : Par r c n t d ρ a b w) : (1 - b + b / ρ ^ r) * ρ = 1 ∧ a = b / ρ ^ r * ρ := by
  have hρ : 0 < ρ := by linarith [P.rho1]
  have h1 := P.top; have h2 := P.ratio; have b1 := P.b1
  have h3 : a * ρ ^ r = b * ρ := by
    have h4 : 1 - b ≠ 0 := by linarith
    apply mul_right_cancel₀ h4
    rw [h1] at h2; linarith
  have h4 : a = b / ρ ^ r * ρ := by field_simp; linarith
  refine ⟨?_, h4⟩
  rw [add_mul, ← h4]; linarith

set_option maxHeartbeats 1600000 in
/-- the numbers of one ball near the critical point -/
theorem ball_near (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, |(m:ℝ) - w| ≤ κ * t → |(K:ℝ) - a * w| ≤ κ * t →
    m + 1 ≤ n ∧ K + 1 ≤ d ∧ (0:ℝ) < (ball n d m K).card ∧
    |((layer n d m K).card : ℝ) - (1 - 1 / ρ ^ r) * (ball n d m K).card| ≤ C * κ * (ball n d m K).card ∧
    |((layer n d m (K+1)).card : ℝ) - (ρ ^ r - 1) * (ball n d m K).card| ≤ C * κ * (ball n d m K).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨1, one_pos, Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩⟩
  obtain ⟨C₁, h1⟩ : ∃ C₁ : ℝ, C₁ = 48 / c ^ 2 := ⟨_, rfl⟩
  have p1 : 0 < C₁ := by rw [h1]; positivity
  have q0 : (0:ℝ) < (1 / c) ^ r := by positivity
  refine ⟨(2 * C₁ + 1) + 2 * (1 / c) ^ r * (3 * C₁ + 1), by positivity, ?_⟩
  refine ((((Sm.pos.and (Sm.lin C₁ (show 0 < c / 4 by positivity))).and (Sm.lin 2 (show 0 < c / 2 by positivity)))).and
    (Sm.lin 1 (show (0:ℝ) < 1 by norm_num))).imp ?_
  rintro κ ⟨⟨⟨hκ, e1⟩, e2⟩, e3⟩
  refine ⟨⌈1 / κ⌉₊ + ⌈(4 / (c * κ) + 1) / κ⌉₊ + ⌈2 / c⌉₊, fun n t d ρ a b w P ht m K hm hK => ?_⟩
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have g1 : 1 ≤ κ * t := ceil_mul hκ (by omega)
  have g2 : 4 / (c * κ) + 1 ≤ κ * t := by
    have e1 := Nat.le_ceil ((4 / (c * κ) + 1) / κ)
    have e2 : ((⌈(4 / (c * κ) + 1) / κ⌉₊ : ℕ) : ℝ) ≤ t := by
      exact_mod_cast (by omega : ⌈(4 / (c * κ) + 1) / κ⌉₊ ≤ t)
    have := (div_le_iff₀ hκ).mp (e1.trans e2)
    linarith
  have g3 : 2 / c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ t))
  have g3 : 2 ≤ c * t := by rwa [div_le_iff₀ hc, mul_comm] at g3
  obtain ⟨z1, z2⟩ := P.Z
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ρ ^ r := ⟨_, rfl⟩
  have rat : ∀ j : ℕ, |(j:ℝ) - a * w| ≤ 2 * κ * t → m ≤ n ∧ j + 1 ≤ d ∧ (0:ℝ) < (layer n d m j).card ∧
      Z * (1 - C₁ * κ) * (layer n d m j).card ≤ (layer n d m (j+1)).card ∧
      ((layer n d m (j+1)).card : ℝ) ≤ Z * (1 + C₁ * κ) * (layer n d m j).card := fun j hj => by
    have e : 24 / c ^ 2 * (2 * κ) = C₁ * κ := by rw [h1]; ring
    have := ratio_near P (κ := 2 * κ) (m := m) (j := j) (by linarith) (by rw [e]; linarith) (by linarith) (by linarith) hj
    rwa [e, ← hZ] at this
  rw [← hZ] at z1 z2 ⊢
  have Z0 : 0 < Z := by linarith
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  obtain ⟨k1, k2⟩ := abs_le.mp hK
  obtain ⟨hmn, hKd, W0, hup, hup'⟩ := rat K (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hmn' : m + 1 ≤ n := by
    have h2 := P.nw; have h3 := P.tn
    have h4 : c * t ≤ c * n := by gcongr
    have h5 : κ * t ≤ c / 4 * t := by gcongr; linarith
    have : (m:ℝ) < n := by linarith
    have : m < n := by exact_mod_cast this
    omega
  -- the number of layers used
  obtain ⟨H, hH⟩ : ∃ H, H = ⌊κ * (t:ℝ)⌋₊ := ⟨_, rfl⟩
  have H1 : (H:ℝ) ≤ κ * t := by rw [hH]; exact Nat.floor_le (by linarith)
  have H2 : 4 / (c * κ) ≤ H := by
    have := Nat.lt_floor_add_one (κ * (t:ℝ)); rw [← hH] at this; linarith
  have awl : 2 * κ * t ≤ a * w := by
    have : c * t ≤ a * w := mul_le_mul P.alo P.tw ht0.le P.a0.le
    have : 2 * κ * t ≤ c / 2 * t := by gcongr
    have : 0 < c * t := by positivity
    linarith
  have HK : H ≤ K := by exact_mod_cast (by linarith : (H:ℝ) ≤ K)
  have q4 : C₁ * κ ≤ 1 / 4 := by linarith
  have q0' : 0 ≤ C₁ * κ := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 / (Z * (1 - C₁ * κ)) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / (Z * (1 + C₁ * κ)) := ⟨_, rfl⟩
  have Zl : 1 + c / 2 ≤ Z * (1 - C₁ * κ) := by nlinarith
  have μ0 : 0 < μ := by rw [hμ]; exact one_div_pos.mpr (by linarith)
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ 1 := by rw [hν, div_le_one (by positivity)]; nlinarith
  have y0 : 0 < 1 / Z := by positivity
  have y1 : 1 / Z ≤ 1 := by rw [div_le_one Z0]; linarith
  have μy : μ ≤ 1 / Z + 2 * (C₁ * κ) := by
    have : μ ≤ 1 / Z * (1 + 2 * (C₁ * κ)) := by
      rw [hμ, ← div_div, div_eq_mul_inv (1 / Z)]
      refine mul_le_mul_of_nonneg_left ?_ y0.le
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have : 1 / Z * (2 * (C₁ * κ)) ≤ 1 * (2 * (C₁ * κ)) := by gcongr
    linarith
  have νy : 1 / Z - C₁ * κ ≤ ν := by
    have : 1 / Z * (1 - C₁ * κ) ≤ ν := by
      rw [hν, ← div_div, div_eq_mul_inv (1 / Z) (1 + _)]
      refine mul_le_mul_of_nonneg_left ?_ y0.le
      rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
    have : 1 / Z * (C₁ * κ) ≤ 1 * (C₁ * κ) := by gcongr
    linarith
  have μH : μ ^ H ≤ κ := by
    have h2 := one_add_mul_le_pow (show (-2:ℝ) ≤ c / 2 by linarith) H
    have h3 : (1 + c / 2) ^ H ≤ (Z * (1 - C₁ * κ)) ^ H := pow_le_pow_left₀ (by positivity) Zl _
    have h4 : 1 / κ ≤ H * (c / 2) := by
      calc 1 / κ ≤ 4 / (c * κ) * (c / 2) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have h6 : 0 < Z * (1 - C₁ * κ) := by linarith
    rw [hμ, div_pow, one_pow, div_le_iff₀ (pow_pos h6 _)]
    have h5 : 1 / κ ≤ (Z * (1 - C₁ * κ)) ^ H := by linarith
    rw [div_le_iff₀ hκ] at h5; linarith
  have gK := geo (g := fun j => ((ball n d m j).card : ℝ)) (W := fun j => ((layer n d m j).card : ℝ)) (μ := μ) (ν := ν)
    HK (by simp only [ball_zero]) (fun j => by rw [ball_succ]; push_cast; ring) (fun _ => Nat.cast_nonneg _)
    μ0.le ν1 (fun j hj => by
      obtain ⟨i, rfl⟩ : ∃ i, K = i + 1 := ⟨K - 1, by omega⟩
      obtain ⟨-, -, V0, hv, -⟩ := rat i (abs_le.mpr ⟨by push_cast at k1; linarith, by push_cast at k2; linarith⟩)
      have h2 : ((layer n d m (i+1)).card : ℝ) * (layer n d m j).card ≤ (layer n d m i).card * (layer n d m (j+1)).card := by
        exact_mod_cast layer_lc (d := d) hmn (by omega : j ≤ i)
      rw [hμ, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
      refine le_of_mul_le_mul_right ?_ V0
      calc _ = (Z * (1 - C₁ * κ) * (layer n d m i).card) * (layer n d m j).card := by ring
        _ ≤ (layer n d m (i+1)).card * (layer n d m j).card := by gcongr
        _ ≤ _ := h2
        _ = _ := mul_comm _ _)
    (fun j hj hj' => by
      have h2 : (K:ℝ) ≤ j + H := by exact_mod_cast (by omega : K ≤ j + H)
      have h3 : (j:ℝ) ≤ K := by exact_mod_cast hj.le
      obtain ⟨-, -, -, -, hv⟩ := rat j (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [hν, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm]
      exact hv)
  have G0 : (0:ℝ) < (ball n d m K).card :=
    lt_of_lt_of_le W0 (by exact_mod_cast card_le_card layer_sub)
  have hWG : ((layer n d m K).card : ℝ) ≤ (ball n d m K).card := by exact_mod_cast card_le_card layer_sub
  generalize ((ball n d m K).card : ℝ) = G at *
  generalize ((layer n d m K).card : ℝ) = W at *
  generalize ((layer n d m (K+1)).card : ℝ) = W' at *
  have l1 : (1 - 1 / Z - 2 * (C₁ * κ)) * G ≤ W := le_trans (mul_le_mul_of_nonneg_right (by linarith) G0.le) gK.1
  have l2 : W ≤ (1 - 1 / Z + (C₁ * κ + κ)) * G := gK.2.trans (mul_le_mul_of_nonneg_right (by linarith) G0.le)
  have X0 : 0 ≤ C₁ * κ * G := by positivity
  have X1 : 0 ≤ κ * G := by positivity
  have X2 : 0 ≤ 2 * (1 / c) ^ r * (3 * C₁ + 1) * κ * G := by positivity
  refine ⟨hmn', hKd, G0, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have e4 : Z * ((1 - 1 / Z) * G) = (Z - 1) * G := by field_simp
  have k3 : Z * (C₁ * κ) * W ≤ (1 / c) ^ r * (C₁ * κ) * G := by gcongr
  have k4 : Z * ((2 * (C₁ * κ) + κ) * G) ≤ (1 / c) ^ r * ((2 * (C₁ * κ) + κ) * G) := by gcongr
  have k5 : Z * ((1 - 1 / Z - 2 * (C₁ * κ)) * G) ≤ Z * W := by gcongr
  have k6 : Z * W ≤ Z * ((1 - 1 / Z + (C₁ * κ + κ)) * G) := by gcongr
  have k7 : 0 ≤ Z * κ * G := by positivity
  have k8 : 0 ≤ Z * (C₁ * κ) * G := by positivity
  have k9 : 0 ≤ (1 / c) ^ r * (3 * C₁ + 1) * κ * G := by positivity
  rw [abs_le]; constructor <;> linarith

end LargeT
