module

public import FixedProof.Step.Prop37
public import FixedProof.Step.Prop38
public import FixedProof.Step.SBound
public import FixedProof.Step.Asymp
public import FixedProof.Step.Reduce
public import FixedProof.Close

@[expose] public section

/-! **The Main Theorem in range (I)**, `w ≤ t^(9/4)`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- Theorem 15, with the coupling supplied -/
theorem close_blockI {r : ℕ} (hr : 3 ≤ r) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (x : Data r) (F : Finset (Finset (Fin x.n))) (K : ℕ),
      x.z ^ 2 ≤ C₁ * Real.log x.t → Real.log (2 * x.w) / x.t * (1 + x.z) ^ 2 ≤ c → 1 / c ≤ x.w → 8 * (x.t : ℝ) ≤ x.w →
      Sized x.d F → Feasible r x.t F → Shifted F → |(x.m K : ℝ) - x.w| ≤ r → (block x.n x.d (x.m K) K).card ≤ F.card →
      ((symmDiff F (block x.n x.d (x.m K) K)).card : ℝ) ≤ C * (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * (block x.n x.d (x.m K) K).card := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C₀, hC₀⟩ := LastClose.exists_coupling (show 0 < 1 / (r : ℝ) by positivity) (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  obtain ⟨C, c, a1, a2, H⟩ := LastClose.close_of_coupling hr hC₀ le_rfl hC₁
  exact ⟨C, c, a1, a2, fun x F K h1 h2 h3 h4 h5 h6 h7 h8 h9 => (H x F K h1 h2 h3 h4 h5 h6 h7 h8 h9).1⟩

/-- the pure width next to `w` from below -/
theorem first_width {r : ℕ} (hr : 3 ≤ r) (x : Data r) (h : (x.t : ℝ) ≤ x.w) : ∃ K : ℕ, (x.m K : ℝ) ≤ x.w ∧ x.w - r ≤ x.m K ∧ x.m K ≤ x.n := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h1 : 0 ≤ (x.w - x.t) / r := div_nonneg (by linarith) r0.le
  have a1 := Nat.floor_le h1
  have a2 := Nat.lt_floor_add_one ((x.w - x.t) / r)
  rw [le_div_iff₀ r0] at a1; rw [div_lt_iff₀ r0] at a2
  have e : (x.m ⌊(x.w - x.t) / r⌋₊ : ℝ) = x.t + r * ⌊(x.w - x.t) / r⌋₊ := by unfold Data.m; push_cast; ring
  refine ⟨⌊(x.w - x.t) / r⌋₊, by rw [e]; linarith, by rw [e]; linarith, ?_⟩
  have h2 : (x.m ⌊(x.w - x.t) / r⌋₊ : ℝ) ≤ x.n := by rw [e]; have := x.w_le; have := x.w_pos; linarith
  exact_mod_cast h2

/-- `S H` and `S` at the widths of Proposition 37 -/
theorem small_at {S S' X H H' C t : ℝ} (X1 : 1 ≤ X) (hC : 2 * C ≤ X) (hS : S ≤ S') (S0 : 0 ≤ S) (hH : H ≤ 2 * H') (H0 : 0 < H')
    (hX : X ^ 32 = t) (key : S' * H' * X ^ 7 ≤ C) (hm : 1 / X ^ 36 ≤ H') : S * H * X ^ 2 ≤ 1 ∧ S * X ^ 2 ≤ t := by
  have X0 : 0 < X := by linarith
  have S'0 := S0.trans hS
  have a0 : 0 ≤ S' * H' := mul_nonneg S'0 H0.le
  constructor
  · calc S * H * X ^ 2 ≤ S' * (2 * H') * X ^ 2 :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hH S0).trans (mul_le_mul_of_nonneg_right hS (by positivity))) (by positivity)
      _ = 2 * (S' * H' * X ^ 2) := by ring
      _ ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ X0
        have : S' * H' * X ^ 2 * X ≤ S' * H' * X ^ 7 := by
          rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by norm_num)) a0
        linarith
  · have b1 : S ≤ S' * H' * X ^ 36 := by
      have : 1 ≤ H' * X ^ 36 := by rwa [div_le_iff₀ (by positivity)] at hm
      nlinarith [mul_le_mul_of_nonneg_left this (S0.trans hS)]
    have C0 : S' * H' * X ^ 7 ≤ X := by linarith [mul_nonneg a0 (pow_nonneg X0.le 7)]
    rw [← hX]
    calc S * X ^ 2 ≤ S' * H' * X ^ 36 * X ^ 2 := by gcongr
      _ = S' * H' * X ^ 7 * X ^ 31 := by rw [mul_assoc (S' * H'), mul_assoc (S' * H'), ← pow_add, ← pow_add]
      _ ≤ X * X ^ 31 := by gcongr
      _ = X ^ 32 := by rw [← pow_succ']

set_option maxHeartbeats 1000000 in
/-- **The Main Theorem in range (I).** -/
theorem main_range_one {r : ℕ} (hr : 3 ≤ r) (C₁ : ℝ) : MainTheoremI r C₁ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  -- a larger constant is harmless
  suffices H : ∀ C₁ : ℝ, 0 < C₁ → ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t → x.Range C₁ → x.w ≤ (x.t : ℝ) ^ (9 / 4 : ℝ) →
      ∃ m K : ℕ, m = x.t + r * K ∧ m ≤ x.n ∧ x.F = block x.n x.d m K by
    refine reductionI hr ?_
    obtain ⟨T, H⟩ := H (max C₁ 1) (by positivity)
    refine ⟨T, fun x h1 h2 h3 => H x h1 ?_ h3⟩
    unfold Data.Range at h2 ⊢
    refine h2.trans_le ?_
    have := Real.log_nonneg x.t_real
    gcongr; exact le_max_left _ _
  clear C₁
  intro C₁ hC₁
  obtain ⟨δ₁, d1, R⟩ := reduction_step hr
  obtain ⟨δ₂, d2, P⟩ := step_small hr
  obtain ⟨δ₀, hδ⟩ : ∃ δ₀, δ₀ = min δ₁ δ₂ := ⟨_, rfl⟩
  have δ0 : 0 < δ₀ := hδ ▸ lt_min d1 d2
  obtain ⟨ε, D, ε0, R⟩ := R δ₀ δ0 (hδ ▸ min_le_left _ _)
  obtain ⟨X₀, η₁, X01, h10, P⟩ := P δ₀ δ0 (hδ ▸ min_le_right _ _) ε D ε0
  obtain ⟨η₂, h20, R⟩ := R η₁ h10
  obtain ⟨Cs, η₃, Cs0, h30, B⟩ := transition_bound hr δ0
  obtain ⟨C₂, C₃, C20, C30, N⟩ := range_numbers hr hC₁
  obtain ⟨Cb, c, Cb0, c0, CB⟩ := close_blockI hr C20
  -- the quality of the first cut
  obtain ⟨η, hη⟩ : ∃ η, η = min (min η₂ η₃ / (4 * r)) (1 / (400 * r ^ 2)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have e1 : 4 * r * η ≤ min η₂ η₃ := by
    have : η ≤ min η₂ η₃ / (4 * r) := hη ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have e2 : r * (4 * r * η) ≤ 1 / 100 := by
    have : η ≤ 1 / (400 * r ^ 2) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = Cs * (Cb * C₃ + 2) := ⟨_, rfl⟩
  have C40 : 0 < C₄ := by rw [hC₄]; positivity
  obtain ⟨T, N⟩ := N (X₀ + 1 / c + 2 * C₄ + (r + Cb * C₃ + 1) / η + 2 * r)
  refine ⟨T, fun x hT hR hw => ?_⟩
  obtain ⟨X, X1, XA, Xt, hX, w8, wX, ht2, z2, β2, z0, β0, b4⟩ := N x.toData hT hR hw
  have g1 : 0 < 1 / c := by positivity
  have g2 : 0 < (r + Cb * C₃ + 1) / η := by positivity
  have XX : X₀ ≤ X := by linarith only [XA, g1, g2, C40, r0]
  have Xc : 1 / c ≤ X := by linarith only [XA, X01, g2, C40, r0]
  have X4 : 2 * C₄ ≤ X := by linarith only [XA, X01, g1, g2, r0]
  have Xr : 2 * (r : ℝ) ≤ X := by linarith only [XA, X01, g1, g2, C40]
  have Xη : r + Cb * C₃ + 1 ≤ η * X := by
    have : (r + Cb * C₃ + 1) / η ≤ X := by linarith only [XA, X01, g1, C40, r0]
    rw [div_le_iff₀ η0] at this; linarith only [this]
  have CC : 0 < Cb * C₃ := by positivity
  have X0 : 0 < X := by linarith only [X1]
  have t1 := x.t_real
  have Xt' : X ≤ x.t := by rw [← Xt]; exact le_self_pow₀ X1 (by norm_num)
  have w0 := x.w_pos; have h0 := x.h_pos
  have Xw : X ≤ x.w := by linarith only [Xt', w8, t1]
  obtain ⟨K₀, k1, k2, k3⟩ := first_width hr x.toData (by linarith only [w8, t1])
  have bl : (block x.n x.d (x.m K₀) K₀).card ≤ x.F.card := x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl k3)
  have cl := CB x.toData x.F K₀ z2 (by
      refine le_of_mul_le_mul_right (β2.trans ?_) X0
      rw [div_le_iff₀ c0] at Xc; linarith only [Xc]) (Xc.trans Xw) w8 x.largest.1 x.largest.2.1 x.shifted
    (by rw [abs_le]; constructor <;> linarith only [k1, k2, r0]) bl
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Cb * (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) := ⟨_, rfl⟩
  rw [← hω] at cl
  have ω0 : 0 ≤ ω := by rw [hω]; have := Real.rpow_nonneg β0 (1 / 4 : ℝ); have : 0 ≤ 1 + x.z := by linarith only [z0]
                        positivity
  have ω7 : ω * X ^ 7 ≤ Cb * C₃ := by
    calc _ = Cb * ((Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * X ^ 7) := by rw [hω]; ring
      _ ≤ _ := by gcongr
  have X7 : X ≤ X ^ 7 := le_self_pow₀ X1 (by norm_num)
  have near : x.Near η K₀ := by
    refine ⟨k3, ?_, ?_, ?_, cl.trans ?_⟩
    · calc (1 : ℝ) ≤ η * X := by linarith only [Xη, CC, r0]
        _ ≤ _ := by gcongr
    · refine le_of_mul_le_mul_right ?_ X0
      calc x.h * X ≤ x.h * X ^ 30 := by gcongr; exact le_self_pow₀ X1 (by norm_num)
        _ ≤ 1 := hX
        _ ≤ _ := by linarith only [Xη, CC, r0]
    · have : (r : ℝ) ≤ η * x.w := by
        calc (r : ℝ) ≤ η * X := by linarith only [Xη, CC]
          _ ≤ _ := by gcongr
      rw [abs_le]; constructor <;> linarith only [k1, k2, r0, this]
    · gcongr
      refine le_of_mul_le_mul_right ?_ X0
      calc ω * X ≤ ω * X ^ 7 := by gcongr
        _ ≤ _ := ω7
        _ ≤ _ := by linarith only [Xη, r0]
  have cut := near.cut hr e2
  have m0 := cut.m0'
  -- the bound for `S`
  have H0 := cut.HH0
  have hH : HH x.h (x.m K₀) * X ^ 7 ≤ 2 := by
    have a1 : x.h * X ^ 7 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by norm_num)) h0.le).trans hX
    have a2 : X ^ 7 ≤ √(x.m K₀ : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (X ^ 7) ^ 2 = X ^ 14 := by rw [← pow_mul]
        _ ≤ X ^ 32 := pow_le_pow_right₀ X1 (by norm_num)
        _ = x.t := Xt
        _ ≤ x.m K₀ := by unfold Data.m; push_cast; linarith only [show (0 : ℝ) ≤ r * K₀ by positivity]
    have a3 : 1 / √(x.m K₀ : ℝ) * X ^ 7 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr m0)]; exact a2
    unfold HH; linarith only [a1, a3]
  have hm : 1 / X ^ 36 ≤ HH x.h (x.m K₀) := by
    have a1 : √(x.m K₀ : ℝ) ≤ X ^ 36 := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul]; exact k1.trans wX
    have a2 : 1 / X ^ 36 ≤ 1 / √(x.m K₀ : ℝ) := one_div_le_one_div_of_le (Real.sqrt_pos.mpr m0) a1
    unfold HH; linarith only [a2, h0]
  have key : transition r (x.m K₀) x.d K₀ x.F δ₀ * HH x.h (x.m K₀) * X ^ 7 ≤ C₄ := by
    calc _ ≤ Cs * (ω + HH x.h (x.m K₀)) * X ^ 7 := mul_le_mul_of_nonneg_right (B cut (e1.trans (min_le_right _ _)) ω0 cl) (by positivity)
      _ = Cs * (ω * X ^ 7 + HH x.h (x.m K₀) * X ^ 7) := by ring
      _ ≤ _ := by rw [hC₄]; gcongr
  refine R cut (e1.trans (min_le_left _ _)) fun m K η' hη' c' hS _ => ?_
  have m4 : (x.m K₀ : ℝ) ≤ 4 * m := by
    have a1 := cut.t_ge; have a2 := c'.t_le; have a3 := cut.η1; have a4 := c'.η1
    have rh : 0 < r * x.h := by positivity
    have m0' := c'.m0'
    refine le_of_mul_le_mul_left ?_ rh
    have b1 : (1 / 2) * ((r * x.h) * x.m K₀) ≤ (1 - 4 * r * η) * ((r * x.h) * x.m K₀) := by gcongr; linarith only [a3]
    have b2 : (1 + η') * ((r * x.h) * m) ≤ 2 * ((r * x.h) * m) := by gcongr; linarith only [a4]
    linarith only [a1, a2, b1, b2]
  obtain ⟨s1, s2⟩ := small_at (S := transition r m x.d K x.F δ₀) (H := HH x.h m) X1 X4 (by exact_mod_cast hS) (by positivity) (cut.H_two m4) H0 Xt key hm
  exact P c' hη' XX Xt s1 s2 ht2

end Last
