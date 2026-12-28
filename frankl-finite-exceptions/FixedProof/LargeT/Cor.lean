module

public import FixedProof.LargeT.Balls

@[expose] public section

/-! Consequences of `ball_near`. -/
open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j K : ℕ} {ρ a b w : ℝ}

set_option maxHeartbeats 800000 in
theorem ball_cor (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, |(m:ℝ) - w| ≤ κ * t → |(K:ℝ) - a * w| ≤ κ * t →
    m + 1 ≤ n ∧ K + 1 ≤ d ∧ (0:ℝ) < (ball n d m K).card ∧
    c / 4 * (ball n d m K).card ≤ (layer n d m K).card ∧
    (1 + c / 4) * ((ball n d m K).card : ℝ) ≤ (ball n d m (K+1)).card ∧
    ((ball n d m (K+1)).card : ℝ) ≤ ρ ^ r * (1 + C * κ) * (ball n d m K).card ∧
    ρ * (ball n d (m+1) K).card ≤ (1 + C * κ) * (ball n d m K).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨1, one_pos, Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩⟩
  obtain ⟨C, hC, h⟩ := ball_near r hc
  refine ⟨C + 1 / c * (C + 6 / c), by positivity, ?_⟩
  refine ((h.and (Sm.lin C (show 0 < c / 4 by positivity))).and (Sm.pos.and (Sm.lin (6 / c) (show 0 < c / 2 by positivity)))).imp ?_
  rintro κ ⟨⟨⟨T, h⟩, e1⟩, hκ, e2⟩
  refine ⟨T, fun n t d ρ a b w P ht m K hm hK => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h n t d ρ a b w P ht m K hm hK
  obtain ⟨z1, z2⟩ := P.Z
  have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have hs := ball_step (n := n) (d := d) (show m < n by omega) K
  have hsum := ball_succ n d m K
  have hWG : ((layer n d m K).card : ℝ) ≤ (ball n d m K).card := by exact_mod_cast card_le_card layer_sub
  have hsum : ((ball n d m (K+1)).card : ℝ) = (ball n d m K).card + (layer n d m (K+1)).card := by exact_mod_cast hsum
  have W0 : (0:ℝ) ≤ (layer n d m K).card := Nat.cast_nonneg _
  generalize ((ball n d m K).card : ℝ) = G at *
  generalize ((layer n d m K).card : ℝ) = W at *
  generalize ((layer n d m (K+1)).card : ℝ) = W' at *
  generalize ((ball n d m (K+1)).card : ℝ) = G' at *
  generalize ((ball n d (m+1) K).card : ℝ) = G'' at *
  obtain ⟨w1, w2⟩ := abs_le.mp h4
  obtain ⟨w3, w4⟩ := abs_le.mp h5
  have hid := P.id1.1
  have rhi := P.rhi
  have ρ1 := P.rho1
  have b0 := P.b0; have b1 := P.b1
  generalize hZ : ρ ^ r = Z at *
  have Z0 : 0 < Z := by linarith
  have y1 : 1 / Z ≤ 1 - c / 2 := by
    rw [div_le_iff₀ Z0]; nlinarith
  have cκG : C * κ * G ≤ c / 4 * G := by gcongr
  have K0 : 0 ≤ 1 / c * (C + 6 / c) * κ * G := by positivity
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · have : c / 2 * G ≤ (1 - 1 / Z) * G := by gcongr; linarith
    linarith
  · have : c * G ≤ (Z - 1) * G := by gcongr; linarith
    have : 0 ≤ c * G := by positivity
    rw [hsum]; linarith
  · rw [hsum]
    have k1 : 1 * (C * κ * G) ≤ Z * (C * κ * G) := by gcongr; linarith
    have k2 : 0 ≤ Z * (1 / c * (C + 6 / c) * κ * G) := by positivity
    linarith
  · -- the share of the label `m`
    have hnm : (0:ℝ) < n - m := by have : (m:ℝ) + 1 ≤ n := by exact_mod_cast h1
                                   linarith
    have nmt : c / 2 * t ≤ n - m := by
      have g1 := P.nw; have g2 := P.tn
      have g3 : κ * t ≤ c / 2 * t := by
        gcongr
        refine le_trans ?_ e2
        have : 1 ≤ 6 / c := by rw [le_div_iff₀ hc]; linarith
        nlinarith
      have g4 : c * t ≤ c * n := by gcongr
      linarith [(abs_le.mp hm).2]
    obtain ⟨z, hz⟩ : ∃ z, z = ((d:ℝ) - K) / (n - m) := ⟨_, rfl⟩
    have hz2 : z * (n - m) = d - K := by rw [hz]; field_simp
    have zb : b - 6 / c * κ ≤ z := by
      rw [hz, le_div_iff₀ hnm]
      have wd := P.wd
      obtain ⟨m1, m2⟩ := abs_le.mp hm
      obtain ⟨k1, k2⟩ := abs_le.mp hK
      have : 6 / c * κ * (c / 2 * t) ≤ 6 / c * κ * (n - m) := by gcongr
      have e : 6 / c * κ * (c / 2 * t) = 3 * (κ * t) := by field_simp; ring
      have : |b * (m - w)| ≤ κ * t := by
        rw [abs_mul, abs_of_pos b0]
        have := abs_nonneg ((m:ℝ) - w); nlinarith
      have := (abs_le.mp this).2
      have := (abs_le.mp ‹|b * (m - w)| ≤ κ * t›).1
      linarith
    have hG : G'' = G - z * W := by
      apply mul_right_cancel₀ hnm.ne'
      rw [hs, ← hz2]; ring
    have k1 : (b - 6 / c * κ) * W ≤ z * W := by gcongr
    have k2 : b * ((1 - 1 / Z - C * κ) * G) ≤ b * W := by gcongr; linarith
    have k3 : 6 / c * κ * W ≤ 6 / c * κ * G := by gcongr
    have k4 : b * (C * κ * G) ≤ 1 * (C * κ * G) := by gcongr
    have k5 : G'' ≤ (1 - b + b / Z) * G + (C + 6 / c) * κ * G := by
      have : b * (1 / Z * G) = b / Z * G := by ring
      rw [hG]; linarith
    calc ρ * G'' ≤ ρ * ((1 - b + b / Z) * G + (C + 6 / c) * κ * G) := by gcongr
      _ = ((1 - b + b / Z) * ρ) * G + ρ * ((C + 6 / c) * κ * G) := by ring
      _ ≤ 1 * G + 1 / c * ((C + 6 / c) * κ * G) := by rw [hid]; gcongr
      _ ≤ _ := by
        have : 0 ≤ C * κ * G := by positivity
        linarith

end LargeT
