module

public import FixedProof.Step.Core

@[expose] public section

/-! The bound for `S` at the first width, from the closeness of the family to the block (last part of Proposition 37). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r : ℕ}

/-- `S H ≤ C (ω + H)`, if the family differs from the block by the proportion `ω` -/
theorem transition_bound (hr : 3 ≤ r) {δ₀ : ℝ} (δ0 : 0 < δ₀) : ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η ω : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → 0 ≤ ω →
      ((symmDiff F (block n d m K)).card : ℝ) ≤ ω * (block n d m K).card → transition r m d K F δ₀ * HH h m ≤ C * (ω + HH h m) := by
  obtain ⟨η₁, h1, T⟩ := Cut.trans_spec hr δ0 one_pos le_rfl
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ Real.exp_pos _
  refine ⟨12 * E / δ₀ + 1, min η₁ (1 / (1000000 * r)), by positivity, by positivity, fun {n t u d m K h η ω F} c hη hω hcl => ?_⟩
  obtain ⟨S1, _, SH, low⟩ := T c (hη.trans (min_le_left _ _))
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  rw [← hS] at S1 SH low ⊢
  have hs : 1000000 * r * η ≤ 1 := by
    have := hη.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have H0 := c.HH0; have W0 := c.W0; have mn := c.mn; have hKd := c.hKd
  have ch : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by have := c.hdm; omega)
  have up : upper m d K F 0 ≤ ω * below n d m K := by
    rw [upper_eq c.sized c.hdm c.hd0, below_count mn hKd, ← mul_div_assoc]
    gcongr
    refine le_trans ?_ hcl
    exact_mod_cast card_le_card fun X hX => by
      rw [mem_filter] at hX
      rw [mem_symmDiff]; left
      refine ⟨hX.1, fun h => ?_⟩
      simp only [block, ball, mem_filter] at h
      omega
  have lo : ((S - 1 : ℕ) : ℝ) * (E⁻¹ * weight n d m K * δ₀) ≤ upper m d K F 0 := by
    have key : ∀ j ∈ range (S - 1), E⁻¹ * weight n d m K ≤ weight n d m (K + (j + 1)) ∧ δ₀ ≤ acc m d F (K + (j + 1)) := fun j hj => by
      have hj := mem_range.mp hj
      constructor
      · have g := (c.weight_near le_rfl (by linarith [show 0 ≤ r * η by have := c.η0; positivity]) (j := j + 1) (by
          refine le_trans ?_ SH; gcongr; omega) (.inl rfl)).1
        rw [hE, ← Real.exp_neg]; simpa using g
      · refine (low (S - 1) (by omega) (by omega)).le.trans (c.acc_anti ?_)
        have : S - 1 ≤ (r - 1) * (S - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have p0 : 0 < E⁻¹ * weight n d m K := by positivity
    unfold upper
    calc _ = ∑ j ∈ range (S - 1), E⁻¹ * weight n d m K * δ₀ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range (S - 1), weight n d m (K + (j + 1)) * acc m d F (K + (j + 1)) := sum_le_sum fun j hj =>
          mul_le_mul (key j hj).1 (key j hj).2 δ0.le (p0.le.trans (key j hj).1)
      _ = ∑ a ∈ (range (S - 1)).image (fun j => K + (j + 1)), weight n d m a * acc m d F a := by rw [sum_image (fun a _ b _ h => by omega)]
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => mul_nonneg (weight_nonneg _ _ _ _) (acc_nonneg F _)
          obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
          have g := p0.trans_le (key j hj).1
          simp only [mem_filter, mem_range]
          refine ⟨?_, by omega⟩
          by_contra hc
          rw [weight, ite_eq_right (by omega)] at g; exact lt_irrefl _ g
  have b := c.below_le hs
  have hS1 : ((S - 1 : ℕ) : ℝ) = S - 1 := by rw [Nat.cast_sub S1]; simp
  rw [hS1] at lo
  have fin : ((S : ℝ) - 1) * HH h m ≤ 12 * E / δ₀ * ω := by
    have h2 := lo.trans (up.trans (mul_le_mul_of_nonneg_left b hω))
    have h3 : ((S : ℝ) - 1) * HH h m * (E⁻¹ * δ₀ * (weight n d m K / HH h m)) ≤ 12 * E / δ₀ * ω * (E⁻¹ * δ₀ * (weight n d m K / HH h m)) := by
      calc _ = ((S : ℝ) - 1) * (E⁻¹ * weight n d m K * δ₀) := by field_simp
        _ ≤ _ := h2
        _ = _ := by field_simp
    exact le_of_mul_le_mul_right h3 (by positivity)
  have : 0 ≤ 12 * E / δ₀ * HH h m := by positivity
  linarith

end Last
