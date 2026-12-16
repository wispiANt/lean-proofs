module

public import EK.Finite

@[expose] public section


namespace EK.Finite
variable {k : ℕ}

theorem slope_data (hk : 4 ≤ k) :
    2 * alpha k * H k ≤ xi k ∧ A k + E k*(1-4*A k)/6 = lam k*Cstar k ∧
    3*alpha k - 2*E k*alpha k = -1 := by
  have h : (4 : ℚ) ≤ k := by exact_mod_cast hk
  generalize (k : ℚ) = x at *
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le h
  unfold alpha H xi A E Cstar lam n
  simp only [show (4 : ℚ) + u - 2 = 2 + u by ring]
  refine ⟨?_,?_,?_⟩
  · field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  · field_simp
    ring
  · field_simp
    ring

theorem slope_iff {p j z : ℚ} (hj : 1 ≤ j) :
    z ≤ slope k p j ↔ (3*j-1)*z ≤ 3*j*beta k (height k) - 3*alpha k*p := by
  have h : 0 < j := by linarith
  have hd : 0 < 1-1/(3*j) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  unfold slope
  rw [le_div_iff₀ hd]
  field_simp

theorem large_slopes (hk : 64 ≤ k) : 276/100 ≤ s₀ k ∧ 345/100 ≤ s₁ k := by
  have h : (64 : ℚ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ lam k := by
    unfold lam
    exact (one_le_div (by linarith : 0 < (k:ℚ)-2)).mpr (by linarith)
  unfold s₀ s₁ F
  simp only [le_min_iff, slope_iff le_rfl, slope_iff hl, height, ite_eq_right (show ¬k ≤ 8 by omega)]
  generalize (k : ℚ) = x at *
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le h
  unfold beta H alpha gamma E lam
  simp only [show (64 : ℚ) + u - 2 = 62 + u by ring]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

theorem unit_slopes (hk : 4 ≤ k) : 1 ≤ s₀ k ∧ 1 ≤ s₁ k := by
  by_cases hz : k ≤ 63
  · obtain ⟨_,_,_,_,_,_,_,_,_,h₀,h₁,_⟩ := checks k hk hz
    have h : 1 ≤ delta k 0 := by unfold delta; split_ifs <;> norm_num
    exact ⟨h.trans h₀, h.trans (h₀.trans h₁)⟩
  obtain ⟨h₀,h₁⟩ := large_slopes (by omega : 64 ≤ k)
  constructor <;> linarith

end EK.Finite
