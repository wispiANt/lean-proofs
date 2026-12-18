module

public import Nikiforov.Corners

public section
namespace Nikiforov.Certificate
open Set

private theorem mix {x a b z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (he : z = (1-x)*a+x*b) : 0 < z := by
  rw [he]
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) ha.le) (mul_pos h hb)

variable {lo hi : Bool} {s q b d c f : ℝ}
set_option maxHeartbeats 2000000

private theorem mix_b (hx : b ∈ Icc (0 : ℝ) 1)
    (h₀ : Good lo hi s q 0 d c f) (h₁ : Good lo hi s q 1 d c f) : Good lo hi s q b d c f := by
  unfold Good at *
  refine mix hx h₀ h₁ ?_
  unfold box margin
  ring

private theorem mix_d (hx : d ∈ Icc (0 : ℝ) 1)
    (h₀ : Good lo hi s q b 0 c f) (h₁ : Good lo hi s q b 1 c f) : Good lo hi s q b d c f := by
  unfold Good at *
  refine mix hx h₀ h₁ ?_
  unfold box margin
  ring

private theorem mix_c (hx : c ∈ Icc (0 : ℝ) 1)
    (h₀ : Good lo hi s q b d 0 f) (h₁ : Good lo hi s q b d 1 f) : Good lo hi s q b d c f := by
  unfold Good at *
  refine mix hx h₀ h₁ ?_
  unfold box margin
  ring

private theorem mix_f (hx : f ∈ Icc (0 : ℝ) 1)
    (h₀ : Good lo hi s q b d c 0) (h₁ : Good lo hi s q b d c 1) : Good lo hi s q b d c f := by
  unfold Good at *
  refine mix hx h₀ h₁ ?_
  unfold box margin
  ring

/-- Positivity on the entire normalized box, for either endpoint slope. -/
theorem box_pos (lo hi : Bool) (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hf : f ∈ Icc (0 : ℝ) 1) :
    Good lo hi s q b d c f := by
  cases lo <;> cases hi <;> apply mix_b hb <;> apply mix_d hd <;>
    apply mix_c hc <;> apply mix_f hf
  · exact corner000000 hs.1 hs.2 hq.1 hq.2
  · exact corner000001 hs.1 hs.2 hq.1 hq.2
  · exact corner000010 hs.1 hs.2 hq.1 hq.2
  · exact corner000011 hs.1 hs.2 hq.1 hq.2
  · exact corner000100 hs.1 hs.2 hq.1 hq.2
  · exact corner000101 hs.1 hs.2 hq.1 hq.2
  · exact corner000110 hs.1 hs.2 hq.1 hq.2
  · exact corner000111 hs.1 hs.2 hq.1 hq.2
  · exact corner001000 hs.1 hs.2 hq.1 hq.2
  · exact corner001001 hs.1 hs.2 hq.1 hq.2
  · exact corner001010 hs.1 hs.2 hq.1 hq.2
  · exact corner001011 hs.1 hs.2 hq.1 hq.2
  · exact corner001100 hs.1 hs.2 hq.1 hq.2
  · exact corner001101 hs.1 hs.2 hq.1 hq.2
  · exact corner001110 hs.1 hs.2 hq.1 hq.2
  · exact corner001111 hs.1 hs.2 hq.1 hq.2
  · exact corner010000 hs.1 hs.2 hq.1 hq.2
  · exact corner010001 hs.1 hs.2 hq.1 hq.2
  · exact corner010010 hs.1 hs.2 hq.1 hq.2
  · exact corner010011 hs.1 hs.2 hq.1 hq.2
  · exact corner010100 hs.1 hs.2 hq.1 hq.2
  · exact corner010101 hs.1 hs.2 hq.1 hq.2
  · exact corner010110 hs.1 hs.2 hq.1 hq.2
  · exact corner010111 hs.1 hs.2 hq.1 hq.2
  · exact corner011000 hs.1 hs.2 hq.1 hq.2
  · exact corner011001 hs.1 hs.2 hq.1 hq.2
  · exact corner011010 hs.1 hs.2 hq.1 hq.2
  · exact corner011011 hs.1 hs.2 hq.1 hq.2
  · exact corner011100 hs.1 hs.2 hq.1 hq.2
  · exact corner011101 hs.1 hs.2 hq.1 hq.2
  · exact corner011110 hs.1 hs.2 hq.1 hq.2
  · exact corner011111 hs.1 hs.2 hq.1 hq.2
  · exact corner100000 hs.1 hs.2 hq.1 hq.2
  · exact corner100001 hs.1 hs.2 hq.1 hq.2
  · exact corner100010 hs.1 hs.2 hq.1 hq.2
  · exact corner100011 hs.1 hs.2 hq.1 hq.2
  · exact corner100100 hs.1 hs.2 hq.1 hq.2
  · exact corner100101 hs.1 hs.2 hq.1 hq.2
  · exact corner100110 hs.1 hs.2 hq.1 hq.2
  · exact corner100111 hs.1 hs.2 hq.1 hq.2
  · exact corner101000 hs.1 hs.2 hq.1 hq.2
  · exact corner101001 hs.1 hs.2 hq.1 hq.2
  · exact corner101010 hs.1 hs.2 hq.1 hq.2
  · exact corner101011 hs.1 hs.2 hq.1 hq.2
  · exact corner101100 hs.1 hs.2 hq.1 hq.2
  · exact corner101101 hs.1 hs.2 hq.1 hq.2
  · exact corner101110 hs.1 hs.2 hq.1 hq.2
  · exact corner101111 hs.1 hs.2 hq.1 hq.2
  · exact corner110000 hs.1 hs.2 hq.1 hq.2
  · exact corner110001 hs.1 hs.2 hq.1 hq.2
  · exact corner110010 hs.1 hs.2 hq.1 hq.2
  · exact corner110011 hs.1 hs.2 hq.1 hq.2
  · exact corner110100 hs.1 hs.2 hq.1 hq.2
  · exact corner110101 hs.1 hs.2 hq.1 hq.2
  · exact corner110110 hs.1 hs.2 hq.1 hq.2
  · exact corner110111 hs.1 hs.2 hq.1 hq.2
  · exact corner111000 hs.1 hs.2 hq.1 hq.2
  · exact corner111001 hs.1 hs.2 hq.1 hq.2
  · exact corner111010 hs.1 hs.2 hq.1 hq.2
  · exact corner111011 hs.1 hs.2 hq.1 hq.2
  · exact corner111100 hs.1 hs.2 hq.1 hq.2
  · exact corner111101 hs.1 hs.2 hq.1 hq.2
  · exact corner111110 hs.1 hs.2 hq.1 hq.2
  · exact corner111111 hs.1 hs.2 hq.1 hq.2

theorem margin_pos (lo hi : Bool)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (1 : ℝ) (3/2)) (hd : d ∈ Icc (0 : ℝ) (1/5))
    (hc : c ∈ Icc (1/2 : ℝ) 1) {h : ℝ} (hh : h ∈ Icc 0 (size hi s ^ 2)) :
    0 < margin b d c h (size hi s) q (slope lo hi (size hi s) q) := by
  obtain ⟨f,hf,he⟩ : ∃ f ∈ Icc (0 : ℝ) 1, h = f * size hi s ^ 2 := by
    rcases (sq_nonneg (size hi s)).eq_or_lt with hz | hz
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; exact le_antisymm (hh.2.trans hz.ge) hh.1⟩
    exact ⟨_, ⟨div_nonneg hh.1 hz.le, (div_le_one hz).mpr hh.2⟩,
      (div_mul_cancel₀ h hz.ne').symm⟩
  have h₀ := box_pos lo hi hs hq
    (show 2*(b-1) ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (show 5*d ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hd.1], by linarith [hd.2]⟩)
    (show 2*c-1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hc.1], by linarith [hc.2]⟩) hf
  dsimp only [Good, box] at h₀
  rw [show 1+2*(b-1)/2 = b by ring, show 5*d/5 = d by ring,
    show (1+(2*c-1))/2 = c by ring, ← he] at h₀
  exact h₀

end Nikiforov.Certificate
