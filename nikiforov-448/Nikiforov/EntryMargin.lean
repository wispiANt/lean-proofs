module

public import Nikiforov.Interpolation
public import Nikiforov.Certificate

public section
open Set Nikiforov.Certificate
namespace Nikiforov.Completion
variable {q x y b N C : ℝ}

private theorem chooseSlope (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y)
    (hxy : x+y ≤ 17/10) (w : ℝ) :
    ∃ (lo hi : Bool) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ size hi s = (x+y)/2 ∧
      w*Certificate.slope lo hi ((x+y)/2) q ≤ w*U q x y := by
  obtain ⟨hi,s,hs,he,hmin⟩ : ∃ (hi : Bool) (s : ℝ), s ∈ Icc (0:ℝ) 1 ∧
      size hi s = (x+y)/2 ∧ Certificate.slope true hi ((x+y)/2) q ≤ U q x y := by
    rcases le_total (x+y) 1 with h|h
    · refine ⟨false,x+y,⟨by positivity,h⟩,by simp [size],?_⟩
      simp only [Certificate.slope, Bool.false_eq_true, ↓reduceIte]
      linarith [(Real.self_le_rpow_of_le_one (add_pos hx hy).le h hu.le).trans (U_min hq hu hx hy)]
    refine ⟨true,(x+y-1)*10/7,⟨by linarith,by linarith⟩,by simp [size]; ring,?_⟩
    simp only [Certificate.slope, ↓reduceIte]
    linarith [U_large hq hu hx hy h (by linarith)]
  rcases le_total 0 w with hw|hw
  · exact ⟨true,hi,s,hs,he,mul_le_mul_of_nonneg_left hmin hw⟩
  exact ⟨false,hi,s,hs,he,mul_le_mul_of_nonpos_left (U_max hq hu hx hy) hw⟩

private theorem chooseC (h₁ : N-C ≤ C-b) (h₂ : C ≤ N) :
    ∃ c ∈ Icc (1/2:ℝ) 1, C = b+(N-b)*c := by
  rcases (show b ≤ N by linarith).eq_or_lt with h|h
  · exact ⟨1,⟨by norm_num,le_rfl⟩,by linarith⟩
  have hd := sub_pos.mpr h
  exact ⟨(C-b)/(N-b),⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_one hd).mpr (by linarith)⟩,
    by rw [mul_div_cancel₀ _ hd.ne']; ring⟩

set_option maxHeartbeats 2000000 in
theorem entry_margin (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y)
    (hb : b ∈ Icc (1:ℝ) (3/2)) (hxy : x+y ≤ N) (hd : N ≤ b+1/5)
    (h₁ : N-C ≤ C-b) (h₂ : C ≤ N) (M F : ℝ)
    (hm : M ≤ C-(x+y)*(N-(x+y))-x*y)
    (hf : (1+x)*(1+y)*F ≥ C+((1+x)*(1+y)-C)*U q x y-C*V q x y-
      (1+x)*(1+y)*(q*(N-C)+(1-q)*(C-b))) :
    (61/100+q/10)*(1-q/2+q/(2:ℝ)*M) < F := by
  obtain ⟨lo,hi,s,hs,he,hsl⟩ := chooseSlope hq hu hx hy (by linarith [hb.2]) ((1+x)*(1+y)-C)
  obtain ⟨c,hc,hc'⟩ := chooseC h₁ h₂
  have h := margin_pos lo hi hs ⟨hq.le,hu.le⟩ hb
    (show N-b ∈ Icc (0:ℝ) (1/5) from ⟨by linarith,by linarith⟩) hc
    (show x*y ∈ Icc 0 (size hi s ^ 2) from
      ⟨by positivity,by rw [he]; nlinarith [sq_nonneg (x-y)]⟩)
  rw [he] at h
  dsimp only [margin] at h
  rw [← hc',show b+(N-b) = N by ring, show (1-q)*(N-b)*c = (1-q)*(C-b) by rw [mul_assoc, show (N-b)*c = C-b by linarith]] at h
  have hh : 0 ≤ C := by linarith [hb.1]
  have hw : 0 < (1+x)*(1+y) := by positivity
  have hk : 0 < 61/100+q/10 := by positivity
  apply lt_of_mul_lt_mul_left _ hw.le
  have hv := mul_le_mul_of_nonneg_left (V_max hq hu hx hy) hh
  have hm' := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (61/100+q/10)*((1+x)*(1+y))*q/2 by positivity)
  have hex : 0 ≤ (61/100+q/10)*q*(x*y)^2/2 := by positivity
  have hl : q*(N-b)*(1-c) = q*(N-C) := by
    linarith only [congrArg (q * ·) hc']
  rw [hl] at h
  linarith only [h,hsl,hv,hf,hm',hex]

end Nikiforov.Completion
