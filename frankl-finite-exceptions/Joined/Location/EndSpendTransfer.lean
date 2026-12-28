module

public import Joined.Location.GeneralClippingBand
public import Joined.Location.OrientedEndSpend

@[expose] public section

namespace Window.Location

open Finset

set_option maxHeartbeats 1200000 in
/-- Transport an end regression from the homogeneous mesh, paying
for the change in ranks on the original mesh before taking a step. -/
theorem end_spend_from_embedded_covariance {l L d B i : ℕ}
    (hd : 0 < d) (hDen : 8*d ≤ l) (hl : l ≤ L) (hB : 0 < B) (hBl : B < l)
    (hi : 2*i ≤ B) (hdi : d ≤ l-i) (σ : Bool) (f : Test l) (hf : ShiftedTest (d := d) f) :
    let p := (d:ℝ)/l
    let s := p*B
    let s₀ := (d:ℝ)/L*B
    let F := if σ then rightEndTest (L := l) i d (show d ≤ l by omega) f else leftEndTest (initialSegment l B) (l-i) d f
    1 ≤ s →
    4*(i*p)/s^(1/3:ℝ)+8*(i*p)^2/s ≤ 1/2 →
    (i:ℝ)/(2*B)*(|endCountCovariance d B σ (deletionTest (L := L) d f)|-
       (s-s₀)-3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ))) ≤
      expectation (slice l d) F-expectation (slice l d) f := by
  intro p s s₀ F hs he
  obtain ⟨lo,k,hk,hBand,hCentral,hTail⟩ := clipping_band_general hd hDen hB hi hs he
  let b := if σ then l-B else B
  have hb : 0 < b := by cases σ <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hbl : b < l := by cases σ <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hWidth' : (if σ then l-b else b) = B := by
    cases σ
    · rfl
    · exact Nat.sub_sub_self hBl.le
  have hActual := oriented_end_spend (lo := lo) (hi := k) hd (by omega : d < l) hb hbl hdi
    (by omega : 4*d ≤ l) σ f hf
  dsimp only at hActual
  rw [hWidth'] at hActual
  specialize hActual hs hi hk hBand hCentral hTail
  have hRaw := end_count_covariance_embedding (show d ≤ l by omega) hl hBl.le σ f hf.1
  let a := endCountCovariance d B σ f
  let b₀ := endCountCovariance d B σ (deletionTest (L := L) d f)
  have hRaw' : |b₀|-(s-s₀) ≤ |a| := by
    have hTri := abs_sub_le b₀ a 0
    change |a-b₀| ≤ s-s₀ at hRaw
    rw [sub_zero,sub_zero,abs_sub_comm b₀ a] at hTri
    linarith only [hTri,hRaw]
  have hPay := (mul_le_mul_of_nonneg_left
    (show |b₀|-(s-s₀)-3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) ≤
       |a|-3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) from sub_le_sub_right hRaw' _)
    (show 0 ≤ (i:ℝ)/(2*B) by positivity)).trans hActual
  cases σ
  · simpa only [F,b,Bool.false_eq_true,ite_false] using hPay
  · simpa only [F,ite_true] using hPay

end Window.Location
