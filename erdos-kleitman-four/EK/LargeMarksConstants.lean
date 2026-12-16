module

public import EK.MixedScalar
public import EK.FiniteMarkData

@[expose] public section


/-! The two mixed operators on the ground set with both marks removed.
The slope 2.76 permits the uniform bound 3/8 for the density ratio. -/
namespace EK.Marks.Large
open EK.Finite.Mark

def params64 : Params :=
  let u := S/1000
  ⟨750*u,515*u,375*u,1113*u,1117*u,50*u,53*u⟩

set_option maxHeartbeats 1500000 in
theorem passed : run params64 = true := by decide +kernel

open MixedScalar
private theorem broad {N L l a b c D E : ℝ}
    (hl : 0 ≤ l) (hL : l ≤ L) (hp : 1 ≤ L) (hN : 2*L < N)
    (h₁ : q N L ≤ a)
    (h₂ : b ≤ (L-1)/(N-L-1)) (h₃ : (L-1)/(N-L-1) ≤ c)
    (hc : c ≤ 1)
    (hD : a*(1-b)/2 ≤ D) (hE : (a*(1+c)/2)^2 ≤ E) :
    shift N L ≤ D ∧ bound N l L^2 ≤ E := by
  have hq : 0 ≤ q N L := div_nonneg (by linarith) (by linarith)
  have hR : 0 ≤ (L-1)/(N-L-1) := div_nonneg (by linarith) (by linarith)
  have ha := hq.trans h₁
  have htop := h₃.trans hc
  constructor
  · unfold shift q₂
    apply le_trans _ hD
    linarith only [mul_le_mul h₁ (sub_le_sub_left h₂ 1) (sub_nonneg.mpr htop) ha]
  have hpos : 0 ≤ radius N L := by unfold radius q₂; positivity
  have hrad : radius N L ≤ a*(1+c)/2 := by
    unfold radius q₂
    linarith only [mul_le_mul h₁ (add_le_add_right h₃ 1) (by positivity) ha]
  have hrat : l*(N-L)/(L*(N-l)) ≤ 1 := by
    apply (div_le_one (mul_pos (by linarith) (by linarith))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ N by linarith)]
  have h0 : 0 ≤ l*(N-L)/(L*(N-l)) :=
    div_nonneg (mul_nonneg hl (by linarith)) (mul_nonneg (by linarith) (by linarith))
  rw [bound,mul_pow,Real.sq_sqrt h0]
  exact (mul_le_of_le_one_right (sq_nonneg _) hrat).trans
    ((pow_le_pow_left₀ hpos hrad 2).trans hE)

theorem lower {k : ℝ} (hk : 64 ≤ k) :
    shift (4*k-1) k ≤ 113/1000 ∧ bound (4*k-1) (k-1) k ^ 2 ≤ 50/1000 := by
  apply broad (a:=3351/10000) (b:=33/100) (c:=1/3) (by linarith) (by linarith)
    (by linarith) (by linarith)
  · exact (div_le_iff₀ (by linarith : 0 < 4*k-1-k)).mpr (by linarith)
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  all_goals norm_num

theorem upper {k : ℝ} (hk : 64 ≤ k) :
    shift (4*k-1) (k+1) ≤ 117/1000 ∧ bound (4*k-1) k (k+1) ^ 2 ≤ 53/1000 := by
  apply broad (a:=343/1000) (b:=1/3) (c:=339/1000) (by linarith) (by linarith)
    (by linarith) (by linarith)
  · exact (div_le_iff₀ (by linarith : 0 < 4*k-1-(k+1))).mpr (by linarith)
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  all_goals norm_num

end EK.Marks.Large
