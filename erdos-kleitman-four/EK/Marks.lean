module

public import EK.MarksCount

@[expose] public section


/-! The two-mark test on the k-layer. Inequality (7) follows from NoFour
and does not require shifting. Only the later interpretation of x as the
difference between the two marked coefficients uses their order. -/
open Finset EMC EMC.Marked EK.Finite EK.Finite.Mark
noncomputable section
namespace EK.Marks
variable {k : ℕ} {F : Family k} {i j : Point k}

def capP (F : Family k) := (4*(k:ℝ)/(3*k+1))*(1-density F k)

theorem outside_le_one (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    outside F i j ≤ 1 := by
  have hn : (layer k (ground i j)).Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [ground_card hij]; omega
  refine le_trans ?_ (avg_const hn 1).le
  apply avg_mono
  intro X _
  unfold ind
  split <;> norm_num

set_option maxHeartbeats 900000 in
theorem densities_of_bounds (hk : 4 ≤ k) (hf : NoFour F) (hij : i ≠ j)
    {D : ℝ} {t : Params}
    (hbds :
    let N := 4*k-1
    1+MixedScalar.shift N k ≤ val t.A ∧
    MixedScalar.bound N (↑(k-1 : ℕ)) k ^ 2 ≤ val t.B2 ∧
    1+MixedScalar.shift N (↑(k+1 : ℕ)) ≤ val t.C ∧
    MixedScalar.bound N k (↑(k+1 : ℕ)) ^ 2 ≤ val t.D2 ∧
    (4*(k:ℝ)/(3*k+1))*P k ≤ val t.p ∧
    P k*(3*k+1)/(3*k-1) ≤ val t.z*D*P k ∧
    0 < D ∧ 0 < P k)
    (ha : (A k:ℝ) + D*density (univ \ F) (k+1) ≤ density F k)
    (ho : 0 < outside F i j) :
    ∃ L u, Densities t L u (outside F i j) (high F i j)
      (capP F) (r F i j) (x F i j) := by
  let b := density (univ \ F) (k+1)
  let θ := D*b/P k
  let L := 2/3*r F i j + θ
  let u := θ/L
  obtain ⟨a,b',c,d,hp,hz',hD,hP⟩ := hbds
  have hb : 0 ≤ b := density_nonneg _ _
  have hr : 0 ≤ r F i j := avg_nonneg' _ (r_nn F i j)
  have ht : 0 ≤ θ := div_nonneg (mul_nonneg hD.le hb) hP.le
  have he : θ*P k = D*b := div_mul_cancel₀ _ hP.ne'
  have htL : θ ≤ L := le_add_of_nonneg_left (by positivity)
  have hL := ht.trans htL
  have hL' : L ≤ outside F i j := by
    apply le_of_mul_le_mul_right _ hP
    change (A k:ℝ) + D*b ≤ _ at ha
    unfold L
    linarith only [count hk F hij,ha,he]
  have hu : 0 ≤ u := div_nonneg ht hL
  have hu' : u ≤ 1 := by
    rcases hL.eq_or_lt with hl|hl
    · simp [u,← hl]
    exact (div_le_one hl).mpr htL
  have huθ : L*u = θ := by
    rcases hL.eq_or_lt with hl|hl
    · have : θ = 0 := by linarith only [ht,htL,hl]
      rw [← hl,zero_mul,this]
    exact mul_div_cancel₀ _ hl.ne'
  have hh : 0 ≤ high F i j := avg_nonneg' _ (ind_nn _)
  have hhigh : high F i j ≤ val t.z * L*u := by
    rw [mul_assoc,huθ]
    have h3 : 0 < 3*(k:ℝ)-1 := by
      have : (4:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hzt : P k*(3*k+1)/(3*k-1) ≤ val t.z*D*P k := hz'
    have hzt' := (div_le_iff₀ h3).mp hzt
    have hhi : high F i j * P k * (3*k-1) ≤ b * (3*k+1) := count_high hk F hij
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hP hP) h3)
    linarith only [mul_le_mul_of_nonneg_right hhi hP.le,mul_le_mul_of_nonneg_right hzt' hb,
      congrArg (fun q => val t.z*(3*k-1)*P k*q) he]
  have hcap : capP F ≤ val t.p * (1-L*u) := by
    rw [huθ]
    have hl1 := htL.trans (hL'.trans (outside_le_one hk F hij))
    change (A k:ℝ) + D*b ≤ _ at ha
    have hh' : 1-density F k ≤ P k * (1-θ) := by
      rw [mul_sub,mul_one,mul_comm (P k) θ,he]
      unfold P
      linarith only [ha]
    unfold capP
    exact (mul_le_mul_of_nonneg_left hh' (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hl1))
  obtain ⟨hx,hxr⟩ := x_bounds F i j
  refine ⟨L,u,ho,hL,hL',hu,hu',?_,hh,hhigh,hcap,hx,hxr,?_,spectral hk hf hij a b' c d ho⟩
  · rw [mul_assoc,mul_sub,mul_one,huθ]
    unfold L
    ring
  · rw [← r_var hk hij]
    exact EMC.Spec.nonneg _ _

set_option maxHeartbeats 900000 in
theorem densities (hk : 4 ≤ k) (hz : k ≤ 63) (hf : NoFour F) (hij : i ≠ j)
    (y : Rat)
    (ha : (A k:ℝ) + (delta k y:ℝ)*density (univ \ F) (k+1) ≤ density F k)
    (ho : 0 < outside F i j) :
    ∃ L u, Densities (params k y) L u (outside F i j) (high F i j)
      (capP F) (r F i j) (x F i j) := by
  exact densities_of_bounds hk hf hij (coeffs k hk hz y) ha ho

theorem marked (hk : 4 ≤ k) (hz : k ≤ 63) (hf : NoFour F) (hij : i ≠ j)
    (y : Rat)
    (ha : (A k:ℝ) + (delta k y:ℝ)*density (univ \ F) (k+1) ≤ density F k)
    (ho : 0 < outside F i j) :
    capP F - r F i j + 3/5*x F i j ≤ (g k y:ℝ) := by
  obtain ⟨_,_,h⟩ := densities hk hz hf hij y ha ho
  exact marked_bound k hk hz y h

end EK.Marks
