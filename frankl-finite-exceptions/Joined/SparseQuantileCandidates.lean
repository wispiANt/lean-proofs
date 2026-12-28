module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Joined.SparseQuantileShift

@[expose] public section

/-! Lattice bracketing after the moderate tail comparison. -/

noncomputable section

namespace Diffuse

set_option maxHeartbeats 550000 in
/-- Two rounded count thresholds bracket the quantile at a given
Gaussian input once each threshold satisfies the shifted tail bounds. -/
theorem split_rounded_quantile (y h : ℕ) (μ σ u z K b : ℝ)
    (hμ : (h : ℝ)/3 ≤ μ ∧ μ ≤ (h : ℝ)/2) (hσ : u/5 ≤ σ ∧ σ ≤ u)
    (hu : 100*K ≤ u ∧ u^2 = h) (hK : 1 ≤ K)
    (hb : 0 < b ∧ b ≤ 1/(100*K) ∧ b ≤ 1/100 ∧ 1 ≤ b*u)
    (hz : |z| ≤ b*u)
    (hbracket : ∀ k ≤ h,
      let x := ((k : ℝ)-μ)/σ
      let t := K*(1+x^2)/u
      |x| ≤ 3*b*u → (z < x-t → y ≤ k) ∧ (x+t < z → k ≤ y)) :
    |(y : ℝ)-μ-σ*z| ≤ (16*K+1)*(1+z^2) := by
  let q := 16*K*(1+z^2)/u
  let δ := 1/σ
  let v := |z|
  have hK₀ : 0 < K := by linarith
  have hu₀ : 0 < u := by linarith [hu.1]
  have hσ₀ : 0 < σ := by linarith [hσ.1]
  have hδ : 0 < δ := by positivity
  have hv : 0 ≤ v := abs_nonneg z
  have hv₂ : v^2 = z^2 := sq_abs z
  have hz' : v ≤ b*u := hz
  have hqu : q+δ ≤ (1+v)/4 := by
    have hδu : δ ≤ 5/u := (div_le_div_iff₀ hσ₀ hu₀).mpr (by linarith [hσ.1])
    have hKb : K*b ≤ 1/100 := by
      have h := (le_div_iff₀ (show 0 < 100*K by positivity)).mp hb.2.1
      nlinarith only [h]
    have hKv : K*v ≤ u/100 := by
      nlinarith only [mul_le_mul_of_nonneg_left hz' hK₀.le,mul_le_mul_of_nonneg_right hKb hu₀.le]
    have hKv₂ := mul_le_mul_of_nonneg_right hKv hv
    dsimp [q]
    refine (add_le_add le_rfl hδu).trans ?_
    rw [← add_div,div_le_iff₀ hu₀,← hv₂]
    nlinarith only [hKv₂,hu.1,hK]
  have hspan : |z|+q+δ ≤ 3*b*u := by
    linarith only [hqu,hz',hb.2.2.2]
  have hbound : σ*(3*b*u) ≤ (h : ℝ)/25 := by
    have h₁ := mul_le_mul_of_nonneg_right hσ.2 (show 0 ≤ 3*b*u by exact mul_nonneg (mul_nonneg (by norm_num) hb.1.le) hu₀.le)
    have h₂ := mul_le_mul_of_nonneg_right hb.2.2.1 (sq_nonneg u)
    nlinarith only [h₁,h₂,hu.2,Nat.cast_nonneg (α := ℝ) h]
  have hcont₁ : μ+σ*(z-q) ≥ 0 := by
    have h₁ : -σ*(3*b*u) ≤ σ*(z-q) := by
      have hh : -(3*b*u) ≤ z-q := by linarith only [hspan,neg_abs_le z,hδ.le]
      simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left hh hσ₀.le
    linarith only [h₁,hμ.1,hbound,Nat.cast_nonneg (α := ℝ) h]
  have hcont₂ : μ+σ*(z+q)+1 ≤ h := by
    have h₁ : σ*(z+q)+1 ≤ σ*(3*b*u) := by
      have h₁ : z+q+δ ≤ 3*b*u := by linarith only [hspan,le_abs_self z]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hσ₀.le
      have he : σ*δ = 1 := by dsimp [δ]; field_simp [hσ₀.ne']
      nlinarith only [h₂,he]
    linarith only [h₁,hμ.2,hbound,Nat.cast_nonneg (α := ℝ) h]
  let lo := ⌊μ+σ*(z-q)⌋₊
  let hi := ⌈μ+σ*(z+q)⌉₊
  have hq : 0 ≤ q := by positivity
  have hcontM : μ+σ*(z-q) ≤ μ+σ*(z+q) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hσ₀.le)
  have hhi₀ : 0 ≤ μ+σ*(z+q) := hcont₁.trans hcontM
  have hlo₁ : (lo : ℝ) ≤ μ+σ*(z-q) := Nat.floor_le hcont₁
  have hlo₂ : μ+σ*(z-q) < (lo : ℝ)+1 := Nat.lt_floor_add_one _
  have hhi₁ : μ+σ*(z+q) ≤ (hi : ℝ) := Nat.le_ceil _
  have hhi₂ : (hi : ℝ) < μ+σ*(z+q)+1 := Nat.ceil_lt_add_one hhi₀
  have hlo : lo ≤ h := by
    have hR : (lo : ℝ) ≤ (h : ℝ) := hlo₁.trans (hcontM.trans (by linarith only [hcont₂]))
    exact_mod_cast hR
  have hhi : hi ≤ h := by exact_mod_cast (hhi₂.le.trans hcont₂)
  let x₀ := ((lo : ℝ)-μ)/σ
  let x₁ := ((hi : ℝ)-μ)/σ
  have hsδ : σ*δ = 1 := by dsimp [δ]; field_simp [hσ₀.ne']
  have hx₀ : z-q-δ ≤ x₀ ∧ x₀ ≤ z-q := by
    refine ⟨(le_div_iff₀ hσ₀).mpr ?_,(div_le_iff₀ hσ₀).mpr ?_⟩
    · nlinarith only [hlo₂,hsδ]
    · linarith only [hlo₁]
  have hx₁ : z+q ≤ x₁ ∧ x₁ ≤ z+q+δ := by
    refine ⟨(le_div_iff₀ hσ₀).mpr ?_,(div_le_iff₀ hσ₀).mpr ?_⟩
    · linarith only [hhi₁]
    · nlinarith only [hhi₂,hsδ]
  have hxbound (x : ℝ) (hx : z-q-δ ≤ x ∧ x ≤ z+q+δ) : |x| ≤ v+q+δ :=
    abs_le.mpr ⟨by linarith only [hx.1,neg_abs_le z],by linarith only [hx.2,le_abs_self z]⟩
  have hxt (x : ℝ) (hx : |x| ≤ v+q+δ) : K*(1+x^2)/u < q := by
    have hxx : |x| ≤ 2*v+1 := by linarith only [hx,hqu,hv]
    have hsq := pow_le_pow_left₀ (abs_nonneg x) hxx 2
    rw [sq_abs] at hsq
    have hbnd : 1+x^2 < 16*(1+z^2) := by
      nlinarith only [hsq,hv₂,sq_nonneg (v-1),sq_nonneg z]
    apply (div_lt_div_iff_of_pos_right hu₀).mpr
    nlinarith only [mul_lt_mul_of_pos_left hbnd hK₀]
  have ha₀ := hxbound x₀ ⟨hx₀.1,by linarith only [hx₀.2,hq,hδ.le]⟩
  have ha₁ := hxbound x₁ ⟨by linarith only [hx₁.1,hq,hδ.le],hx₁.2⟩
  have hy₀ := (hbracket lo hlo (ha₀.trans hspan)).2 (show x₀+K*(1+x₀^2)/u < z by
    linarith only [hx₀.2,hxt x₀ ha₀])
  have hy₁ := (hbracket hi hhi (ha₁.trans hspan)).1 (show z < x₁-K*(1+x₁^2)/u by
    linarith only [hx₁.1,hxt x₁ ha₁])
  have hyl : (lo : ℝ) ≤ y := by exact_mod_cast hy₀
  have hyh : (y : ℝ) ≤ hi := by exact_mod_cast hy₁
  have hσq : σ*q ≤ 16*K*(1+z^2) := by
    dsimp [q]
    rw [mul_div_assoc',div_le_iff₀ hu₀]
    simpa only [mul_comm (16*K*(1+z^2)) u] using
      mul_le_mul_of_nonneg_right hσ.2 (show 0 ≤ 16*K*(1+z^2) by positivity)
  exact abs_le.mpr ⟨by nlinarith only [hyl,hlo₂,hσq,sq_nonneg z],
    by nlinarith only [hyh,hhi₂,hσq,sq_nonneg z]⟩

end Diffuse
