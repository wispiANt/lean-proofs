module

public import Joined.Recover.WidthGeometry

@[expose] public section

namespace Window.Recover

private theorem local_reciprocal_close {x y ρ : ℝ}
    (hy : 0 < y) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/12)
    (h : |x-y| ≤ 3*ρ*y) : 0 < x ∧ |y/x-1| ≤ 4*ρ := by
  have hlo : (1-3*ρ)*y ≤ x := by linarith only [(abs_le.mp h).1]
  have hlo' : 3*y/4 ≤ x := by
    have h := mul_le_mul_of_nonneg_right hρ' hy.le
    nlinarith only [h,hlo]
  have hx : 0 < x := by linarith
  refine ⟨hx,?_⟩
  rw [show y/x-1 = (y-x)/x by field_simp [hx.ne'],abs_div,abs_of_pos hx,
    abs_sub_comm,div_le_iff₀ hx]
  have hh := mul_le_mul_of_nonneg_left hlo' (show 0 ≤ 4*ρ by positivity)
  nlinarith only [h,hh]

set_option maxHeartbeats 900000 in
/-- Uniform local-width geometry behind (10.2), (10.4), and the sampling
rates in Lemma 10.3. -/
theorem local_width_geometry (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) (J : ℕ) (hJ : J ≤ a.d) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/12)
    (h : |(width a J : ℝ)-a.w| ≤ 3*ρ*a.w) :
    let b := Split.pure a J
    0 < b.m ∧ b.m < a.n ∧
      |b.α/a.ϑ-1| ≤ 4*ρ ∧ |b.β/a.ϑ-1| ≤ 4*ρ ∧
      |(J : ℝ)/a.W-1| ≤ 3*ρ+a.ϑ ∧ (1-3*ρ)*a.W ≤ b.g := by
  dsimp only
  let b := Split.pure a J
  let m : ℝ := b.m
  let w := a.w
  let n : ℝ := a.n
  let α := b.α
  let β := b.β
  let v := a.ϑ
  let lam := a.lam
  obtain ⟨hn,ht,hu',hv,hw,hvN,hwN⟩ := width_center_identities a ha hu hd
  change 0 < v at hv
  change w=(a.t : ℝ)/v at hw
  change v*(n-w)=(a.t : ℝ)+a.u at hvN
  change w ≤ n/2 at hwN
  change |m-w| ≤ 3*ρ*w at h
  have hwp : 0 < w := by rw [hw]; positivity
  have hN : 0 < n-w := by change 0 < n at hn; linarith
  obtain ⟨hm,hαb⟩ := local_reciprocal_close hwp hρ hρ' h
  have hcomp : |(n-m)-(n-w)| ≤ 3*ρ*(n-w) := by
    rw [show n-m-(n-w) = -(m-w) by ring,abs_neg]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hwN]) (by positivity))
  obtain ⟨hNm,hβb⟩ := local_reciprocal_close hN hρ hρ' hcomp
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := ha.1; omega : 0 < a.r)
  have hm' : 0 < b.m := by dsimp [m] at hm; exact_mod_cast hm
  have hmN : b.m < a.n := by dsimp [m,n] at hNm; exact_mod_cast (show (b.m : ℝ) < a.n by linarith)
  have hmEq : m = (a.t : ℝ)+(a.r : ℝ)*J := by simp [m,b,Split.pure,width]
  have hα : α=(a.t : ℝ)/m := by
    unfold α Split.α Split.a
    change 1-(a.r : ℝ)*(J/m) = _
    field_simp [hm.ne']
    linarith only [hmEq]
  have hβ : β=((a.t : ℝ)+a.u)/(n-m) := by
    unfold β Split.β Split.e Split.g Split.N
    rw [show b.K=J by rfl,Nat.cast_sub hJ,Nat.cast_sub hmN.le]
    change (a.r : ℝ)*(((a.d : ℝ)-J)/(n-m))-1 = _
    field_simp [hNm.ne']
    unfold Parameters.u
    push_cast
    dsimp [n] at *
    linarith only [hmEq]
  have hwv : v*w=(a.t : ℝ) := by rw [hw,mul_div_cancel₀ _ hv.ne']
  have hαe : α/v=w/m := by rw [hα, ← hwv]; field_simp [hv.ne',hm.ne']
  have hβe : β/v=(n-w)/(n-m) := by rw [hβ, ← hvN]; field_simp [hv.ne',hNm.ne']
  have hW : 0 < a.W := by dsimp [Parameters.W,Parameters.lam]; positivity
  have hAl : (J : ℝ)/a.W-1 = (m-w)/w-v := by
    have hw' : w=(a.r : ℝ)*a.W := rfl
    have hW' : v*a.W=lam := mul_div_cancel₀ _ hv.ne'
    rw [hw']
    field_simp [hr.ne',hW.ne']
    dsimp [lam,Parameters.lam] at hW'
    have := congrArg (fun x : ℝ => (a.r : ℝ)*x) hW'
    rw [mul_div_cancel₀ _ hr.ne'] at this
    linarith only [hmEq,this]
  have hAl' : |(J : ℝ)/a.W-1| ≤ 3*ρ+v := by
    rw [hAl]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hwp,abs_of_pos hv]
    exact add_le_add_left ((div_le_iff₀ hwp).mpr h) _
  refine ⟨hm',hmN,hαe ▸ hαb,hβe ▸ hβb,hAl',?_⟩
  have hG : (a.r : ℝ)*b.g = (n-m)+((a.t : ℝ)+a.u) := by
    unfold Split.g
    rw [show b.K=J by rfl,Nat.cast_sub hJ]
    unfold Parameters.u
    push_cast
    dsimp [n]
    nlinarith only [hmEq]
  have hLo : (1-3*ρ)*w ≤ n-m := by
    have hh := (abs_le.mp h).2
    linarith only [hh,hwN]
  change (1-3*ρ)*a.W ≤ (b.g : ℝ)
  rw [← mul_le_mul_iff_of_pos_left hr]
  have hEq : (a.r : ℝ)*((1-3*ρ)*a.W) = (1-3*ρ)*w := by dsimp [w,Parameters.w]; ring
  rw [hEq,hG]
  nlinarith only [hLo,ht,hu']

end Window.Recover
