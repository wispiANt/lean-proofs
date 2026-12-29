module

public import Myers.Deletion

@[expose] public section

/-! Arithmetic for the triangle bound. Work with twice the integer count. -/
namespace Myers.Three.Tri

def val (n h k c : ℤ) :=
  2*k*(h-1)*c - c*(c-1) + (n-h)*(n-h-1) - k*(k-1)

theorem scalar {n q t h k c p G : ℤ}
    (hn : n = 3*q+t) (hq : 12 ≤ q) (ht : 0 ≤ t ∧ t ≤ 2)
    (hh : 1 ≤ h ∧ h ≤ q-3) (hk : h ≤ k ∧ k ≤ q)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hl : c-q ≤ p)
    (he : h = 1 → p = 0)
    (bound : 2*G ≤ val n h k c - 2*(h*k-h-k)*p) :
    2*G ≤ 2*((q-3)*q^2 + 2*q*(t+3)) + (t+3)*(t+2) := by
  have nonneg : 0 ≤ c*(c-1) := by
    rcases eq_or_lt_of_le hc with e|e
    · rw [← e,zero_mul]
    exact mul_nonneg hc (by omega)
  have kk : 0 ≤ k*(k-1) := mul_nonneg (by omega) (by omega)
  have crude (z : ℤ) (hz : z ≤ q) (hnz : 0 ≤ z) (eb : 2*G ≤ val n h k z)
      (eb' : k*(h-1) ≤ q) :
      2*G ≤ 2*((q-3)*q^2 + 2*q*(t+3)) + (t+3)*(t+2) := by
    have z0 : 0 ≤ z*(z-1) := by
      rcases eq_or_lt_of_le hnz with e|e
      · rw [← e,zero_mul]
      exact mul_nonneg hnz (by omega)
    have h1 := mul_le_mul eb' hz hnz (by omega)
    have h2 : (n-h)*(n-h-1) ≤ (4*q)*(4*q) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h3 := mul_le_mul_of_nonneg_right (show 9 ≤ q-3 by omega) (sq_nonneg q)
    have h4 : 0 ≤ q*(t+3) := mul_nonneg (by omega) (by omega)
    have h5 : 0 ≤ (t+3)*(t+2) := mul_nonneg (by omega) (by omega)
    unfold val at eb
    linarith
  by_cases h1 : h = 1
  · rw [he h1,mul_zero,sub_zero] at bound
    apply crude 0 (by omega) le_rfl _ (by rw [h1]; simp; omega)
    unfold val at *
    rw [h1] at bound ⊢
    linarith
  have h2 : 2 ≤ h := by omega
  have coeff : 0 ≤ h*k-h-k := by
    nlinarith [mul_nonneg (show 0 ≤ h-2 by omega) (show 0 ≤ k-2 by omega)]
  have capped : ∃ z, 0 ≤ z ∧ z ≤ q ∧ 2*G ≤ val n h k z := by
    rcases le_total c q with e|e
    · exact ⟨c,hc,e,bound.trans (sub_le_self _ (by positivity))⟩
    refine ⟨q,by omega,le_rfl,bound.trans ?_⟩
    have a := mul_le_mul_of_nonneg_left hl coeff
    have b : 0 ≤ (c-q)*(c+q-1-2*h) := mul_nonneg (by omega) (by omega)
    unfold val
    linarith
  obtain ⟨z,hz,hz',eb⟩ := capped
  rcases le_total (k*(h-1)) q with low|high
  · exact crude z hz' hz eb low
  have e1 : val n h k z ≤ val n h k q := by
    have : 0 ≤ (q-z)*(2*(k*(h-1))-q-z+1) := mul_nonneg (by omega) (by omega)
    unfold val; linarith
  have e2 : val n h k q ≤ val n h q q := by
    have a : q ≤ q*(h-1) := by nlinarith
    have : 0 ≤ (q-k)*(2*(q*(h-1))-q-k+1) := mul_nonneg (by omega) (by omega)
    unfold val; linarith
  have e3 : val n h q q ≤ val n (q-3) q q := by
    have a : 4*q ≤ q^2 := by nlinarith
    have : 0 ≤ (q-3-h)*(2*q^2-2*n+h+(q-3)+1) := mul_nonneg (by omega) (by omega)
    unfold val; linarith
  apply (eb.trans (e1.trans (e2.trans e3))).trans_eq
  rw [hn]
  unfold val
  ring

theorem cap_expr (q t : ℕ) (hq : 12 ≤ q) :
    2*(triangleCap q t : ℤ) =
    2*(((q:ℤ)-3)*q^2 + 2*q*(t+3)) + (t+3)*(t+2) := by
  have h := Nat.add_one_mul_choose_eq (t+2) 1
  rw [Nat.choose_one_right,show 1+1=(2:ℕ) by rfl] at h
  zify at h
  unfold triangleCap
  push_cast [Nat.cast_sub (show 3 ≤ q by omega)]
  linarith

end Myers.Three.Tri
