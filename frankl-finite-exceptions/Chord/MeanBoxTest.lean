module

public import Chord.MeanBoxOrigin

@[expose] public section

/-! A passed integer test gives the pointwise real inequality on the box. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- The pointwise expression with r = a·ra and j = f r+k. `f` is δ on the positive and 1-δ on the negative side. -/
noncomputable def Z (lo pos : Bool) (a ra R k g f M V h A₀ A₁ β : ℝ) : ℝ :=
  (if lo then 1 else -1)*((f*(a*ra)+k)*R-M)+(A₀+A₁*a)*((1+h)*(V*(g/(1+h*V*g)))+(f*(a*ra)+k)-1)-A₀*ra-2*A₁*(a*ra)+
    (if lo = pos then -1 else 1)*(β*((1+h)*(V*(g/(1+h*V*g)))+(f*(a*ra)+k)-1/2)/(V*a))

/-- What the thirteen integers of a box enclose, at scale 2^20. -/
structure Encloses (B : Bounds) (a ra R k g : ℝ) : Prop where
  ral : (B.ral : ℝ) ≤ 1048576*ra
  rah : 1048576*ra ≤ B.rah
  Rl : (B.Rl : ℝ) ≤ 1048576*R
  Rh : 1048576*R ≤ B.Rh
  rl : (B.rl : ℝ) ≤ 1048576*(a*ra)
  rh : 1048576*(a*ra) ≤ B.rh
  kl : (B.kl : ℝ) ≤ 1048576*k
  kh : 1048576*k ≤ B.kh
  Dl : (B.Dl : ℝ) ≤ 1048576*((1/2-k)/a)
  Dh : 1048576*((1/2-k)/a) ≤ B.Dh
  q₀ : 0 < B.q₀
  p₀ : (B.p₀ : ℝ) ≤ B.q₀*g
  gah : 1048576*g ≤ B.gah*a

/-- The constants of a test describe the parameters m, δ, V and h. -/
structure Fits (T : Test) (m₀ m₁ : ℕ) (f M V h : ℝ) : Prop where
  slope : 1048576*f = T.fp-T.fn
  target : (T.tp : ℝ)+T.k₁*(m₀/16384)-T.tn ≤ (if T.lo then -1 else 1)*(1048576*M)
  level : (T.v₀ : ℝ)-T.v₁*(m₁/16384) ≤ 1048576*V
  level₀ : Nat.succ (T.v₁*m₁/16384) < T.v₀
  small : T.n₀+(T.n₁*m₁+16383)/16384 ≤ 1048576
  cap : 1048576*(1048576*(h*V)) ≤ (T.n₀+(T.n₁*m₁+16383)/16384 : ℕ)*(1048576-(T.n₀+(T.n₁*m₁+16383)/16384 : ℕ))
  step₀ : 0 ≤ h
  step : 1048576*h ≤ T.hm

theorem fl (n d : ℕ) : ((n/d : ℕ) : ℝ) ≤ (n : ℝ)/d := Nat.cast_div_le
theorem cl (n : ℕ) {d : ℕ} (hd : 0 < d) : (n : ℝ)/d ≤ (Nat.succ (n/d) : ℕ) := by
  have := (abs_le.mp (near_div (n := n) hd)).1; push_cast; linarith

theorem sub_le_max {n m : ℕ} {x y : ℝ} (hn : (n : ℝ) ≤ x) (hm : y ≤ m) : ((n-m : ℕ) : ℝ) ≤ max (x-y) 0 := by
  rcases le_total m n with h | h
  · rw [Nat.cast_sub h]; exact le_max_of_le_left (by linarith)
  · rw [Nat.sub_eq_zero_of_le h]; simp
theorem max_le_sub {n m : ℕ} {x y : ℝ} (hn : x ≤ n) (hm : (m : ℝ) ≤ y) : max (x-y) 0 ≤ ((n-m : ℕ) : ℝ) := by
  refine max_le ?_ (Nat.cast_nonneg _)
  have : (n : ℝ) ≤ (n-m : ℕ)+m := by exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
  linarith

theorem prod_lower {j X p q s t u v : ℝ} (hp : p ≤ max j 0) (hq : q ≤ max X 0) (hq₀ : 0 ≤ q)
    (hs : max (-j) 0 ≤ s) (ht : max X 0 ≤ t) (hu : max j 0 ≤ u) (hv : max (-X) 0 ≤ v) :
    p*q-(s*t+u*v) ≤ j*X := by
  have e {x : ℝ} : x = max x 0-max (-x) 0 := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  have n (x : ℝ) : 0 ≤ max x 0 := le_max_right _ _
  have h₁ := mul_le_mul hp hq hq₀ (n j)
  have h₂ := mul_le_mul hs ht (n X) ((n _).trans hs)
  have h₃ := mul_le_mul hu hv (n _) ((n _).trans hu)
  have h₄ := mul_nonneg (n (-j)) (n (-X))
  calc _ ≤ (max j 0-max (-j) 0)*(max X 0-max (-X) 0) := by linarith
    _ = _ := by rw [← e,← e]

/-- g/(1+hVg) from below -/
theorem sat_le {p q g ν x : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hpg : p ≤ q*g) (hx : 0 ≤ x) (hν : x ≤ ν) :
    p/(q+ν*p) ≤ g/(1+x*g) := by
  have hg : 0 ≤ g := nonneg_of_mul_nonneg_right (hp.trans hpg) hq
  rw [div_le_div_iff₀ (by nlinarith [mul_nonneg (hx.trans hν) hp]) (by nlinarith [mul_nonneg hx hg])]
  nlinarith [mul_le_mul_of_nonneg_right hν (mul_nonneg hp hg)]

/-- The weight term when β helps. -/
theorem weight_plus {A V V₀ A' β β' g h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hsg : s ≤ g/(1+h*V*g)) (hV : 0 < V)
    (hβ : 0 ≤ β) (hAV : A'*V₀ ≤ A*V) (hAV₀ : 0 ≤ A'*V₀) (hβ' : β' ≤ β) :
    (A'*V₀+β')*s ≤ (A+β/V)*((1+h)*(V*(g/(1+h*V*g)))) := by
  have e : (A+β/V)*((1+h)*(V*(g/(1+h*V*g)))) = (A*V+β)*(g/(1+h*V*g))*(1+h) := by field_simp
  rw [e]
  have h₁ : (A'*V₀+β')*s ≤ (A*V+β)*(g/(1+h*V*g)) :=
    mul_le_mul (by linarith) hsg hs (by linarith)
  have h₂ : 0 ≤ (A*V+β)*(g/(1+h*V*g)) := mul_nonneg (by linarith) (hs.trans hsg)
  nlinarith

/-- The weight term when β hurts but AV dominates. -/
theorem weight_minus {A V V₀ A' β β' g h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hsg : s ≤ g/(1+h*V*g)) (hV : 0 < V)
    (hAV : A'*V₀ ≤ A*V) (hβ : β ≤ β') (hC : β' ≤ A'*V₀) :
    (A'*V₀-β')*s ≤ (A-β/V)*((1+h)*(V*(g/(1+h*V*g)))) := by
  have e : (A-β/V)*((1+h)*(V*(g/(1+h*V*g)))) = (A*V-β)*(g/(1+h*V*g))*(1+h) := by field_simp
  rw [e]
  have h₁ : (A'*V₀-β')*s ≤ (A*V-β)*(g/(1+h*V*g)) :=
    mul_le_mul (by linarith) hsg hs (by linarith)
  have h₂ : 0 ≤ (A*V-β)*(g/(1+h*V*g)) := mul_nonneg (by linarith) (hs.trans hsg)
  nlinarith

/-- The weight term when β dominates. -/
theorem weight_small {A V X β g h c : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) (hV : 0 < V)
    (hX : X ≤ A*V*g) (hc : β*g-X ≤ c) (hc₀ : 0 ≤ c) :
    -((1+h)*c) ≤ (A-β/V)*((1+h)*(V*(g/(1+h*V*g)))) := by
  have e : (A-β/V)*((1+h)*(V*(g/(1+h*V*g)))) = (1+h)*((A*V*g-β*g)/(1+h*V*g)) := by field_simp
  have hd : 1 ≤ 1+h*V*g := by have := mul_nonneg (mul_nonneg hh hV.le) hg; linarith
  rw [e,← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end Chord.AnalyticKernel.MeanBox
