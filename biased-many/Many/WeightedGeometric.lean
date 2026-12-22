module

-- Adapted from EF.WeightedGeometric under Apache-2.0. Local dependencies.
public import Many.Ratios

@[expose] public section


/-! B §Weighted transfer. The rising contributions already charged are
tracked by a coefficient P of the current increasing bound. Convexity
is needed only on the interval where the two bounds cross. -/
open Finset
namespace EF.Weighted
variable {x y A B C P : ℝ} {h : ℕ}

private theorem chord {a b z : ℝ} (ha : 0 ≤ a) (hl : a ≤ z) (hu : z ≤ b) (h : ℕ) :
    (b-a)*z^h ≤ (b-z)*a^h+(z-a)*b^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h0 := mul_le_mul_of_nonneg_right ih (ha.trans hl)
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr (pow_le_pow_left₀ ha (hl.trans hu) h))
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [h0,h1]

private theorem between {U V d e : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hl : U ≤ B) (hv : B ≤ V)
    (p : (A+d*U)^h ≤ e*U) (q : (A+d*V)^h ≤ e*V) :
    (A+d*B)^h ≤ e*B := by
  rcases hd.eq_or_lt with he|he
  · subst d
    simp only [zero_mul,add_zero] at p q ⊢
    rcases le_total 0 e with h|h
    · exact p.trans (mul_le_mul_of_nonneg_left hl h)
    exact q.trans (mul_le_mul_of_nonpos_left hv h)
  rcases (hl.trans hv).eq_or_lt with e'|e'
  · rwa [hl.antisymm (hv.trans_eq e'.symm)] at p
  have h1 := mul_le_mul_of_nonneg_left hl hd
  have h2 := mul_le_mul_of_nonneg_left hv hd
  have c := chord (add_nonneg ha (mul_nonneg hd hu))
    (add_le_add_right h1 A) (add_le_add_right h2 A) h
  apply le_of_mul_le_mul_left _ (mul_pos he (sub_pos.mpr e'))
  linarith only [c,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h1)]

private theorem tail_sum (hx : 0 < x) (hx' : x < 1) (ha : 0 ≤ A)
    (e : ℕ → ℝ) (hd : ∀ i, e i ≤ A*x^i) (m : ℕ) :
    (1-x)*(∑ i ∈ range m, e i) ≤ A := by
  induction m generalizing e A with
  | zero => simpa using ha
  | succ m ih =>
    have t := ih (mul_nonneg ha hx.le) (fun i => e (i+1))
      (fun i => (hd (i+1)).trans_eq (by rw [pow_succ]; ring))
    rw [sum_range_succ']
    have h0 : e 0 ≤ A := by simpa using hd 0
    linarith only [t,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hx'.le)]

private theorem rolling (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y ≤ x)
    (hs : x^h ≤ y) (ha : 0 < A) (hb : 0 ≤ B) (hle : B ≤ A)
    (hp : 0 ≤ P) (hp' : P ≤ y) (hc : 0 ≤ C)
    (h0 : (1+P)^(h+1)*A^h*B ≤ C^(h+1))
    (h1 : (1+y)^(h+1)*(A*x)^h*(B/y) ≤ C^(h+1))
    (e : ℕ → ℝ) (hd : ∀ i, e i ≤ A*x^i) (hu : ∀ i, e i ≤ B/y^i) (m : ℕ) :
    P*B+(1-x)*(∑ i ∈ range m, e i) ≤ C := by
  induction m generalizing e A B P with
  | zero =>
    simp only [range_zero,sum_empty,mul_zero,add_zero]
    apply le_of_not_gt
    intro lt
    have hh := pow_lt_pow_left₀ lt hc (Nat.succ_ne_zero h)
    change C^(h+1) < (P*B)^(h+1) at hh
    rw [mul_pow,pow_succ B] at hh
    linarith only [hh,h0,mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hp (by linarith : P ≤ 1+P) (h+1))
        (pow_le_pow_left₀ hb hle h) (by positivity) (by positivity)) hb]
  | succ m ih =>
    have ht (i : ℕ) : e (i+1) ≤ A*x*x^i :=
      (hd (i+1)).trans_eq (by rw [pow_succ]; ring)
    have e0 : e 0 ≤ B := by simpa using hu 0
    have tx := mul_le_mul_of_nonneg_left e0 (sub_nonneg.mpr hx'.le)
    rw [sum_range_succ']
    let D := P+(1-x)
    have dp : 0 ≤ D := add_nonneg hp (sub_nonneg.mpr hx'.le)
    have dp' : D*y ≤ y := mul_le_of_le_one_left hy.le (by unfold D;linarith)
    have aux : (1+D*y)^(h+1)*(A*x)^h*(B/y) ≤ C^(h+1) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith : 1+D*y ≤ 1+y) _) (by positivity))
        (by positivity)).trans h1
    by_cases hnext : B/y ≤ A*x
    · have b2 : (1+y)^(h+1)*(A*x*x)^h*(B/y/y) ≤ C^(h+1) := by
        apply le_trans _ h1
        rw [mul_pow (A*x),show (1+y)^(h+1)*((A*x)^h*x^h)*(B/y/y) = (1+y)^(h+1)*(A*x)^h*(B/y)*(x^h/y) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr hs)
      have tail := ih (mul_pos ha hx) (by positivity) hnext (mul_nonneg dp hy.le) dp'
        aux b2 (fun i => e (i+1)) ht (fun i => (hu (i+1)).trans_eq (by
          rw [pow_succ,div_mul_eq_div_div_swap]))
      rw [mul_assoc,mul_div_cancel₀ _ hy.ne'] at tail
      unfold D at tail
      linarith only [tx,tail]
    have hcross : A*x*y ≤ B := (le_div_iff₀ hy).mp (le_of_not_ge hnext)
    let L := (1+D*y)^(h+1)*(A*x)^h/y
    let R := (1+P)^(h+1)*A^h
    have left : (A*x+D*(A*x*y))^(h+1) ≤ max L R*(A*x*y) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      unfold L
      rw [show A*x+D*(A*x*y) = (1+D*y)*(A*x) by ring,mul_pow,pow_succ (A*x)]
      exact le_of_eq (by field_simp)
    have right : (A*x+D*A)^(h+1) ≤ max L R*A := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)
      unfold R
      rw [show A*x+D*A = (1+P)*A by unfold D;ring,mul_pow,pow_succ A,mul_assoc]
    have b := between (mul_pos ha hx).le dp (by positivity) hcross hle left right
    have hh : max L R*B ≤ C^(h+1) := by
      rw [max_mul_of_nonneg _ _ hb]
      exact max_le (by unfold L;simpa only [div_mul_eq_mul_div,← mul_div_assoc] using aux) h0
    have goal : A*x+D*B ≤ C := le_of_not_gt fun lt =>
      (pow_lt_pow_left₀ lt hc (Nat.succ_ne_zero h)).not_ge (b.trans hh)
    have tail := tail_sum hx hx' (mul_pos ha hx).le _ ht m
    unfold D at goal
    linarith only [tail,goal,tx]

theorem geometric (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y ≤ x)
    (hs : x^h ≤ y) (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h0 : A^h*B ≤ C^(h+1))
    (h1 : (1+y)^(h+1)*(A*x)^h*(B/y) ≤ C^(h+1))
    (e : ℕ → ℝ) (hd : ∀ i, e i ≤ A*x^i) (hu : ∀ i, e i ≤ B/y^i) (m : ℕ) :
    (1-x)*(∑ i ∈ range m, e i) ≤ C := by
  rcases le_total B A with he|he
  · simpa using rolling hx hx' hy hy' hs ha hb he (le_refl 0) hy.le hc
      (by simpa using h0) h1 e hd hu m
  apply (tail_sum hx hx' ha.le e hd m).trans
  apply le_of_not_gt
  intro lt
  have hh := pow_lt_pow_left₀ lt hc (Nat.succ_ne_zero h)
  rw [pow_succ A] at hh
  exact hh.not_ge ((mul_le_mul_of_nonneg_left he (by positivity)).trans h0)
end EF.Weighted
