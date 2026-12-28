module

public import BoundedReduction

@[expose] public section

open Set Real TwoColours TwoColours.Entropy
noncomputable section
namespace AllColours.Bounded

/-- Algebraic lower bound for the root with x² ≤ 2F. -/
def floorRoot (x : ℝ) := 1+x^2/2+6*x/(x+6)

lemma floor_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ floorRoot x := by
  unfold floorRoot
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma log_floor {x : ℝ} (hx : 0 ≤ x) : 6*x/(x+6) ≤ log (floorRoot x) := by
  let f (y : ℝ) := log (floorRoot y) - 6*y/(y+6)
  have der (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt f (y^4/((y+6)^3*floorRoot y)) y := by
    have h := hasDerivAt_id' y
    have hp := zero_lt_one.trans_le (floor_ge hy)
    have hq : 0 < y+6 := by positivity
    have hd := (h.const_mul 6).div (h.add_const 6) hq.ne'
    have he : HasDerivAt floorRoot _ y := ((((h.pow 2).div_const 2).const_add 1).add hd)
    apply ((he.log hp.ne').sub hd).congr_deriv
    field_simp
    unfold floorRoot
    field_simp
    ring
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y h => (der y h).continuousAt.continuousWithinAt)
      (fun y h => (der y (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro y h
    have hy : 0 ≤ y := interior_subset h
    have := zero_lt_one.trans_le (floor_ge hy)
    rw [(der y hy).deriv]
    positivity
  have h := mono (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx
  rw [show f 0 = 0 by norm_num [f,floorRoot]] at h
  exact sub_nonneg.mp h

lemma below_root {F L : ℝ} (hf : 0 ≤ F) (hl : 1 ≤ L) (he : L-1-log L ≤ F) :
    L ≤ root F := by
  obtain ⟨hr,hh⟩ := root_spec hf
  by_contra! h
  have hp := zero_lt_one.trans_le hr
  have hv := zero_lt_one.trans_le hl
  have hd := log_lt_sub_one_of_pos (div_pos hv hp) (ne_of_gt ((one_lt_div hp).mpr h))
  rw [log_div hv.ne' hp.ne',div_sub_one hp.ne'] at hd
  linarith [hd.trans_le (div_le_self (sub_nonneg.mpr h.le) hr)]

theorem entropy_floor {x F : ℝ} (hx : 0 ≤ x) (hf : x^2 ≤ 2*F) : floorRoot x ≤ root F := by
  apply below_root (by nlinarith) (floor_ge hx)
  have h := log_floor hx
  unfold floorRoot at *
  linarith

lemma scale_floor {A N x f : ℝ} (ha : 0 ≤ A) (hn : A ≤ N) (hp : 0 < N)
    (hx : 0 ≤ x) (hf : x^2 ≤ 2*N*f) :
    A * floorRoot x ≤ N * root (A*f) := by
  let y := √(A/N)*x
  have hy : 0 ≤ y := by unfold y; positivity
  have hq : √(A/N) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hp).mpr hn)
  have hl : A/N ≤ √(A/N) := by
    nlinarith [Real.sq_sqrt (div_nonneg ha hp.le),Real.sqrt_nonneg (A/N)]
  have he : N*y^2 = A*x^2 := by
    unfold y
    rw [mul_pow,Real.sq_sqrt (div_nonneg ha hp.le)]
    field_simp
  have hb : y^2 ≤ 2*(A*f) := by
    apply le_of_mul_le_mul_left _ hp
    rw [he]
    linear_combination A * hf
  apply le_trans _ (mul_le_mul_of_nonneg_left (entropy_floor hy hb) hp.le)
  have hyx : y ≤ x := mul_le_of_le_one_left hx hq
  have hu : A*x ≤ N*y := by
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hp).mp hl) hx
  have hz : A*(6*x/(x+6)) ≤ N*(6*y/(y+6)) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div₀ <;> first | positivity | linarith
  unfold floorRoot
  linarith

theorem price_bound {r : ℕ} {C : Clock r} {p N x t : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hn : Entropy.scale (r-1) p ≤ N) (hN : 0 < N)
    (ht : C.τ p ≤ t) (hx : 0 ≤ x) (hf : x^2 ≤ 2*N*(1-t)) :
    Large.price C p ≤ t*N / floorRoot x := by
  have ha : 0 ≤ Entropy.scale (r-1) p := mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  have hu := C.budget p hp
  have ht0 := hu.1.trans_le ht
  have hl := zero_lt_one.trans_le (floor_ge hx)
  rw [Large.price]
  split
  · have hb := scale_floor ha hn hN hx (hf.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (by positivity)))
    have hr := zero_lt_one.trans_le (root_spec (mul_nonneg ha (sub_nonneg.mpr hu.2))).1
    rw [Entropy.rate,div_le_div_iff₀ hr hl,mul_assoc,mul_assoc]
    exact mul_le_mul ht hb (by positivity) ht0.le
  · positivity

end AllColours.Bounded
