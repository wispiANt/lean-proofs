module

public import ManyLate

@[expose] public section

open Set
noncomputable section
namespace TwoColours
variable {r a b : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices}
    {dh dy m : ℝ → ℝ} {v p δ : ℝ}

lemma SmoothClock.scale_nn (s : SmoothClock C dh dy m) (a : ℕ)
    (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ scaleB C m a v := by
  have := ratio_nn C hv
  have := s.pos v hv
  have := C.hpos (Ioo_subset_Icc_self hv)
  have := hv.1
  have := sub_pos.mpr hv.2
  unfold scaleB
  positivity

lemma scale_theta (C : Clock r) (m : ℝ → ℝ) (ha : 2 ≤ a) (v : ℝ) :
    scaleB C m a v * eta C v^(a-2) = scaleB C m 2 v * theta C v^(a-2) := by
  unfold scaleB theta
  rw [div_pow,show C.h v^a = C.h v^2 * C.h v^(a-2) by rw [← pow_add,Nat.add_sub_of_le ha]]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma Shape.many_early (h : Shape C R z) (s : SmoothClock C dh dy m)
    (ha : 2 ≤ a) (har : a ≤ r-1) (hb : b ≤ r-1-a)
    (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p)
    (hy : eta C v ≤ δ) (hd : δ < 1) {K c : ℝ}
    (hk : R p * eta C p * ((1-p)/(1-v))^2 ≤ K)
    (hc : 1 ≤ c) (hc' : 1 ≤ 3*(1-theta C v)*c) :
    ((r-1-a).choose b:ℝ) * a *
      (scaleB C m a v * kernel C R z dh dy (a+b-1) p v) ≤
    Binomial.envelope (r-1-a) b δ * (2 * scaleB C m 2 v * c *
      (eta C v*(1-eta C v+r*eta C v/2)+dh v*K)) := by
  let y := eta C v
  let M := Binomial.envelope (r-1-a) b δ
  let B := scaleB C m a v
  let D := y*(1-y+r*y/2)+dh v*K
  have hn := eta_nn C hv
  have hm : 0 ≤ M := (Binomial.nn (r-1-a) b
    (show y ∈ Icc 0 1 from ⟨hn,hy.trans hd.le⟩)).trans
    (Binomial.majorant _ _ (show y ∈ Icc 0 δ from ⟨hn,hy⟩))
  have hK : 0 ≤ K := (mul_nonneg (mul_nonneg (h.nn p hp) (eta_nn C hp)) (sq_nonneg _)).trans hk
  have h0 : 0 ≤ y := hn
  have h1 : 0 ≤ 1-y := sub_nonneg.mpr (hy.trans hd.le)
  have hv' := s.dh_nn hv
  have hD : 0 ≤ D := by unfold D; positivity
  have hB := s.scale_nn a hv
  have hB' := s.scale_nn 2 hv
  have hj : a+b-1 < r-1 := by omega
  have hf := (mul_le_mul_of_nonneg_left (h.diagonal s hj hv hp hle)
    (Nat.cast_nonneg (α := ℝ) ((r-1-a).choose b)))
  rw [mul_add] at hf
  have hg := hf.trans (add_le_add (diagonal_bound (by omega) har hb ⟨hn,hy⟩ hd)
    (extra_bound h s ha har hb hv hp hle hy hd hk))
  have ht := theta_bound (theta_mem hv (hy.trans_lt hd)) hc hc' (a-2)
  rw [Nat.cast_sub ha,Nat.cast_ofNat,sub_add_cancel] at ht
  have hl : (r:ℝ)*y/a ≤ r*y/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast ha)
  have hl' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1-y)) hl) (mul_nonneg hm (pow_nonneg h0 (a-1)))
  have eq : y^(a-1) = y^(a-2)*y := by rw [← pow_succ,show a-2+1 = a-1 by omega]
  have hj' : ((r-1-a).choose b:ℝ)*kernel C R z dh dy (a+b-1) p v ≤ M*y^(a-2)*D := by
    refine (hg.trans (add_le_add hl' le_rfl)).trans_eq ?_
    unfold D
    change M*y^(a-1)*(1-y+r*y/2)+M*dh v*K*y^(a-2) = _
    rw [eq]
    ring
  calc
    _ ≤ ((a:ℝ)*B)*(M*y^(a-2)*D) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hj' (mul_nonneg (by positivity) hB))
      unfold B
      ring
    _ = (M*scaleB C m 2 v*D)*(a*theta C v^(a-2)) := by
      unfold B y
      linear_combination (a:ℝ)*M*D * scale_theta C m ha v
    _ ≤ (M*scaleB C m 2 v*D)*(2*c) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold M D y; ring

end TwoColours
