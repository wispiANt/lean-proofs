module

public import Many

@[expose] public section

open Set
noncomputable section
namespace TwoColours
variable {r a b : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices}
    {p δ : ℝ}

def theta (C : Clock r) (p : ℝ) := eta C p / C.h p
def widen (C : Clock r) (z : Prices) (k : ℕ) (p : ℝ) :=
  eta C p + z k p/(1-p)

lemma theta_mem (hp : p ∈ Ioo (0:ℝ) 1) (hy : eta C p < 1) :
    theta C p ∈ Ico (0:ℝ) 1 := by
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have he : C.h p = p+(1-p)*eta C p := by
    have := sub_pos.mpr hp.2
    unfold eta
    field_simp
    ring
  exact ⟨div_nonneg (eta_nn C hp) hh.le,(div_lt_one hh).mpr
    (by linarith [mul_pos hp.1 (sub_pos.mpr hy)])⟩

lemma ratio_nn (C : Clock r) (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ ratio C p := by
  have := (C.budget p hp).1
  have := hp.1
  have := sub_pos.mpr hp.2
  unfold ratio
  positivity

lemma Shape.widen_ge (h : Shape C R z) {k : ℕ} (hk : k ≤ r-1)
    (hp : p ∈ Ioo (0:ℝ) 1) : 1 ≤ widen C z k p := by
  unfold widen eta
  rw [← add_div,le_div_iff₀ (sub_pos.mpr hp.2)]
  linarith [h.cut k hk p hp]

lemma Shape.many_late (h : Shape C R z) (ha : 2 ≤ a) (har : a ≤ r-1) (hb : b ≤ r-1-a)
    (hp : p ∈ Ioo (0:ℝ) 1) (hy : eta C p ≤ δ) (hd : δ < 1) {Z : ℝ}
    (hz : widen C z (a+b) p ^ (r-1-2) ≤ Z) :
    ((r-1-a).choose b:ℝ) * ell C R z a (a+b) p ≤
      Binomial.envelope (r-1-a) b δ * (ratio C p * R p * theta C p^2 * Z) := by
  let w := widen C z (a+b) p
  let n := r-1-a
  have hw : 1 ≤ w := h.widen_ge (by omega) hp
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hn := eta_nn C hp
  have ht := theta_mem hp (hy.trans_lt hd)
  have hu : eta C p/w ∈ Icc 0 δ :=
    ⟨div_nonneg hn hw'.le,(div_le_self hn hw).trans hy⟩
  have he : 1-eta C p/w = (z (a+b) p/(1-p))/w := by
    conv_lhs => lhs; rw [← div_self hw'.ne']
    rw [← sub_div]
    unfold w widen
    ring
  have eq : (n.choose b:ℝ) * ell C R z a (a+b) p =
      Binomial.prob n b (eta C p/w) * (ratio C p * R p * theta C p^a * w^n) := by
    rw [Binomial.prob,he,ell,theta,show r-1-(a+b) = n-b by unfold n; omega,
      pow_add,div_pow,div_pow,div_pow,div_pow,div_pow,show w^n = w^b*w^(n-b) by rw [← pow_add,Nat.add_sub_of_le hb]]
    field_simp
  have ht' := pow_le_pow_of_le_one ht.1 ht.2.le ha
  have hw'' := (pow_le_pow_right₀ hw (show n ≤ r-1-2 by unfold n; omega)).trans hz
  have hr := mul_nonneg (ratio_nn C hp) (h.nn p hp)
  have ht0 := ht.1
  have hn' := Binomial.nn n b (show eta C p/w ∈ Icc 0 1 from ⟨hu.1,hu.2.trans hd.le⟩)
  rw [eq]
  exact mul_le_mul (Binomial.majorant n b hu)
    (mul_le_mul (mul_le_mul_of_nonneg_left ht' hr) hw'' (pow_nonneg hw'.le _) (by positivity))
    (by positivity) (hn'.trans (Binomial.majorant n b hu))

end TwoColours
