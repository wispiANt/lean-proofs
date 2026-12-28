module

public import Allocation

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
variable {r : ℕ} (C : Clock r)

def boundary (j : ℕ) (v : ℝ) := W r v * primitive (r-1) j (eta C v)
def weight (j : ℕ) (p : ℝ) := factor r (r-1) j p (C.h p) * C.h p^j
def endCost (R : ℝ → ℝ) (z : Prices) (j : ℕ) (p : ℝ) :=
  weight C j p * (R p * z j p ^ (r-1-j))
def startCost (R : ℝ → ℝ) (z : Prices) (j : ℕ) (b p : ℝ) :=
  let k := r-1-j
  let u := (1-C.h b)^k
  boundary C j b - boundary C j p +
    weight C j p * (((u-(1-C.h p)^k) + R p * max 0 (u-z j p^k)) / k)

structure Shape (R : ℝ → ℝ) (z : Prices) : Prop where
  anti : AntitoneOn (eta C) (Set.Ico 0 1)
  nn : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p
  cut : ∀ j ≤ r-1, ∀ p ∈ Set.Ioo (0:ℝ) 1, 1-C.h p ≤ z j p

lemma survival_nn {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) : 0 ≤ 1-C.h v :=
  sub_nonneg.mpr ((C.hm hv (by simp) hv.2).trans_eq C.h1)

lemma weight_nn (j : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ weight C j p := by
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have hd := sub_nonneg.mpr ((div_le_one hh).mpr (C.above _ hp))
  have := sub_pos.mpr hp.2
  unfold weight factor
  positivity

lemma primitive_mono (n j : ℕ) : MonotoneOn (primitive n j) (Set.Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  refine intervalIntegral.integral_mono_interval le_rfl ha.1 hab ?_
    ((show Continuous (fun u : ℝ => u^j*(1-u)^(n-j-1)) by fun_prop).intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr (hx.2.trans hb.2)) _)

variable {C} {R : ℝ → ℝ} {z : Prices}

lemma Shape.boundary_anti (h : Shape C R z) (j : ℕ) :
    AntitoneOn (boundary C j) (Set.Ico 0 1) := by
  have he (v) (hv : v ∈ Set.Ico (0:ℝ) 1) : eta C v ∈ Set.Icc (0:ℝ) 1 := by
    have hv' : v ≤ C.h v := by
      rcases hv.1.eq_or_lt with hh|hh
      · rw [← hh]; exact C.h0.le
      · exact C.above v ⟨hh,hv.2⟩
    have hm := survival_nn C (Set.Ico_subset_Icc_self hv)
    exact ⟨div_nonneg (sub_nonneg.mpr hv') (sub_pos.mpr hv.2).le,
      (div_le_one (sub_pos.mpr hv.2)).mpr (by linarith)⟩
  intro a ha b hb hab
  have h1 := sub_pos.mpr hb.2
  have h2 : W r b ≤ W r a := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h1.le (sub_le_sub_left hab 1) _) (by positivity)
  have h3 := primitive_mono (r-1) j (he b hb) (he a ha) (h.anti ha hb hab)
  have h4 : 0 ≤ primitive (r-1) j (eta C b) := by
    simpa [primitive] using primitive_mono (r-1) j (by simp : (0:ℝ) ∈ Set.Icc 0 1)
      (he b hb) (he b hb).1
  exact mul_le_mul h2 h3 h4 (le_trans (by unfold W; positivity) h2)


lemma Shape.reg (h : Shape C R z) (j : ℕ) (hj : j < r-1) :
    Clock.Regular (startCost C R z j) := by
  intro p hp
  have sub : Set.Icc 0 p ⊆ Set.Ico (0:ℝ) 1 := fun _ hv => ⟨hv.1,hv.2.trans_lt hp.2⟩
  have sub' := sub.trans Set.Ico_subset_Icc_self
  have hw := weight_nn C j hp
  have hr := h.nn p hp
  have hc := C.hc.mono sub'
  let k := r-1-j
  refine ⟨?_,?_,?_⟩
  · have he : ContinuousOn (eta C) (Set.Icc 0 p) :=
      (hc.sub continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        (fun _ hv => (sub_pos.mpr (sub hv).2).ne')
    have hpr : Continuous (primitive (r-1) j) :=
      intervalIntegral.continuous_primitive
        (show Continuous (fun u : ℝ => u^j*(1-u)^(r-1-j-1)) by fun_prop).intervalIntegrable 0
    have hb : ContinuousOn (boundary C j) (Set.Icc 0 p) :=
      (show Continuous (W r) by unfold W; fun_prop).continuousOn.mul (hpr.comp_continuousOn he)
    unfold startCost
    dsimp only
    fun_prop
  · intro a ha b hb hab
    have he : (1-C.h b)^k ≤ (1-C.h a)^k :=
      pow_le_pow_left₀ (survival_nn C (sub' hb))
        (sub_le_sub_left (C.hm (sub' ha) (sub' hb) hab) _) _
    exact add_le_add (sub_le_sub_right (h.boundary_anti j (sub ha) (sub hb) hab) _)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (sub_le_sub_right he _) (mul_le_mul_of_nonneg_left
          (max_le_max le_rfl (sub_le_sub_right he _)) hr)) (by positivity)) hw)
  · have hz := pow_le_pow_left₀ (survival_nn C (Set.Ioo_subset_Icc_self hp))
      (h.cut j hj.le p hp) (r-1-j)
    simp [startCost,max_eq_left (sub_nonpos.mpr hz)]

lemma Shape.price_nn (h : Shape C R z) (j : ℕ) (hj : j ≤ r-1)
    (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ endCost C R z j p :=
  mul_nonneg (weight_nn C j hp) (mul_nonneg (h.nn p hp)
    (pow_nonneg ((survival_nn C (Set.Ioo_subset_Icc_self hp)).trans (h.cut j hj p hp)) _))

end TwoColours
