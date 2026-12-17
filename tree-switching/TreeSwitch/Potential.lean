module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/- Local vertex inequality. The potential is scaled by four. -/
@[expose] public section
namespace TreeSwitch
open Finset

noncomputable def dropSq (b x : ℝ) : ℝ :=
  max b 0 ^ 2 - max (b - x) 0 ^ 2

noncomputable def pot (t k : ℝ) : ℝ :=
  t ^ 2 - max (t - 2 * k) 0 ^ 2

private lemma up_sq {a b : ℝ} (h : a ≤ b) : max a 0 ^ 2 ≤ max b 0 ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _

lemma dropSq_mono_x {b x y : ℝ} (h : x ≤ y) : dropSq b x ≤ dropSq b y := by
  unfold dropSq
  linarith [up_sq (show b-y ≤ b-x by linarith)]

lemma dropSq_mono_b {b c x : ℝ} (h : b ≤ c) (hx : 0 ≤ x) :
    dropSq b x ≤ dropSq c x := by
  unfold dropSq
  rcases le_total c x with hc | hc
  · rw [max_eq_right (sub_nonpos.mpr (h.trans hc)), max_eq_right (sub_nonpos.mpr hc)]
    linarith [up_sq h]
  rw [max_eq_left (hx.trans hc), max_eq_left (sub_nonneg.mpr hc)]
  rcases le_total b x with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr hb)]
    have hs := up_sq hb
    rw [max_eq_left hx] at hs
    linarith [mul_le_mul_of_nonneg_left hc hx]
  rw [max_eq_left (hx.trans hb), max_eq_left (sub_nonneg.mpr hb)]
  linarith [mul_le_mul_of_nonneg_right h hx]

lemma dropSq_add (b x y : ℝ) :
    dropSq b (x + y) = dropSq b x + dropSq (b - x) y := by
  unfold dropSq
  rw [← sub_sub]
  ring

lemma dropSq_sum {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    dropSq b (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dropSq b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dropSq]
  | @insert i s hi ih =>
    have hp := hf i (mem_insert_self i s)
    have hq : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, dropSq_add]
    exact add_le_add le_rfl ((dropSq_mono_b (sub_le_self _ hp) (sum_nonneg hq)).trans (ih hq))

private lemma dropSq_bound {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) (hx : 0 ≤ x) :
    dropSq b x ≤ 2 * a * x := by
  refine (dropSq_mono_b hb hx).trans ?_
  unfold dropSq
  rw [max_eq_left ha]
  rcases le_total a x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  rw [max_eq_left (sub_nonneg.mpr h)]
  nlinarith [sq_nonneg x]

lemma child_bound {a c r e u : ℝ} (hr : r ≤ c) (he : 0 ≤ e) (hu : 0 ≤ u) :
    4*a*r + 2*a*e + (2*r*e + e^2) + dropSq (a-c) (e+2*u) ≤
      pot (a+(r+e)) (r+e+u) := by
  have h := dropSq_mono_b (show a-c ≤ a-r by linarith) (show 0 ≤ e+2*u by linarith)
  have hs : max (a-r) 0 ^ 2 ≤ (a-r)^2 := by
    rcases le_total (a-r) 0 with h' | h'
    · rw [max_eq_right h']
      nlinarith [sq_nonneg (a-r)]
    rw [max_eq_left h']
  unfold pot
  rw [show a+(r+e)-2*(r+e+u) = a-r-(e+2*u) by ring]
  unfold dropSq at h ⊢
  linarith

lemma parent_bound {a c z u h k : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hka : k ≤ a) (hk : k ≤ c+z+u+2*h) :
    pot (a+c) k ≤ 4*a*c + dropSq (a-c) (2*z+2*u) + 8*a*h := by
  have h₁ : pot (a+c) k ≤ 4*a*c + dropSq (a-c) (2*z+2*u+4*h) := by
    unfold pot dropSq
    rcases le_total c a with hj | hj
    · rw [max_eq_left (sub_nonneg.mpr hj)]
      linarith [up_sq (show a-c-(2*z+2*u+4*h) ≤ a+c-2*k by linarith)]
    rw [max_eq_right (sub_nonpos.mpr hj),
        max_eq_right (show a-c-(2*z+2*u+4*h) ≤ 0 by linarith)]
    have hs := up_sq (show c-a ≤ a+c-2*k by linarith)
    rw [max_eq_left (sub_nonneg.mpr hj)] at hs
    linarith
  rw [dropSq_add (a-c) (2*z+2*u) (4*h)] at h₁
  linarith [dropSq_bound ha (show a-c-(2*z+2*u) ≤ a by linarith)
    (show 0 ≤ 4*h by linarith)]

theorem local_potential {ι : Type*} (s : Finset ι) (r e u : ι → ℝ)
    {a c z h k : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hr : ∀ i ∈ s, r i ≤ c) (he : ∀ i ∈ s, 0 ≤ e i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hr' : c ≤ ∑ i ∈ s, r i) (he' : 2*z ≤ ∑ i ∈ s, e i)
    (hka : k ≤ a) (hk : k ≤ c+z+(∑ i ∈ s, u i)+2*h) :
    pot (a+c) k + (2*a*z + ∑ i ∈ s, (2*r i*e i + e i^2)) ≤
      8*a*h + ∑ i ∈ s, pot (a+(r i+e i)) (r i+e i+u i) := by
  have hp := parent_bound ha hc hz (sum_nonneg hu) hh hka hk
  have hs := sum_le_sum (s := s) fun i hi => child_bound (a := a) (hr i hi) (he i hi) (hu i hi)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hd := dropSq_sum s (a-c) (fun i => e i + 2*u i)
    (fun i hi => by linarith [he i hi, hu i hi])
  rw [sum_add_distrib, ← mul_sum] at hd
  have hm := dropSq_mono_x (b := a-c) (add_le_add he' (le_refl (2 * ∑ i ∈ s, u i)))
  linarith [mul_nonneg ha hz, mul_le_mul_of_nonneg_left hr' ha, mul_le_mul_of_nonneg_left he' ha]

end TreeSwitch
