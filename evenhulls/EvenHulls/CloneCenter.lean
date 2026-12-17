module

public import EvenHulls.ClonePath

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset Real

variable {s m : ℕ}

def pathCenter (f : Fin s → Fin m) (j : ℕ) : Point :=
  ∑ i : Fin s with i.val < j, stepDir (f i)

@[simp] lemma pathCenter_zero (f : Fin s → Fin m) : pathCenter f 0 = 0 := by
  simp [pathCenter]

@[simp] lemma pathCenter_last (f : Fin s → Fin m) :
    pathCenter f s = ∑ i, stepDir (f i) := by
  simp [pathCenter]

lemma pathCenter_sub (f : Fin s → Fin m) {i j : ℕ} (h : i ≤ j) :
    pathCenter f j - pathCenter f i =
    ∑ k : Fin s with i ≤ k.val ∧ k.val < j, stepDir (f k) := by
  unfold pathCenter
  have he : (univ.filter fun k : Fin s => k.val < i) ⊆
      (univ.filter fun k : Fin s => k.val < j) :=
    fun k hk => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 h⟩
  rw [← sum_sdiff_eq_sub he]
  apply sum_congr _ fun _ _ => rfl
  ext k
  simp [and_comm]

lemma pathCenter_next (f : Fin s → Fin m) (i : Fin s) :
    pathCenter f (i.val + 1) - pathCenter f i.val = stepDir (f i) := by
  rw [pathCenter_sub f (by omega)]
  have he : (univ.filter fun k : Fin s => i.val ≤ k.val ∧ k.val < i.val + 1) = {i} := by
    ext k; simp; omega
  rw [he, sum_singleton]

theorem pathCenter_separated {f : Fin s → Fin m} (hmono : Monotone f)
    (hgap : ∀ i j, i.val + 1 = j.val → 2 * (f j).val ≤ 2 * (f i).val + m)
    {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    ∃ g : Fin m, 1 ≤ dot (stepDir g) (pathCenter f j - pathCenter f i) := by
  rw [pathCenter_sub f h.le]
  apply sorted_separated hmono hgap
  · exact ⟨⟨i,by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, h⟩⟩
  · simp only [mem_filter, mem_univ, true_and]
    intros; omega

lemma step_det (i j : Fin m) :
    det (stepDir i) (stepDir j) = sin (((j.val : ℝ) - i.val) * (π / m)) := by
  rw [sub_mul, sin_sub]
  simp [det, unit, stepDir, mul_comm]

lemma step_det_nn {i j : Fin m} (h : i ≤ j) :
    0 ≤ det (stepDir i) (stepDir j) := by
  rw [step_det]
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (by positivity)
  · have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    have hh : (j.val : ℝ) - i.val ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ π / m)).trans
      (by field_simp; exact le_rfl)

lemma pathCenter_support {f : Fin s → Fin m} (hmono : Monotone f)
    (i : Fin s) (j : ℕ) :
    0 ≤ det (stepDir (f i)) (pathCenter f j - pathCenter f i.val) := by
  rcases le_total i.val j with h|h
  · rw [pathCenter_sub f h]
    simp only [det, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_sub_distrib]
    exact sum_nonneg fun k hk => step_det_nn (hmono (mem_filter.mp hk).2.1)
  · rw [← neg_sub, pathCenter_sub f h]
    have hs : ∀ x y, det x (-y) = det y x := by
      intro x y; simp [det]; ring
    rw [hs]
    simp only [det, Prod.fst_sum, Prod.snd_sum, sum_mul, ← sum_sub_distrib]
    exact sum_nonneg fun k hk => step_det_nn (hmono (le_of_lt (mem_filter.mp hk).2.2))

def pathArea (f : Fin s → Fin m) : ℝ :=
  (∑ i, det (pathCenter f i.val) (stepDir (f i))) / 2

lemma pathArea_eq {f : Fin s → Fin m} (hmono : Monotone f) :
    pathArea f = (∑ i, ∑ j, lineSin (f i) (f j)) / 4 := by
  let A := fun i j => if i < j then det (stepDir (f i)) (stepDir (f j)) else 0
  have h : ∀ j, det (pathCenter f j.val) (stepDir (f j)) = ∑ i, A i j := by
    intro j
    simp only [pathCenter, det, Prod.fst_sum, Prod.snd_sum, sum_mul, ← sum_sub_distrib]
    rw [sum_filter]
    rfl
  have he : ∀ i j, lineSin (f i) (f j) = A i j + A j i := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · rw [show lineSin (f i) (f j) = |det (stepDir (f i)) (stepDir (f j))| by
        rw [step_det]; rfl, abs_of_nonneg (step_det_nn (hmono h.le))]
      simp [A,h,not_lt.mpr h.le]
    · subst j; simp [lineSin,A]
    · rw [lineSin_symm, show lineSin (f j) (f i) = |det (stepDir (f j)) (stepDir (f i))| by
        rw [step_det]; rfl, abs_of_nonneg (step_det_nn (hmono h.le))]
      simp [A,h,not_lt.mpr h.le]
  unfold pathArea
  simp_rw [h, he, sum_add_distrib]
  rw [sum_comm (f := A)]
  ring


def pathVertex (m : ℕ) : Point := radius m • unit (π / 2 - alpha m)

theorem pathVertex_proj (i : Fin m) :
    dot (pathVertex m) (stepDir i) = radius m * projSin i := by
  have h : π / m = 2 * alpha m := by
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
    unfold alpha; field_simp
  simp only [dot, pathVertex, unit, stepDir, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_assoc, ← mul_add, ← cos_sub]
  rw [h, show π/2 - alpha m - i.val * (2 * alpha m) =
    π/2 - (2 * (i.val : ℝ) + 1) * alpha m by ring, cos_pi_div_two_sub]
  rfl

theorem pathScore_eq {c : Fin m → ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (hf : ∀ g : Fin m → ℝ, ∑ j, g (f j) = ∑ i, (c i : ℝ) * g i) :
    score m c = pathArea f + dot (pathVertex m) (pathCenter f s) := by
  rw [pathArea_eq hmono, pathCenter_last]
  unfold score
  congr 1
  · have h : ∀ i, ∑ j, lineSin i (f j) = ∑ j, (c j : ℝ) * lineSin i j :=
      fun i => hf (lineSin i)
    simp_rw [h]
    rw [hf (fun i => ∑ j, (c j : ℝ) * lineSin i j)]
    simp [mul_sum, mul_assoc, lineSin]
  · have h : dot (pathVertex m) (∑ i, stepDir (f i)) =
        ∑ i, dot (pathVertex m) (stepDir (f i)) := by
      simp [dot, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_add_distrib]
    rw [h]
    simp_rw [pathVertex_proj]
    rw [hf (fun i => radius m * projSin i)]
    simp [mul_assoc, projSin]

end EvenHulls
