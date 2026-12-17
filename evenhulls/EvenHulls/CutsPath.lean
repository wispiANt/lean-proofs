module

public import EvenHulls.CutsVariation
public import EvenHulls.CloneCenter

@[expose] public section
noncomputable section
namespace EvenHulls
open MeasureTheory Set

theorem pathArea_lower {s m : ℕ} {f : Fin s → Fin m} (hmono : Monotone f) :
    pathArea f ≤ volume.real (convexHull ℝ (pathCenter f '' Iic s)) := by
  let d := fun i : ℕ => pathCenter f (i+1) - pathCenter f i
  have hd : ∀ i < s, d i = pathCenter f (i+1) - pathCenter f i := fun _ _ => rfl
  have he : ∀ i : Fin s, d i = stepDir (f i) := fun i => pathCenter_next f i
  have hn : ∀ i j, i < j → j < s → 0 ≤ det (d i) (d j) := by
    intro i j hij hj
    rw [he ⟨i,hij.trans hj⟩, he ⟨j,hj⟩]
    exact step_det_nn (hmono (show (⟨i,hij.trans hj⟩ : Fin s) ≤ ⟨j,hj⟩ from hij.le))
  refine le_trans (le_of_eq ?_) (Fan.sorted_lower d hd hn)
  unfold pathArea
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [gap_det_prefix (pathCenter f) d (d i) i (fun j hj => hd j (hj.trans i.isLt)), he i,
    pathCenter_zero]
  simp [det]

theorem pathArea_range_lower {s m : ℕ} {f : Fin s → Fin m} (hmono : Monotone f) :
    pathArea f ≤ volume.real (convexHull ℝ (range fun i : Fin (s+1) => pathCenter f i)) := by
  have he : (range fun i : Fin (s+1) => pathCenter f i) = pathCenter f '' Iic s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
  rw [he]
  exact pathArea_lower hmono

namespace Fan

theorem ordered_sign {m : ℕ} (L : Point →ₗ[ℝ] ℝ)
    {u i j : Fin m} (hui : u ≤ i) (hij : i ≤ j)
    (hu : L (stepDir u) ≤ 0) (hi : 0 < L (stepDir i)) :
    0 ≤ L (stepDir j) := by
  have hlt : u < i := lt_of_le_of_ne hui (by rintro rfl; exact hi.not_ge hu)
  have hp : 0 < det (stepDir u) (stepDir i) := by
    rw [step_det]
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)) (by positivity)
    · have h' : (i.val : ℝ) < m := by exact_mod_cast i.isLt
      have hh : (i.val : ℝ) - u.val < m := by linarith [Nat.cast_nonneg (α := ℝ) u.val]
      exact (mul_lt_mul_of_pos_right hh (by positivity : 0 < Real.pi / m)).trans_eq
        (by field_simp)
  have id (a b c : Point) : det a c • b = det a b • c + det b c • a := by
    ext <;> simp [det] <;> ring
  have h := congrArg L (id (stepDir u) (stepDir i) (stepDir j))
  simp only [map_add,map_smul,smul_eq_mul] at h
  by_contra! hn
  linarith only [h,mul_neg_of_pos_of_neg hp hn,
    mul_nonpos_of_nonneg_of_nonpos (step_det_nn hij) hu,
    mul_nonneg (step_det_nn (hui.trans hij)) hi.le]

theorem path_width_lower {s m : ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (L : Point →ₗ[ℝ] ℝ) :
    ((∑ i, |L (stepDir (f i))|) + |L (pathCenter f s)|) / 2 ≤
      volume.real (L '' convexHull ℝ (pathCenter f '' Iic s)) := by
  let d := fun i : ℕ => pathCenter f (i+1) - pathCenter f i
  have hd : ∀ i < s, d i = pathCenter f (i+1) - pathCenter f i := fun _ _ => rfl
  have he : ∀ i : Fin s, d i = stepDir (f i) := fun i => pathCenter_next f i
  have aux (T : Point →ₗ[ℝ] ℝ) (hT : ∀ i : Fin s, i.val = 0 → T (stepDir (f i)) ≤ 0) :
      ((∑ i, |T (stepDir (f i))|) + |T (pathCenter f s)|) / 2 ≤
        volume.real (T '' convexHull ℝ (pathCenter f '' Iic s)) := by
    have hs : ∀ i j, i < j → j < s → 0 < T (d i) → 0 ≤ T (d j) := by
      intro i j hij hj
      rw [he ⟨i,hij.trans hj⟩,he ⟨j,hj⟩]
      exact ordered_sign T
        (hmono (show (⟨0,by omega⟩ : Fin s) ≤ ⟨i,hij.trans hj⟩ from Nat.zero_le i))
        (hmono (show (⟨i,hij.trans hj⟩ : Fin s) ≤ ⟨j,hj⟩ from hij.le)) (hT _ rfl)
    have h := width_lower hd T hs
    rw [← Fin.sum_univ_eq_sum_range,pathCenter_zero,sub_zero] at h
    simpa only [he] using h
  by_cases h : ∀ i : Fin s, i.val = 0 → L (stepDir (f i)) ≤ 0
  · exact aux L h
  push Not at h
  obtain ⟨i,hi,hpos⟩ := h
  have hn := aux (-L) (fun j hj => by
    rw [show j = i from Fin.ext (hj.trans hi.symm)]
    exact neg_nonpos.mpr hpos.le)
  have ht (S : Set Point) : volume.real ((-L) '' S) = volume.real (L '' S) := by
    let R : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
    have he' : (-L) '' S = R '' (L '' S) := by rw [image_image]; rfl
    rw [he',measureReal_def, Measure.addHaar_image_linearMap]
    simp [R,measureReal_def]
  rw [ht] at hn
  simpa only [LinearMap.neg_apply, abs_neg] using hn

end Fan
end EvenHulls

