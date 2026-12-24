module

public import EvenHulls.CutsFan

@[expose] public section
noncomputable section
namespace EvenHulls.Fan
open Set MeasureTheory

def travel (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, |f (i+1) - f i|

theorem travel_change (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    |f j - f i| ≤ travel f j - travel f i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have he : travel f (j+1) = travel f j + |f (j+1) - f j| := Finset.sum_range_succ _ _
    rw [he]
    linarith [abs_sub_le (f (j+1)) (f j) (f i)]

theorem closed_change {f : ℕ → ℝ} {n i j : ℕ} (hc : f n = f 0) (hi : i ≤ n) (hj : j ≤ n) :
    f j - f i ≤ travel f n / 2 := by
  have aux : ∀ a b, a ≤ b → b ≤ n → |f b-f a| ≤ travel f n / 2 := by
    intro a b hab hb
    have h1 := travel_change f (Nat.zero_le a)
    have h2 := travel_change f hb
    rw [hc] at h2
    have h3 := abs_sub_le (f b) (f 0) (f a)
    rw [abs_sub_comm (f b) (f 0), abs_sub_comm (f 0) (f a)] at h3
    rw [show travel f 0 = 0 by simp [travel]] at h1
    linarith [travel_change f hab]
  apply le_trans (le_abs_self _)
  rcases le_total i j with h|h
  · exact aux i j h hj
  · rw [abs_sub_comm]
    exact aux j i h hi

theorem width_upper {n : ℕ} {x d : ℕ → Point} (hn : 0 < n) (hc : x n = x 0)
    (hd : ∀ i < n, d i = x (i+1) - x i) (L : Point →ₗ[ℝ] ℝ) :
    volume.real (L '' convexHull ℝ (x '' Iio n)) ≤
      (∑ i ∈ Finset.range n, |L (d i)|) / 2 := by
  let f := L ∘ x
  have hf := (finite_Iio n).image f
  have he : (f '' Iio n).Nonempty := ⟨f 0,0,hn,rfl⟩
  obtain ⟨a,ha⟩ := hf.isCompact.exists_isLeast he
  obtain ⟨b,hb⟩ := hf.isCompact.exists_isGreatest he
  have hu : f '' Iio n ⊆ Icc a b := fun z hz => ⟨ha.2 hz,hb.2 hz⟩
  rw [LinearMap.image_convexHull, ← image_comp]
  refine le_trans (measureReal_mono (convexHull_min hu (convex_Icc _ _))
    isCompact_Icc.measure_lt_top.ne) ?_
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (ha.2 hb.1))]
  obtain ⟨i,hi,rfl⟩ := ha.1
  obtain ⟨j,hj,rfl⟩ := hb.1
  refine le_trans (closed_change (f := f) (congrArg L hc) (le_of_lt hi) (le_of_lt hj)) (le_of_eq ?_)
  unfold travel
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [hd k (Finset.mem_range.mp hk),map_sub]
  rfl

theorem travel_valley {f : ℕ → ℝ} {n : ℕ}
    (hs : ∀ i j, i < j → j < n → f i < f (i+1) → f j ≤ f (j+1)) :
    ∃ k ≤ n, travel f n = f 0 - f k + (f n - f k) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [travel]⟩
  | succ n ih =>
    rcases le_or_gt (f n) (f (n+1)) with h|h
    · obtain ⟨k,hk,he⟩ := ih (fun i j hij hj => hs i j hij (by omega))
      refine ⟨k,by omega,?_⟩
      unfold travel at *
      rw [Finset.sum_range_succ,he,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · refine ⟨n+1,le_rfl,?_⟩
      rw [sub_self,add_zero,← Finset.sum_range_sub']
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hle : f (i+1) ≤ f i := by
        rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with rfl|hlt
        · exact h.le
        · exact le_of_not_gt (fun hg => h.not_ge (hs i n hlt (by omega) hg))
      rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]

theorem width_lower {n : ℕ} {x d : ℕ → Point}
    (hd : ∀ i < n, d i = x (i+1) - x i) (L : Point →ₗ[ℝ] ℝ)
    (hs : ∀ i j, i < j → j < n → 0 < L (d i) → 0 ≤ L (d j)) :
    ((∑ i ∈ Finset.range n, |L (d i)|) + |L (x n - x 0)|) / 2 ≤
      volume.real (L '' convexHull ℝ (x '' Iic n)) := by
  let f := L ∘ x
  have he : ∀ i < n, L (d i) = f (i+1) - f i := by
    intro i hi
    rw [hd i hi,map_sub]
    rfl
  have hstep : ∀ i j, i < j → j < n → f i < f (i+1) → f j ≤ f (j+1) := by
    intro i j hij hj h
    have h' := hs i j hij hj
    rw [he i (hij.trans hj), he j hj] at h'
    exact sub_nonneg.mp (h' (sub_pos.mpr h))
  obtain ⟨k,hk,ht⟩ := travel_valley hstep
  have hsum : (∑ i ∈ Finset.range n, |L (d i)|) = travel f n := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [he i (Finset.mem_range.mp hi)]
  rw [hsum,ht,map_sub,LinearMap.image_convexHull, ← image_comp]
  have hl : ∀ i ≤ n, f i - f k ≤ volume.real (convexHull ℝ (f '' Iic n)) := by
    intro i hi
    by_cases hki : f k ≤ f i
    · have hsub : Icc (f k) (f i) ⊆ convexHull ℝ (f '' Iic n) := by
        rw [← segment_eq_Icc hki]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ ⟨k,hk,rfl⟩) (subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
      have hm := measureReal_mono (μ := volume) hsub
        ((((finite_Iic n).image f).isCompact_convexHull ℝ).measure_lt_top.ne)
      rwa [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hki)] at hm
    · exact le_trans (sub_nonpos.mpr (le_of_not_ge hki)) measureReal_nonneg
  change (_ + |f n - f 0|) / 2 ≤ volume.real (convexHull ℝ (f '' Iic n))
  rcases le_total (f 0) (f n) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hl n le_rfl]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hl 0 (Nat.zero_le n)]

def normal (v : Point) : Point →ₗ[ℝ] ℝ :=
  v.1 • LinearMap.snd ℝ ℝ ℝ - v.2 • LinearMap.fst ℝ ℝ ℝ

@[simp] theorem normal_eval (v x : Point) : normal v x = det v x := rfl

end EvenHulls.Fan

