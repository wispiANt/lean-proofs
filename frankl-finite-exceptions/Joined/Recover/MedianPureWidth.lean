module

public import Joined.Recover.MedianWeights
public import Joined.Recover.NearbyNoise

@[expose] public section

open Finset

namespace Window.Recover

/-- The last pure width at or below a prefix, and the rounding error. -/
theorem pure_width_below {a : Parameters} {m : ℕ}
    (hr : 0 < a.r) (ht : a.t ≤ m) (hm : m < a.n) (hn : a.n ≤ a.r*a.d) :
    ∃ J ∈ feasibleWidths a, width a J ≤ m ∧ m < width a J+a.r ∧ width a J < a.n := by
  let J := (m-a.t)/a.r
  have hdiv := Nat.div_mul_le_self (m-a.t) a.r
  have hdiv' := Nat.lt_mul_div_succ (m-a.t) hr
  have h₁ : width a J ≤ m := by
    change a.t+a.r*((m-a.t)/a.r) ≤ m
    rw [Nat.mul_comm a.r]
    omega
  have h₂ : m < width a J+a.r := by
    change m < a.t+a.r*((m-a.t)/a.r)+a.r
    rw [Nat.mul_add,Nat.mul_one] at hdiv'
    omega
  have hJ : J ≤ a.d := by
    by_contra! h
    have hmJ := Nat.mul_le_mul_left a.r h.le
    change a.t+a.r*J ≤ m at h₁
    omega
  exact ⟨J,mem_filter.mpr ⟨mem_range.mpr (by omega),h₁.trans hm.le⟩,h₁,h₂,h₁.trans_lt hm⟩

/-- Recenter the nearby-class test after moving the reference index. -/
theorem nearbyClass_recenter {a : Parameters} {B C : ℝ} {J K : ℕ} {X : Row a.n}
    (h : nearbyClass a B J X) (hJK : |(J : ℝ)-K| ≤ C/a.ϑ^2) :
    nearbyClass a (B+C) K X := by
  obtain ⟨j,hj,hjJ,he⟩ := h
  refine ⟨j,hj,?_,he⟩
  exact ((abs_sub_le (j : ℝ) J K).trans (add_le_add hjJ hJK)).trans_eq
    (by rw [add_div])

/-- The cut selected by the median stays in the local window when the
original reference is in the smaller window and the grid is short. -/
theorem median_pure_width_local {a : Parameters} {J m R : ℕ} {ρ : ℝ}
    (hr : 0 < a.r) (ht : a.t ≤ m) (hm : m < a.n) (hn : a.n ≤ a.r*a.d)
    (hCenter : |(width a J : ℝ)-a.w| ≤ 2*ρ*a.w)
    (hGrid : |(m : ℝ)-width a J| ≤ R) (hScale : (R : ℝ)+a.r ≤ ρ*a.w) :
    ∃ K, InLocalWindow a ρ K ∧ width a K ≤ m ∧ m < width a K+a.r ∧ width a K < a.n ∧
      |(width a K : ℝ)-width a J| ≤ (R : ℝ)+a.r := by
  obtain ⟨K,hK,hle,hlt,hN⟩ := pure_width_below hr ht hm hn
  have hA : |(width a K : ℝ)-m| ≤ a.r := by
    have hle' : (width a K : ℝ) ≤ m := by exact_mod_cast hle
    have hlt' : (m : ℝ) ≤ (width a K : ℝ)+a.r := by exact_mod_cast hlt.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle')]
    linarith only [hlt']
  have hB := (abs_sub_le (width a K : ℝ) m (width a J)).trans (add_le_add hA hGrid)
  have hB' : |(width a K : ℝ)-width a J| ≤ (R : ℝ)+a.r := hB.trans_eq (add_comm _ _)
  refine ⟨K,⟨hK,?_⟩,hle,hlt,hN,hB'⟩
  have hh := (abs_sub_le (width a K : ℝ) (width a J) a.w).trans (add_le_add hB' hCenter)
  refine hh.trans ?_
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hScale]

end Window.Recover
