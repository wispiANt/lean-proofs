module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR08

def e0_k2_m00_num : List ℤ := [1]
def e0_k2_m00_den : List ℤ := [1]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_k2_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m00_num t ∧ 0 < uni e0_k2_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m00_num t ∧ 0 < uni e0_k2_m00_den t := by
  constructor
  · exact ray_pos e0_k2_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m00_den (3) (by decide +kernel) t hl

def e0_k2_m01_num : List ℤ := [3482, 5121, 1845]
def e0_k2_m01_den : List ℤ := [3192, 4752, 1728]

theorem e0_k2_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m01_num t ∧ 0 < uni e0_k2_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m01_num t ∧ 0 < uni e0_k2_m01_den t := by
  constructor
  · exact ray_pos e0_k2_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m01_den (3) (by decide +kernel) t hl

def e0_k2_m02_num : List ℤ := [838, 1185, 414]
def e0_k2_m02_den : List ℤ := [1216, 1680, 576]

theorem e0_k2_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m02_num t ∧ 0 < uni e0_k2_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m02_num t ∧ 0 < uni e0_k2_m02_den t := by
  constructor
  · exact ray_pos e0_k2_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m02_den (3) (by decide +kernel) t hl

def e0_k2_m04_num : List ℤ := [614, 801, 261]
def e0_k2_m04_den : List ℤ := [684, 888, 288]

theorem e0_k2_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m04_num t ∧ 0 < uni e0_k2_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m04_num t ∧ 0 < uni e0_k2_m04_den t := by
  constructor
  · exact ray_pos e0_k2_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m04_den (3) (by decide +kernel) t hl

def e0_k2_m08_num : List ℤ := [8506, 11499, 3870]
def e0_k2_m08_den : List ℤ := [7296, 10080, 3456]

theorem e0_k2_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m08_num t ∧ 0 < uni e0_k2_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m08_num t ∧ 0 < uni e0_k2_m08_den t := by
  constructor
  · exact ray_pos e0_k2_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m08_den (3) (by decide +kernel) t hl

def e0_k2_m03_num : List ℤ := [19918, 44661, 33174, 8154]
def e0_k2_m03_den : List ℤ := [25536, 57168, 42336, 10368]

theorem e0_k2_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m03_num t ∧ 0 < uni e0_k2_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m03_num t ∧ 0 < uni e0_k2_m03_den t := by
  constructor
  · exact ray_pos e0_k2_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m03_den (3) (by decide +kernel) t hl

def e0_k2_m05_num : List ℤ := [9466, 20269, 14355, 3366]
def e0_k2_m05_den : List ℤ := [9576, 20640, 14688, 3456]

theorem e0_k2_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m05_num t ∧ 0 < uni e0_k2_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m05_num t ∧ 0 < uni e0_k2_m05_den t := by
  constructor
  · exact ray_pos e0_k2_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m05_den (3) (by decide +kernel) t hl

def e0_k2_m09_num : List ℤ := [1126, 1761, 684]
def e0_k2_m09_den : List ℤ := [896, 1440, 576]

theorem e0_k2_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m09_num t ∧ 0 < uni e0_k2_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m09_num t ∧ 0 < uni e0_k2_m09_den t := by
  constructor
  · exact ray_pos e0_k2_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m09_den (3) (by decide +kernel) t hl

def e0_k2_m06_num : List ℤ := [338, 495, 180]
def e0_k2_m06_den : List ℤ := [576, 816, 288]

theorem e0_k2_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m06_num t ∧ 0 < uni e0_k2_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m06_num t ∧ 0 < uni e0_k2_m06_den t := by
  constructor
  · exact ray_pos e0_k2_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m06_den (3) (by decide +kernel) t hl

def e0_k2_m10_num : List ℤ := [6238, 8529, 2898]
def e0_k2_m10_den : List ℤ := [7296, 10080, 3456]

theorem e0_k2_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m10_num t ∧ 0 < uni e0_k2_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m10_num t ∧ 0 < uni e0_k2_m10_den t := by
  constructor
  · exact ray_pos e0_k2_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m10_den (3) (by decide +kernel) t hl

def e0_k2_m12_num : List ℤ := [23278, 47045, 31656, 7092]
def e0_k2_m12_den : List ℤ := [21888, 44832, 30528, 6912]

theorem e0_k2_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m12_num t ∧ 0 < uni e0_k2_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m12_num t ∧ 0 < uni e0_k2_m12_den t := by
  constructor
  · exact ray_pos e0_k2_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m12_den (3) (by decide +kernel) t hl

def e0_k2_m07_num : List ℤ := [51914, 151475, 165120, 79686, 14364]
def e0_k2_m07_den : List ℤ := [76608, 222576, 241344, 115776, 20736]

theorem e0_k2_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m07_num t ∧ 0 < uni e0_k2_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m07_num t ∧ 0 < uni e0_k2_m07_den t := by
  constructor
  · exact ray_pos e0_k2_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m07_den (3) (by decide +kernel) t hl

def e0_k2_m11_num : List ℤ := [16102, 35505, 25920, 6264]
def e0_k2_m11_den : List ℤ := [17024, 38112, 28224, 6912]

theorem e0_k2_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m11_num t ∧ 0 < uni e0_k2_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m11_num t ∧ 0 < uni e0_k2_m11_den t := by
  constructor
  · exact ray_pos e0_k2_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m11_den (3) (by decide +kernel) t hl

def e0_k2_m13_num : List ℤ := [176866, 506415, 541530, 256392, 45360]
def e0_k2_m13_den : List ℤ := [153216, 445152, 482688, 231552, 41472]

theorem e0_k2_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m13_num t ∧ 0 < uni e0_k2_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m13_num t ∧ 0 < uni e0_k2_m13_den t := by
  constructor
  · exact ray_pos e0_k2_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m13_den (3) (by decide +kernel) t hl

def e0_k2_m14_num : List ℤ := [16474, 33599, 22800, 5148]
def e0_k2_m14_den : List ℤ := [21888, 44832, 30528, 6912]

theorem e0_k2_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m14_num t ∧ 0 < uni e0_k2_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m14_num t ∧ 0 < uni e0_k2_m14_den t := by
  constructor
  · exact ray_pos e0_k2_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m14_den (3) (by decide +kernel) t hl

def e0_k2_m15_num : List ℤ := [6802, 15255, 11358, 2808]
def e0_k2_m15_den : List ℤ := [8064, 18336, 13824, 3456]

theorem e0_k2_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k2_m15_num t ∧ 0 < uni e0_k2_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k2_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k2_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k2_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k2_m15_num t ∧ 0 < uni e0_k2_m15_den t := by
  constructor
  · exact ray_pos e0_k2_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k2_m15_den (3) (by decide +kernel) t hl

def e0_stable_m00_num : List (List ℤ) := [[9], [-8], [2]]
def e0_stable_m00_den : List (List ℤ) := [[1]]

theorem e0_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[1218504, 8881944, 24421932, 33120603, 23687559, 8565021, 1234197], [-1384244, -9919416, -26625474, -34942563, -23928696, -8188371, -1102248], [558584, 3899889, 10077201, 12518388, 7925850, 2430000, 279936], [-81874, -540357, -1280574, -1381590, -681696, -124416], [3376, 20223, 41985, 35856, 10368], [6, 57, 72]]
def e0_stable_m01_den : List (List ℤ) := [[140448, 1028064, 2824488, 3814128, 2713176, 975888, 139968], [-35568, -239976, -577872, -635256, -324000, -62208], [1824, 11184, 22752, 18576, 5184]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[80508, 559802, 1359453, 1483524, 749871, 143370], [-81656, -561927, -1335084, -1414287, -692496, -128304], [25146, 170482, 389517, 389844, 179280, 31104], [-1618, -10617, -20352, -14256, -3456], [12, 114, 144]]
def e0_stable_m02_den : List (List ℤ) := [[8512, 57664, 139728, 154944, 79920, 15552], [-608, -3728, -7584, -6192, -1728]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[102456, 792936, 2412432, 3728727, 3092499, 1305153, 219429], [-52108, -445900, -1528938, -2643885, -2407968, -1090341, -192456], [-12160, -53411, -6603, 241596, 394362, 231984, 46656], [9086, 58289, 135654, 142470, 65232, 10368], [-460, -2541, -5703, -5616, -1728], [-6, -57, -72]]
def e0_stable_m04_den : List (List ℤ) := [[10640, 84848, 261156, 403272, 332316, 139320, 23328], [3496, 23260, 54792, 58356, 28512, 5184], [-304, -1864, -3792, -3096, -864]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[880152, 7368816, 23826924, 38531133, 33091254, 14380011, 2482974], [-403636, -4032012, -15258078, -27962334, -26348004, -12220470, -2204496], [-169220, -766557, -261180, 2831058, 4692492, 2760480, 559872], [116014, 757110, 1716552, 1721412, 772416, 124416], [-7522, -46701, -94122, -75168, -20736], [12, 114, 144]]
def e0_stable_m08_den : List (List ℤ) := [[102144, 845184, 2714688, 4374432, 3748032, 1625184, 279936], [43776, 290304, 680256, 718848, 347328, 62208], [-3648, -22368, -45504, -37152, -10368]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[2565708, 19181346, 52941465, 71013348, 49987125, 17792946, 2529630], [-3058792, -22442451, -59986620, -77028597, -51423336, -17201970, -2274480], [1273210, 9096690, 23134203, 27643680, 16810092, 4984416, 559872], [-196562, -1344243, -3085452, -3100788, -1430784, -248832], [9560, 63390, 121878, 85536, 20736], [-60, -570, -720]]
def e0_stable_m03_den : List (List ℤ) := [[280896, 2056128, 5648976, 7628256, 5426352, 1951776, 279936], [-71136, -479952, -1155744, -1270512, -648000, -124416], [3648, 22368, 45504, 37152, 10368]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[6534456, 53895864, 180550116, 320920029, 327444687, 191994057, 60032421, 7746354], [-4462396, -38880672, -139262742, -263229507, -281487636, -169697835, -53479440, -6823440], [-174720, 1294527, 15273405, 45817164, 62155998, 42017130, 13658544, 1679616], [718322, 4630155, 10792098, 11199978, 4687632, 256608, -186624], [-133044, -837957, -2011815, -2238138, -1091232, -186624], [4610, 22545, 55296, 62640, 20736], [84, 798, 1008]]
def e0_stable_m05_den : List (List ℤ) := [[702240, 5983008, 20290824, 36017568, 36450648, 21158496, 6555168, 839808], [103056, 642840, 1319760, 984744, -5184, -303264, -93312], [-62016, -413088, -974880, -1041120, -510624, -93312], [3648, 22368, 45504, 37152, 10368]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[163464, 1349856, 4303140, 6846615, 5761152, 2435265, 405324], [-103628, -961948, -3405258, -5860980, -5170500, -2215188, -361584], [-17588, -10239, 399666, 1203426, 1321488, 601344, 93312], [27234, 160508, 304860, 213120, 30240, -10368], [-5290, -31347, -60444, -44928, -10368], [248, 1364, 2256, 1152]]
def e0_stable_m09_den : List (List ℤ) := [[19712, 161408, 510912, 807264, 673920, 282528, 46656], [4864, 27904, 48960, 25920, -5184, -5184], [-2240, -13472, -26496, -20448, -5184], [128, 704, 1152, 576]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[22596, 164638, 443607, 560430, 333261, 74844], [-12688, -101765, -307272, -431541, -278640, -66096], [-2554, -8996, 9603, 55872, 54864, 15552], [2150, 12621, 23424, 16272, 3456], [-136, -748, -1200, -576]]
def e0_stable_m06_den : List (List ℤ) := [[2240, 16448, 44592, 56736, 34128, 7776], [736, 4432, 8736, 6768, 1728], [-64, -352, -576, -288]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[926952, 7928928, 25784604, 41433687, 35060850, 14971473, 2544210], [-477292, -4737396, -17641854, -31538322, -28757592, -12923226, -2274480], [-178652, -806331, -106596, 3371058, 5081940, 2838240, 559872], [130738, 863922, 1893780, 1788156, 772416, 124416], [-9790, -64083, -121446, -83808, -20736], [84, 798, 1008]]
def e0_stable_m10_den : List (List ℤ) := [[102144, 845184, 2714688, 4374432, 3748032, 1625184, 279936], [43776, 290304, 680256, 718848, 347328, 62208], [-3648, -22368, -45504, -37152, -10368]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[4722168, 44013696, 168434748, 344848617, 408670596, 280227843, 102841488, 15580188], [-22868, -5899380, -46420038, -144337896, -227071836, -190712232, -81047304, -13646880], [-1747548, -13516113, -38976750, -49402170, -19100448, 14252436, 14440032, 3359232], [159742, 2287296, 10817172, 22623192, 22883472, 10746432, 1866240], [193410, 1227783, 2755656, 2689092, 1062720, 124416], [-11720, -67440, -149256, -140832, -41472], [-120, -1140, -1440]]
def e0_stable_m12_den : List (List ℤ) := [[510720, 4838784, 18644544, 38160288, 44986752, 30614112, 11150784, 1679616], [423168, 3404544, 10572480, 16424640, 13545792, 5645376, 933120], [69312, 446880, 998784, 978912, 419904, 62208], [-7296, -44736, -91008, -74304, -20736]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[13712412, 115651218, 390092985, 690286374, 696582261, 402974676, 124348446, 15860124], [-10118912, -89686347, -319630356, -593046117, -618441804, -363591666, -112137696, -14066784], [-149838, 4802628, 39755943, 108260712, 137613492, 88756236, 27923616, 3359232], [1584658, 10339605, 23341104, 22779900, 8929440, 357696, -373248], [-317676, -2071404, -4745034, -4854924, -2234304, -373248], [14476, 87126, 177984, 147744, 41472], [24, 228, 288]]
def e0_stable_m07_den : List (List ℤ) := [[1404480, 11966016, 40581648, 72035136, 72901296, 42316992, 13110336, 1679616], [206112, 1285680, 2639520, 1969488, -10368, -606528, -186624], [-124032, -826176, -1949760, -2082240, -1021248, -186624], [7296, 44736, 91008, 74304, 20736]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[3277416, 29756176, 106256316, 196281423, 204648228, 121511745, 38331792, 4986360], [-2270204, -22627676, -87699678, -172036260, -185871456, -111924828, -35155296, -4478976], [-319652, -100043, 9547230, 32334246, 43663752, 28815912, 9191232, 1119744], [577722, 3824068, 8478840, 7946784, 3005856, 114048, -124416], [-118642, -798551, -1777704, -1709784, -753408, -124416], [6488, 43132, 81984, 56448, 13824], [-48, -456, -576]]
def e0_stable_m11_den : List (List ℤ) := [[374528, 3303296, 11644224, 21468960, 22491648, 13455072, 4276800, 559872], [92416, 588544, 1265088, 1080000, 212544, -160704, -62208], [-42560, -282848, -665088, -706464, -343872, -62208], [2432, 14912, 30336, 24768, 6912]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[16707576, 164247120, 677873244, 1540387377, 2111010282, 1786662927, 911809386, 256660488, 30548016], [-2985604, -47856620, -278427462, -811938726, -1338090300, -1296327078, -727664472, -218011824, -26873856], [-6110708, -46773649, -132416184, -155304918, -14862204, 139957632, 134443152, 50108544, 6718464], [1681414, 16990174, 67625376, 133510068, 139145040, 74866032, 18631296, 1492992], [583238, 3264695, 5303442, 501480, -5789232, -4541184, -995328], [-164820, -1040846, -2440152, -2575440, -1140480, -165888], [6720, 35600, 84336, 88704, 27648], [96, 912, 1152]]
def e0_stable_m13_den : List (List ℤ) := [[1872640, 18763648, 78040896, 177210144, 241272000, 202225248, 102114432, 28460160, 3359232], [1211136, 10103808, 33145152, 55928448, 52526016, 27381888, 7278336, 746496], [-27968, -492512, -2492352, -5362848, -5533056, -2695680, -497664], [-72960, -476544, -1089024, -1107072, -504576, -82944], [4864, 29824, 60672, 49536, 13824]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[4956168, 47095056, 181583820, 371107467, 435933900, 295002729, 106696440, 15947604], [-297548, -8748012, -58655862, -170715384, -256636512, -207500616, -85491288, -14066784], [-1942020, -15182343, -43210026, -52926642, -18732384, 15572412, 14766624, 3359232], [214498, 2830152, 12653352, 25100280, 24062832, 10901952, 1866240], [211518, 1340889, 2869200, 2615436, 1010880, 124416], [-15896, -98352, -195480, -152928, -41472], [24, 228, 288]]
def e0_stable_m14_den : List (List ℤ) := [[510720, 4838784, 18644544, 38160288, 44986752, 30614112, 11150784, 1679616], [423168, 3404544, 10572480, 16424640, 13545792, 5645376, 933120], [69312, 446880, 998784, 978912, 419904, 62208], [-7296, -44736, -91008, -74304, -20736]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[924504, 8679968, 33057348, 66646305, 77038830, 51099903, 18015534, 2606904], [-218356, -3067628, -15839154, -40029678, -54582552, -40624902, -15400368, -2309472], [-349508, -2483101, -5964012, -4607442, 2865132, 6439176, 3367008, 559872], [105886, 996334, 3489996, 5617620, 4250880, 1363392, 124416], [32270, 156131, 149910, -157464, -264384, -82944], [-10116, -58766, -107472, -72288, -13824], [528, 2904, 4704, 2304]]
def e0_stable_m15_den : List (List ℤ) := [[98560, 925312, 3523008, 7101792, 8213184, 5456160, 1928448, 279936], [63744, 491520, 1434048, 2037888, 1477440, 508032, 62208], [-1472, -24992, -115392, -209376, -158976, -41472], [-3840, -22656, -43008, -31104, -6912], [256, 1408, 2304, 1152]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_k2_m00_num : List ℤ := [3]
def e1_k2_m00_den : List ℤ := [2]

theorem e1_k2_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m00_num t ∧ 0 < uni e1_k2_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m00_num t ∧ 0 < uni e1_k2_m00_den t := by
  constructor
  · exact ray_pos e1_k2_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m00_den (3) (by decide +kernel) t hl

def e1_k2_m01_num : List ℤ := [3099, 4985, 1914]
def e1_k2_m01_den : List ℤ := [1824, 2976, 1152]

theorem e1_k2_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m01_num t ∧ 0 < uni e1_k2_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m01_num t ∧ 0 < uni e1_k2_m01_den t := by
  constructor
  · exact ray_pos e1_k2_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m01_den (3) (by decide +kernel) t hl

def e1_k2_m02_num : List ℤ := [634, 933, 333]
def e1_k2_m02_den : List ℤ := [532, 792, 288]

theorem e1_k2_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m02_num t ∧ 0 < uni e1_k2_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m02_num t ∧ 0 < uni e1_k2_m02_den t := by
  constructor
  · exact ray_pos e1_k2_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m02_den (3) (by decide +kernel) t hl

def e1_k2_m04_num : List ℤ := [2203, 2733, 846]
def e1_k2_m04_den : List ℤ := [1520, 1872, 576]

theorem e1_k2_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m04_num t ∧ 0 < uni e1_k2_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m04_num t ∧ 0 < uni e1_k2_m04_den t := by
  constructor
  · exact ray_pos e1_k2_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m04_den (3) (by decide +kernel) t hl

def e1_k2_m08_num : List ℤ := [2098, 2717, 879]
def e1_k2_m08_den : List ℤ := [1368, 1776, 576]

theorem e1_k2_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m08_num t ∧ 0 < uni e1_k2_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m08_num t ∧ 0 < uni e1_k2_m08_den t := by
  constructor
  · exact ray_pos e1_k2_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m08_den (3) (by decide +kernel) t hl

def e1_k2_m03_num : List ℤ := [17757, 43433, 34812, 9108]
def e1_k2_m03_den : List ℤ := [12768, 31776, 25920, 6912]

theorem e1_k2_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m03_num t ∧ 0 < uni e1_k2_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m03_num t ∧ 0 < uni e1_k2_m03_den t := by
  constructor
  · exact ray_pos e1_k2_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m03_den (3) (by decide +kernel) t hl

def e1_k2_m05_num : List ℤ := [15033, 33310, 23967, 5634]
def e1_k2_m05_den : List ℤ := [9120, 20352, 14688, 3456]

theorem e1_k2_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m05_num t ∧ 0 < uni e1_k2_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m05_num t ∧ 0 < uni e1_k2_m05_den t := by
  constructor
  · exact ray_pos e1_k2_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m05_den (3) (by decide +kernel) t hl

def e1_k2_m09_num : List ℤ := [499, 819, 324]
def e1_k2_m09_den : List ℤ := [288, 480, 192]

theorem e1_k2_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m09_num t ∧ 0 < uni e1_k2_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m09_num t ∧ 0 < uni e1_k2_m09_den t := by
  constructor
  · exact ray_pos e1_k2_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m09_den (3) (by decide +kernel) t hl

def e1_k2_m06_num : List ℤ := [639, 927, 324]
def e1_k2_m06_den : List ℤ := [560, 816, 288]

theorem e1_k2_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m06_num t ∧ 0 < uni e1_k2_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m06_num t ∧ 0 < uni e1_k2_m06_den t := by
  constructor
  · exact ray_pos e1_k2_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m06_den (3) (by decide +kernel) t hl

def e1_k2_m10_num : List ℤ := [11734, 25049, 17613, 4086]
def e1_k2_m10_den : List ℤ := [9576, 20640, 14688, 3456]

theorem e1_k2_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m10_num t ∧ 0 < uni e1_k2_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m10_num t ∧ 0 < uni e1_k2_m10_den t := by
  constructor
  · exact ray_pos e1_k2_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m10_den (3) (by decide +kernel) t hl

def e1_k2_m12_num : List ℤ := [20287, 38621, 24480, 5166]
def e1_k2_m12_den : List ℤ := [13680, 25968, 16416, 3456]

theorem e1_k2_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m12_num t ∧ 0 < uni e1_k2_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m12_num t ∧ 0 < uni e1_k2_m12_den t := by
  constructor
  · exact ray_pos e1_k2_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m12_den (3) (by decide +kernel) t hl

def e1_k2_m07_num : List ℤ := [85551, 261280, 294981, 145872, 26676]
def e1_k2_m07_den : List ℤ := [63840, 197184, 224928, 112320, 20736]

theorem e1_k2_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m07_num t ∧ 0 < uni e1_k2_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m07_num t ∧ 0 < uni e1_k2_m07_den t := by
  constructor
  · exact ray_pos e1_k2_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m07_den (3) (by decide +kernel) t hl

def e1_k2_m11_num : List ℤ := [54559, 169689, 195582, 99000, 18576]
def e1_k2_m11_den : List ℤ := [38304, 120864, 141312, 72576, 13824]

theorem e1_k2_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m11_num t ∧ 0 < uni e1_k2_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m11_num t ∧ 0 < uni e1_k2_m11_den t := by
  constructor
  · exact ray_pos e1_k2_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m11_den (3) (by decide +kernel) t hl

def e1_k2_m13_num : List ℤ := [46019, 132528, 141069, 65952, 11448]
def e1_k2_m13_den : List ℤ := [27360, 79296, 84768, 39744, 6912]

theorem e1_k2_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m13_num t ∧ 0 < uni e1_k2_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m13_num t ∧ 0 < uni e1_k2_m13_den t := by
  constructor
  · exact ray_pos e1_k2_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m13_den (3) (by decide +kernel) t hl

def e1_k2_m14_num : List ℤ := [112489, 308777, 315318, 142110, 23868]
def e1_k2_m14_den : List ℤ := [95760, 263856, 270720, 122688, 20736]

theorem e1_k2_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m14_num t ∧ 0 < uni e1_k2_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m14_num t ∧ 0 < uni e1_k2_m14_den t := by
  constructor
  · exact ray_pos e1_k2_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m14_den (3) (by decide +kernel) t hl

def e1_k2_m15_num : List ℤ := [13847, 42738, 48825, 24462, 4536]
def e1_k2_m15_den : List ℤ := [10080, 31488, 36384, 18432, 3456]

theorem e1_k2_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k2_m15_num t ∧ 0 < uni e1_k2_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k2_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k2_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k2_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k2_m15_num t ∧ 0 < uni e1_k2_m15_den t := by
  constructor
  · exact ray_pos e1_k2_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k2_m15_den (3) (by decide +kernel) t hl

def e1_stable_m00_num : List (List ℤ) := [[11], [-12], [4]]
def e1_stable_m00_den : List (List ℤ) := [[2]]

theorem e1_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[277464, 1859598, 4491729, 4991166, 2584467, 504954], [-313306, -2095326, -5043924, -5568345, -2850876, -548208], [119601, 793194, 1885113, 2039256, 1012176, 186624], [-6836, -41223, -85284, -72144, -20736], [-12, -114, -144]]
def e1_stable_m01_den : List (List ℤ) := [[51072, 345984, 838368, 929664, 479520, 93312], [-3648, -22368, -45504, -37152, -10368]]

theorem e1_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[124568, 961004, 2699310, 3659445, 2592783, 926397, 131949], [-184152, -1380258, -3730881, -4828194, -3245076, -1093257, -145800], [93612, 679607, 1746606, 2112804, 1307070, 397872, 46656], [-16079, -111116, -255558, -257094, -118800, -20736], [833, 5583, 10653, 7344, 1728], [-6, -57, -72]]
def e1_stable_m02_den : List (List ℤ) := [[23408, 171344, 470748, 635688, 452196, 162648, 23328], [-5928, -39996, -96312, -105876, -54000, -10368], [304, 1864, 3792, 3096, 864]]

theorem e1_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[168840, 1248330, 3620781, 5334111, 4227471, 1713717, 278478], [-118974, -932758, -2927325, -4677273, -3987522, -1715418, -291600], [461, 56637, 377481, 908640, 995868, 500256, 93312], [16953, 109297, 254910, 268524, 125280, 20736], [-944, -5253, -11658, -11232, -3456], [-12, -114, -144]]
def e1_stable_m04_den : List (List ℤ) := [[25536, 198528, 592176, 884016, 704592, 286416, 46656], [6688, 44656, 105792, 113616, 56160, 10368], [-608, -3728, -7584, -6192, -1728]]

theorem e1_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[316080, 2573232, 8030934, 12521871, 10396107, 4385907, 738477], [-255112, -2213292, -7390845, -12277116, -10756638, -4733883, -822312], [-3322, 154185, 1117350, 2715822, 2964762, 1489104, 279936], [52285, 343344, 787320, 804114, 370656, 62208], [-3749, -23265, -46935, -37584, -10368], [6, 57, 72]]
def e1_stable_m08_den : List (List ℤ) := [[63840, 509088, 1566936, 2419632, 1993896, 835920, 139968], [20976, 139560, 328752, 350136, 171072, 31104], [-1824, -11184, -22752, -18576, -5184]]

theorem e1_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[2951880, 22567050, 63211311, 85769064, 60913053, 21825288, 3117204], [-4267694, -31820802, -86078826, -111859623, -75576240, -25593732, -3429216], [2171567, 15713976, 40536423, 49418640, 30845448, 9471168, 1119744], [-371974, -2559417, -5920056, -6026184, -2820096, -497664], [18940, 125640, 241956, 171072, 41472], [-120, -1140, -1440]]
def e1_stable_m03_den : List (List ℤ) := [[561792, 4112256, 11297952, 15256512, 10852704, 3903552, 559872], [-142272, -959904, -2311488, -2541024, -1296000, -248832], [7296, 44736, 91008, 74304, 20736]]

theorem e1_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[1002744, 7349742, 21236859, 31280823, 24840189, 10098837, 1646082], [-677706, -5289486, -16662771, -26834031, -23086296, -10015974, -1714608], [2663, 331185, 2208555, 5342922, 5902308, 2985984, 559872], [98667, 634719, 1492524, 1591812, 749088, 124416], [-5240, -28383, -64998, -65664, -20736], [-84, -798, -1008]]
def e1_stable_m05_den : List (List ℤ) := [[153216, 1191168, 3553056, 5304096, 4227552, 1718496, 279936], [40128, 267936, 634752, 681696, 336960, 62208], [-3648, -22368, -45504, -37152, -10368]]

theorem e1_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[21880, 162598, 445857, 573876, 349623, 80676], [-16866, -135710, -405474, -566073, -369360, -89424], [-159, 11196, 70497, 142992, 115344, 31104], [3554, 21049, 40560, 30096, 6912], [-248, -1364, -2256, -1152]]
def e1_stable_m09_den : List (List ℤ) := [[4480, 32896, 89184, 113472, 68256, 15552], [1472, 8864, 17472, 13536, 3456], [-128, -704, -1152, -576]]

theorem e1_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[95112, 725082, 2113857, 3069153, 2363337, 921375, 142884], [-94542, -735878, -2203899, -3278097, -2559006, -996300, -151632], [16489, 153659, 553317, 947052, 801792, 318816, 46656], [10263, 60329, 109734, 68544, 4320, -5184], [-2694, -16027, -30468, -22176, -5184], [136, 748, 1200, 576]]
def e1_stable_m06_den : List (List ℤ) := [[14784, 113664, 333744, 488016, 378864, 149040, 23328], [1184, 6320, 9024, 432, -6048, -2592], [-1056, -6384, -12672, -9936, -2592], [64, 352, 576, 288]]

theorem e1_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[3351600, 30610056, 107755578, 194788071, 198533349, 115381989, 35694027, 4562082], [-3821504, -35166084, -125378649, -228991968, -234099396, -135269109, -41229324, -5143824], [627162, 7460841, 32789862, 69055470, 76628754, 45884718, 13961808, 1679616], [624481, 4137852, 9039168, 8157726, 2727432, -147744, -186624], [-167847, -1140627, -2553849, -2479410, -1106784, -186624], [10084, 67527, 127620, 86832, 20736], [-84, -798, -1008]]
def e1_stable_m10_den : List (List ℤ) := [[702240, 5983008, 20290824, 36017568, 36450648, 21158496, 6555168, 839808], [103056, 642840, 1319760, 984744, -5184, -303264, -93312], [-62016, -413088, -974880, -1041120, -510624, -93312], [3648, 22368, 45504, 37152, 10368]]

theorem e1_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[2322360, 20193318, 71897859, 136945809, 151287507, 97108389, 33566076, 4824522], [-766290, -8579130, -38491515, -89313111, -116294940, -85389228, -32874984, -5143824], [-652493, -4352781, -9780957, -6045516, 8568828, 15572898, 8713008, 1679616], [263167, 2333247, 8160678, 14141304, 12690432, 5559840, 933120], [85730, 548247, 1232676, 1206414, 489888, 62208], [-6010, -34860, -76248, -70416, -20736], [-60, -570, -720]]
def e1_stable_m12_den : List (List ℤ) := [[383040, 3437568, 12456144, 23919408, 26481168, 16978896, 5855328, 839808], [253536, 1981392, 5943744, 8912592, 7115040, 2884896, 466560], [31008, 201072, 453888, 452304, 199584, 31104], [-3648, -22368, -45504, -37152, -10368]]

theorem e1_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[10729512, 87903018, 286978077, 491191911, 480285369, 270031077, 81254340, 10138932], [-10359678, -86822130, -291496707, -512003349, -510095556, -289384812, -86925960, -10707552], [1806337, 17994585, 71667765, 143807454, 156458952, 92912508, 28110240, 3359232], [1136627, 7383717, 16433352, 15498432, 5428944, -264384, -373248], [-296350, -1941891, -4480164, -4634388, -2172096, -373248], [14524, 87468, 178488, 147744, 41472], [24, 228, 288]]
def e1_stable_m07_den : List (List ℤ) := [[1685376, 14022144, 46230624, 79663392, 78327648, 44268768, 13390272, 1679616], [134976, 805728, 1483776, 698976, -658368, -730944, -186624], [-120384, -803808, -1904256, -2045088, -1010880, -186624], [7296, 44736, 91008, 74304, 20736]]

theorem e1_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[4405880, 39909494, 140059797, 253143810, 258406335, 150534774, 46692936, 5983632], [-4867250, -44739918, -159838308, -293074677, -301131648, -174945744, -53599968, -6718464], [812317, 9673486, 42531309, 89839980, 100257696, 60431184, 18506880, 2239488], [805764, 5326197, 11701104, 10684656, 3627072, -186624, -248832], [-216268, -1465282, -3302472, -3245904, -1465344, -248832], [12784, 84896, 161952, 112896, 27648], [-96, -912, -1152]]
def e1_stable_m11_den : List (List ℤ) := [[936320, 7977344, 27054432, 48023424, 48600864, 28211328, 8740224, 1119744], [137408, 857120, 1759680, 1312992, -6912, -404352, -124416], [-82688, -550784, -1299840, -1388160, -680832, -124416], [4864, 29824, 60672, 49536, 13824]]

theorem e1_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[1531080, 13207890, 46838385, 89115147, 98536257, 63383877, 21969144, 3166776], [-457494, -5228866, -23870139, -56172933, -74022444, -54909900, -21321792, -3359232], [-411075, -2711747, -6031011, -3504798, 5932440, 10394568, 5800896, 1119744], [170291, 1508533, 5299212, 9248832, 8368704, 3691008, 622080], [55826, 357529, 811680, 804168, 328320, 41472], [-3744, -21364, -48000, -46080, -13824], [-48, -456, -576]]
def e1_stable_m13_den : List (List ℤ) := [[255360, 2291712, 8304096, 15946272, 17654112, 11319264, 3903552, 559872], [169024, 1320928, 3962496, 5941728, 4743360, 1923264, 311040], [20672, 134048, 302592, 301536, 133056, 20736], [-2432, -14912, -30336, -24768, -6912]]

theorem e1_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[24794280, 237757122, 938339973, 2014817841, 2593278423, 2058749217, 987971418, 262785546, 29734452], [-15623142, -165693846, -724008159, -1705316841, -2374866216, -2008984518, -1011712032, -278300124, -32122656], [-5490187, -33852957, -49297455, 80621892, 332718516, 424462194, 265732164, 82441152, 10077696], [4762995, 41057169, 138367350, 235896516, 218372760, 108715284, 26337312, 2239488], [369872, 1404651, -1359054, -10572498, -14455908, -7807104, -1492992], [-266526, -1729950, -3842208, -3734100, -1614816, -248832], [15968, 99222, 197100, 153792, 41472], [-24, -228, -288]]
def e1_stable_m14_den : List (List ℤ) := [[4213440, 40111488, 157642992, 337850352, 434809296, 345654864, 166281984, 44369856, 5038848], [2022816, 16441392, 52357248, 85862160, 78778656, 40466304, 10730880, 1119744], [-165984, -1564944, -5688288, -10126512, -9320832, -4230144, -746496], [-102144, -670080, -1542528, -1586304, -736128, -124416], [7296, 44736, 91008, 74304, 20736]]

theorem e1_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[860040, 7646514, 27381429, 51793209, 56247291, 35194419, 11773350, 1627128], [-515478, -5160626, -20837613, -43929297, -52244784, -35076402, -12321072, -1749600], [-184407, -1005377, -939771, 3526614, 9371052, 8839368, 3678048, 559872], [161621, 1289697, 3892308, 5615388, 3983040, 1259712, 124416], [12752, 41143, -67170, -312984, -298944, -82944], [-9060, -52970, -98064, -67680, -13824], [528, 2904, 4704, 2304]]
def e1_stable_m15_den : List (List ℤ) := [[147840, 1314048, 4701408, 8885088, 9644832, 6036768, 2021760, 279936], [70976, 532064, 1501056, 2064672, 1460160, 497664, 62208], [-5824, -51232, -167232, -249696, -169344, -41472], [-3584, -21248, -40704, -29952, -6912], [256, 1408, 2304, 1152]]

theorem e1_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨0, 3, 1⟩ ⟨12, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 15, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 15, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨28, 0, 15, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR08
