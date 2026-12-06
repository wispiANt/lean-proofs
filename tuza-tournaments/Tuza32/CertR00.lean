module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR00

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

def e0_k2_m01_num : List ℤ := [584, 690, 201]
def e0_k2_m01_den : List ℤ := [552, 656, 192]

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

def e0_k2_m02_num : List ℤ := [1532, 1731, 486]
def e0_k2_m02_den : List ℤ := [1840, 2064, 576]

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

def e0_k2_m04_num : List ℤ := [772, 834, 225]
def e0_k2_m04_den : List ℤ := [1012, 1080, 288]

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

def e0_k2_m08_num : List ℤ := [4356, 4791, 1314]
def e0_k2_m08_den : List ℤ := [3680, 4128, 1152]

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

def e0_k2_m03_num : List ℤ := [4916, 8789, 5214, 1026]
def e0_k2_m03_den : List ℤ := [5520, 9872, 5856, 1152]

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

def e0_k2_m05_num : List ℤ := [4984, 8658, 4989, 954]
def e0_k2_m05_den : List ℤ := [6072, 10528, 6048, 1152]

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

def e0_k2_m09_num : List ℤ := [596, 739, 228]
def e0_k2_m09_den : List ℤ := [480, 608, 192]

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

def e0_k2_m06_num : List ℤ := [524, 615, 180]
def e0_k2_m06_den : List ℤ := [880, 1008, 288]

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

def e0_k2_m10_num : List ℤ := [3740, 4125, 1134]
def e0_k2_m10_den : List ℤ := [3680, 4128, 1152]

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

def e0_k2_m12_num : List ℤ := [38316, 63237, 34776, 6372]
def e0_k2_m12_den : List ℤ := [40480, 67488, 37440, 6912]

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

def e0_k2_m07_num : List ℤ := [39676, 93175, 81852, 31878, 4644]
def e0_k2_m07_den : List ℤ := [60720, 141712, 123648, 47808, 6912]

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

def e0_k2_m11_num : List ℤ := [11860, 20919, 12240, 2376]
def e0_k2_m11_den : List ℤ := [11040, 19744, 11712, 2304]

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

def e0_k2_m13_num : List ℤ := [121988, 281887, 243654, 93384, 13392]
def e0_k2_m13_den : List ℤ := [121440, 283424, 247296, 95616, 13824]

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

def e0_k2_m14_num : List ℤ := [31540, 52215, 28800, 5292]
def e0_k2_m14_den : List ℤ := [40480, 67488, 37440, 6912]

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

def e0_k2_m15_num : List ℤ := [4420, 7923, 4722, 936]
def e0_k2_m15_den : List ℤ := [5280, 9568, 5760, 1152]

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

theorem e0_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[8294208, 39781104, 76092552, 74690910, 39848679, 10998666, 1231281], [-9137184, -43037928, -80387856, -76572621, -39364866, -10388007, -1102248], [3502504, 16023606, 28755729, 25967898, 12439170, 2989872, 279936], [-456212, -1950735, -3156318, -2427678, -889056, -124416], [15548, 60996, 84573, 49680, 10368], [56, 117, 72]]
def e0_stable_m01_den : List (List ℤ) := [[975936, 4648080, 8834760, 8619696, 4572936, 1255824, 139968], [-207552, -888816, -1452168, -1136376, -427680, -62208], [8832, 33312, 44784, 25488, 5184]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[524352, 2195304, 3521802, 2710881, 1007127, 145314], [-509816, -2101598, -3313356, -2499723, -908928, -128304], [150612, 602379, 917745, 664740, 231120, 31104], [-9024, -30541, -37200, -18864, -3456], [112, 234, 144]]
def e0_stable_m02_den : List (List ℤ) := [[50048, 215264, 353712, 278784, 105840, 15552], [-2944, -11104, -14928, -8496, -1728]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[739488, 3913896, 8324460, 9152730, 5498523, 1713150, 216513], [-463648, -2655928, -6074352, -7123455, -4520934, -1472337, -192456], [-17656, 89814, 584433, 1055898, 858114, 325296, 46656], [47620, 203495, 324030, 240750, 82512, 10368], [-1756, -8048, -12363, -7920, -1728], [-56, -117, -72]]
def e0_stable_m04_den : List (List ℤ) := [[87584, 451784, 941892, 1018440, 603396, 185976, 23328], [19872, 83784, 134076, 102132, 37152, 5184], [-1472, -5552, -7464, -4248, -864]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[8055936, 42551352, 91069434, 101126907, 61475112, 19408653, 2488806], [-4950648, -28508094, -66033144, -78484086, -50440968, -16635294, -2204496], [-271140, 902721, 6843960, 12577950, 10227708, 3880224, 559872], [636596, 2602902, 4001688, 2889972, 979776, 124416], [-37392, -138411, -183330, -102816, -20736], [112, 234, 144]]
def e0_stable_m08_den : List (List ℤ) := [[900864, 4775616, 10241568, 11384928, 6923232, 2185056, 279936], [247296, 1038720, 1653696, 1251072, 451008, 62208], [-17664, -66624, -89568, -50976, -10368]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[19471296, 90951960, 170025174, 163344087, 85458321, 23188032, 2558790], [-21952392, -100018722, -181460988, -168170229, -84350484, -21799530, -2274480], [8554220, 37447605, 64646631, 56258820, 26082972, 6104160, 559872], [-1196512, -4781019, -7294428, -5295780, -1845504, -248832], [54280, 183132, 223038, 113184, 20736], [-560, -1170, -720]]
def e0_stable_m03_den : List (List ℤ) := [[1951872, 9296160, 17669520, 17239392, 9145872, 2511648, 279936], [-415104, -1777632, -2904336, -2272752, -855360, -124416], [17664, 66624, 89568, 50976, 10368]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[54255552, 314608848, 753956424, 972867294, 731910735, 321599808, 76539897, 7623882], [-42248928, -256671672, -639752472, -851466897, -654526818, -290825559, -69237504, -6823440], [3938248, 36617262, 117794097, 184357350, 156556962, 73185282, 17577648, 1679616], [3754524, 15974421, 25022970, 17569602, 4804272, -116640, -186624], [-664124, -2998206, -4998555, -3892914, -1402272, -186624], [12864, 75333, 129744, 90288, 20736], [784, 1638, 1008]]
def e0_stable_m05_den : List (List ℤ) := [[6831552, 38392176, 89731800, 113346432, 83728728, 36228384, 8514720, 839808], [499008, 1829136, 2171448, 571752, -666144, -489888, -93312], [-353280, -1491456, -2390976, -1825632, -666144, -93312], [17664, 66624, 89568, 50976, 10368]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[1432704, 7528056, 15978810, 17538399, 10496034, 3245913, 405324], [-1100984, -6112622, -13611240, -15487272, -9465444, -2938356, -361584], [90700, 898229, 2726838, 3703122, 2479248, 787968, 93312], [121964, 437752, 534084, 241920, 12960, -10368], [-24152, -88107, -112284, -58752, -10368], [992, 3252, 3408, 1152]]
def e0_stable_m09_den : List (List ℤ) := [[169728, 889536, 1880736, 2054304, 1222560, 375840, 46656], [20480, 68096, 69504, 13248, -13824, -5184], [-10496, -38720, -50400, -27360, -5184], [512, 1664, 1728, 576]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[151104, 699624, 1252986, 1087749, 458001, 74844], [-99448, -494302, -948324, -876393, -388800, -66096], [-2076, 24695, 107703, 146304, 80784, 15552], [9672, 34209, 42000, 20880, 3456], [-544, -1740, -1776, -576]]
def e0_stable_m06_den : List (List ℤ) := [[15232, 70624, 126960, 110880, 47088, 7776], [3456, 12768, 16656, 9072, 1728], [-256, -832, -864, -288]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[9386496, 48524616, 101803230, 110850849, 66090168, 20487087, 2585034], [-5999976, -33485274, -75322224, -87034446, -54427140, -17513010, -2274480], [-283404, 1205115, 7878600, 13761846, 10754532, 3957984, 559872], [741932, 2894574, 4264884, 2959308, 979776, 124416], [-54192, -182181, -220590, -111456, -20736], [784, 1638, 1008]]
def e0_stable_m10_den : List (List ℤ) := [[900864, 4775616, 10241568, 11384928, 6923232, 2185056, 279936], [247296, 1038720, 1653696, 1251072, 451008, 62208], [-17664, -66624, -89568, -50976, -10368]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[52880256, 331728264, 870853734, 1242367497, 1041027714, 512438643, 137180304, 15405228], [-15524424, -128912274, -421799400, -717804828, -693884556, -383601744, -112773384, -13646880], [-11886252, -55637277, -90865674, -45880506, 33309144, 50990148, 22278240, 3359232], [3138692, 20708988, 52600284, 66283272, 43878672, 14478912, 1866240], [1003384, 4114407, 6202296, 4246452, 1270080, 124416], [-49520, -213624, -316296, -196128, -41472], [-1120, -2340, -1440]]
def e0_stable_m12_den : List (List ℤ) := [[6306048, 38834496, 100344672, 141143904, 116772192, 56834784, 15069888, 1679616], [3532800, 18306048, 38291328, 41449536, 24509952, 7511616, 933120], [370944, 1505088, 2280672, 1607904, 523584, 62208], [-35328, -133248, -179136, -101952, -20736]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[128691264, 726243240, 1701131850, 2150510877, 1587921813, 686100294, 160897590, 15825132], [-104478264, -610232046, -1472278932, -1904295825, -1427026896, -620158842, -144913536, -14066784], [11364932, 92446815, 276566211, 411736932, 336242988, 152422236, 35761824, 3359232], [8618856, 34888257, 52166448, 34811532, 8903520, -388800, -373248], [-1734136, -7188426, -11216610, -8246556, -2856384, -373248], [67392, 259086, 352800, 203040, 41472], [224, 468, 288]]
def e0_stable_m07_den : List (List ℤ) := [[13663104, 76784352, 179463600, 226692864, 167457456, 72456768, 17029440, 1679616], [998016, 3658272, 4342896, 1143504, -1332288, -979776, -186624], [-706560, -2982912, -4781952, -3651264, -1332288, -186624], [35328, 133248, 179136, 101952, 20736]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[38717952, 218883000, 516308946, 658733571, 491316030, 214511733, 50847264, 5056344], [-30756760, -181450726, -443772888, -581654484, -441003312, -193662252, -45699552, -4478976], [2732508, 26351633, 84776970, 130793598, 108768312, 49849992, 11803968, 1119744], [3269804, 12804852, 18571056, 12010752, 2988576, -134784, -124416], [-698520, -2734003, -4064280, -2856888, -960768, -124416], [36928, 123308, 148800, 74880, 13824], [-448, -936, -576]]
def e0_stable_m11_den : List (List ℤ) := [[3903744, 22496064, 53931360, 69817824, 52770528, 23315040, 5583168, 559872], [471040, 1811968, 2415744, 1138752, -158976, -285120, -62208], [-241408, -1016512, -1623840, -1234080, -447552, -62208], [11776, 44416, 59712, 33984, 6912]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[215449728, 1460365176, 4222962762, 6817388283, 6727060908, 4156842645, 1571348322, 332348184, 30128112], [-95934136, -766129966, -2539715904, -4587729246, -4958938800, -3293522694, -1315219032, -289255536, -26873856], [-38431620, -167549239, -206584812, 107788590, 513892404, 539531280, 272218320, 68024448, 6718464], [20507188, 128117054, 320311776, 413914644, 296164080, 115534512, 22114944, 1492992], [2203728, 6032797, 400746, -12842856, -14990832, -6531840, -995328], [-839824, -3643854, -5816472, -4278672, -1416960, -165888], [23488, 117952, 189744, 125568, 27648], [896, 1872, 1152]]
def e0_stable_m13_den : List (List ℤ) := [[27326208, 180894912, 512495904, 812312928, 788300640, 479828448, 178972416, 37418112, 3359232], [11104768, 60502144, 135644736, 162101376, 111260736, 43680384, 9020160, 746496], [-747776, -4940096, -12634464, -16104096, -10855296, -3691008, -497664], [-400384, -1651456, -2563200, -1872000, -642816, -82944], [23552, 88832, 119424, 67968, 13824]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[62194176, 381524472, 981829890, 1374837867, 1131676758, 547678017, 144324504, 15982596], [-20208600, -158101974, -495218448, -813943944, -763859808, -411505920, -118337112, -14066784], [-14070756, -63548463, -100386990, -48486114, 36127944, 52939980, 22604832, 3359232], [3851516, 23987496, 58261968, 70715592, 45348336, 14634432, 1866240], [1096456, 4290561, 6205248, 4101084, 1218240, 124416], [-78416, -287304, -376344, -208224, -41472], [224, 468, 288]]
def e0_stable_m14_den : List (List ℤ) := [[6306048, 38834496, 100344672, 141143904, 116772192, 56834784, 15069888, 1679616], [3532800, 18306048, 38291328, 41449536, 24509952, 7511616, 933120], [370944, 1505088, 2280672, 1607904, 523584, 62208], [-35328, -133248, -179136, -101952, -20736]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[11122176, 67883064, 173428482, 240532047, 195583896, 93210345, 24098310, 2606904], [-5323544, -37882694, -110245056, -170284482, -150933132, -76812462, -20789136, -2309472], [-1946740, -7103451, -5629512, 9091386, 19932588, 14479560, 4673376, 559872], [1089236, 5910994, 12470364, 12892932, 6730560, 1612224, 124416], [92688, 160189, -214386, -602136, -402624, -82944], [-44656, -156630, -188976, -90720, -13824], [2112, 6808, 7008, 2304]]
def e0_stable_m15_den : List (List ℤ) := [[1188096, 7245120, 18502368, 25664544, 20883744, 9966240, 2581632, 279936], [482816, 2378624, 4656576, 4618368, 2427840, 632448, 62208], [-32512, -197824, -446112, -467424, -228096, -41472], [-17408, -62720, -78720, -40320, -6912], [1024, 3328, 3456, 1152]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨0, 3, 1⟩ ⟨12, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 19, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 19, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨28, 0, 19, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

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

def e1_k2_m01_num : List ℤ := [4889, 6171, 1890]
def e1_k2_m01_den : List ℤ := [2944, 3744, 1152]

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

def e1_k2_m02_num : List ℤ := [1097, 1284, 369]
def e1_k2_m02_den : List ℤ := [828, 984, 288]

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

def e1_k2_m04_num : List ℤ := [2909, 3003, 774]
def e1_k2_m04_den : List ℤ := [2208, 2256, 576]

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

def e1_k2_m08_num : List ℤ := [3155, 3354, 891]
def e1_k2_m08_den : List ℤ := [2024, 2160, 576]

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

def e1_k2_m03_num : List ℤ := [39361, 75249, 47412, 9828]
def e1_k2_m03_den : List ℤ := [26496, 51360, 32832, 6912]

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

def e1_k2_m05_num : List ℤ := [26110, 46227, 26847, 5130]
def e1_k2_m05_den : List ℤ := [17664, 31296, 18144, 3456]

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

def e1_k2_m09_num : List ℤ := [2421, 3105, 972]
def e1_k2_m09_den : List ℤ := [1408, 1824, 576]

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

def e1_k2_m06_num : List ℤ := [329, 381, 108]
def e1_k2_m06_den : List ℤ := [288, 336, 96]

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

def e1_k2_m10_num : List ℤ := [25205, 43152, 24453, 4590]
def e1_k2_m10_den : List ℤ := [18216, 31584, 18144, 3456]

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

def e1_k2_m12_num : List ℤ := [33427, 52569, 27540, 4806]
def e1_k2_m12_den : List ℤ := [24288, 38064, 19872, 3456]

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

def e1_k2_m07_num : List ℤ := [69050, 167013, 150123, 59436, 8748]
def e1_k2_m07_den : List ℤ := [52992, 129216, 117024, 46656, 6912]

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

def e1_k2_m11_num : List ℤ := [450107, 1104597, 1008738, 406296, 60912]
def e1_k2_m11_den : List ℤ := [291456, 723936, 669312, 273024, 41472]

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

def e1_k2_m13_num : List ℤ := [298634, 690381, 593235, 224856, 31752]
def e1_k2_m13_den : List ℤ := [194304, 450240, 387360, 146880, 20736]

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

def e1_k2_m14_num : List ℤ := [87521, 194325, 161070, 59094, 8100]
def e1_k2_m14_den : List ℤ := [72864, 162768, 135744, 50112, 6912]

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

def e1_k2_m15_num : List ℤ := [34514, 84165, 76329, 30510, 4536]
def e1_k2_m15_den : List ℤ := [25344, 62400, 57120, 23040, 3456]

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

theorem e1_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[1566954, 6801435, 11253951, 8925147, 3407103, 503010], [-1780796, -7695921, -12657474, -9958437, -3761964, -548208], [672910, 2876559, 4660713, 3594888, 1323216, 186624], [-31900, -124083, -170964, -99792, -20736], [-112, -234, -144]]
def e1_stable_m01_den : List (List ℤ) := [[300288, 1291584, 2122272, 1672704, 635040, 93312], [-17664, -66624, -89568, -50976, -10368]]

theorem e1_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[1051604, 4861592, 9037275, 8654580, 4518612, 1224072, 134865], [-1404402, -6353377, -11497314, -10657620, -5357070, -1389717, -145800], [653798, 2859254, 4958772, 4357206, 2051190, 491184, 46656], [-100246, -398066, -605778, -439614, -153360, -20736], [4838, 16082, 19329, 9648, 1728], [-56, -117, -72]]
def e1_stable_m02_den : List (List ℤ) := [[162656, 774680, 1472460, 1436616, 762156, 209304, 23328], [-34592, -148136, -242028, -189396, -71280, -10368], [1472, 5552, 7464, 4248, 864]]

theorem e1_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[1070564, 5576336, 11594685, 12424077, 7268913, 2207979, 272646], [-891646, -4876171, -10639230, -11936169, -7281198, -2292786, -291600], [101712, 771587, 2132919, 2853108, 1983852, 686880, 93312], [89606, 383077, 611934, 458172, 159840, 20736], [-3644, -16447, -24978, -15840, -3456], [-112, -234, -144]]
def e1_stable_m04_den : List (List ℤ) := [[200192, 1011200, 2060640, 2176272, 1259712, 379728, 46656], [38272, 162016, 260688, 200016, 73440, 10368], [-2944, -11104, -14928, -8496, -1728]]

theorem e1_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[2773932, 14258748, 29707119, 32148630, 19080684, 5894694, 741393], [-2476246, -13290699, -28914426, -32583006, -20043288, -6381423, -822312], [321834, 2355918, 6424686, 8535240, 5913810, 2048976, 279936], [290414, 1197498, 1862856, 1367658, 474336, 62208], [-18630, -69030, -91539, -51408, -10368], [56, 117, 72]]
def e1_stable_m08_den : List (List ℤ) := [[525504, 2710704, 5651352, 6110640, 3620376, 1115856, 139968], [119232, 502704, 804456, 612792, 222912, 31104], [-8832, -33312, -44784, -25488, -5184]]

theorem e1_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[24138306, 112240827, 209639853, 201627225, 105685317, 28731348, 3175524], [-32001296, -145707795, -265184190, -247164723, -124880616, -32549364, -3429216], [15017534, 66197577, 115658739, 102396312, 48561768, 11710656, 1119744], [-2294040, -9201165, -14134968, -10360872, -3649536, -497664], [107800, 363924, 444276, 226368, 41472], [-1120, -2340, -1440]]
def e1_stable_m03_den : List (List ℤ) := [[3903744, 18592320, 35339040, 34478784, 18291744, 5023296, 559872], [-830208, -3555264, -5808672, -4545504, -1710720, -248832], [35328, 133248, 179136, 101952, 20736]]

theorem e1_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[6084864, 31995018, 66987099, 72189927, 42446835, 12950199, 1605258], [-4962170, -27524991, -60718752, -68752773, -42277140, -13404366, -1714608], [593756, 4523175, 12562281, 16887582, 11802996, 4105728, 559872], [517698, 2239053, 3610548, 2725812, 956448, 124416], [-18884, -90789, -142974, -93312, -20736], [-784, -1638, -1008]]
def e1_stable_m05_den : List (List ℤ) := [[1201152, 6067200, 12363840, 13057632, 7558272, 2278368, 279936], [229632, 972096, 1564128, 1200096, 440640, 62208], [-17664, -66624, -89568, -50976, -10368]]

theorem e1_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[152222, 709149, 1283415, 1129815, 484083, 80676], [-134024, -656433, -1251618, -1158021, -518400, -89424], [18666, 125295, 302013, 331344, 167184, 31104], [16208, 59109, 75264, 39312, 6912], [-992, -3252, -3408, -1152]]
def e1_stable_m09_den : List (List ℤ) := [[30464, 141248, 253920, 221760, 94176, 15552], [6912, 25536, 33312, 18144, 3456], [-512, -1664, -1728, -576]]

theorem e1_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[714316, 3558328, 7118223, 7346889, 4136697, 1207143, 142884], [-735474, -3729173, -7575666, -7906509, -4471902, -1299564, -151632], [172092, 972551, 2158971, 2404476, 1410912, 412128, 46656], [45962, 157505, 179454, 68544, -4320, -5184], [-12400, -44547, -56100, -29088, -5184], [544, 1740, 1776, 576]]
def e1_stable_m06_den : List (List ℤ) := [[113152, 564736, 1133856, 1176048, 666144, 195696, 23328], [4224, 11424, 4464, -10512, -10368, -2592], [-4992, -18528, -24336, -13392, -2592], [256, 832, 864, 288]]

theorem e1_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[42654948, 232894956, 532802997, 661603788, 481779252, 205940070, 47906235, 4684554], [-45859930, -254922453, -591759594, -742097322, -542633904, -231476697, -53394876, -5143824], [11017010, 68917680, 175434534, 235077876, 179111574, 77795478, 17880912, 1679616], [3552110, 13608102, 19103580, 11523222, 2170152, -520992, -186624], [-1010230, -3948690, -5889105, -4170042, -1417824, -186624], [58364, 192723, 230292, 114480, 20736], [-784, -1638, -1008]]
def e1_stable_m10_den : List (List ℤ) := [[6831552, 38392176, 89731800, 113346432, 83728728, 36228384, 8514720, 839808], [499008, 1829136, 2171448, 571752, -666144, -489888, -93312], [-353280, -1491456, -2390976, -1825632, -666144, -93312], [17664, 66624, 89568, 50976, 10368]]

theorem e1_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[21551124, 130474176, 328959153, 449678925, 360870147, 170279577, 43786656, 4737042], [-12365846, -84496215, -238572090, -361442115, -317919006, -162588384, -44818920, -5143824], [-2893568, -9525213, -1653219, 30329100, 51333264, 36927738, 12632112, 1679616], [2553250, 14486439, 32768802, 37841472, 23499072, 7426080, 933120], [451300, 1846875, 2791296, 1929798, 593568, 62208], [-25700, -109152, -159768, -98064, -20736], [-560, -1170, -720]]
def e1_stable_m12_den : List (List ℤ) := [[4204032, 24838656, 61475040, 82793232, 65626848, 30649104, 7814880, 839808], [2004864, 10158432, 20754576, 21950352, 12700800, 3818016, 466560], [167808, 685920, 1050768, 752976, 251424, 31104], [-17664, -66624, -89568, -50976, -10368]]

theorem e1_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[94174848, 521429922, 1196183259, 1480287717, 1070546625, 453558285, 104448204, 10103940], [-95778194, -539811315, -1257871968, -1575902223, -1148541768, -487680588, -111863592, -10707552], [22758576, 141656985, 358032303, 477119862, 362320128, 156951756, 35948448, 3359232], [6116594, 24365703, 35425296, 22173696, 4366224, -1010880, -373248], [-1632584, -6800979, -10690092, -7943076, -2794176, -373248], [67656, 259788, 353304, 203040, 41472], [224, 468, 288]]
def e1_stable_m07_den : List (List ℤ) := [[15614976, 86080512, 197133120, 243932256, 176603328, 74968416, 17309376, 1679616], [582912, 1880640, 1438560, -1129248, -2187648, -1104192, -186624], [-688896, -2916288, -4692384, -3600288, -1321920, -186624], [35328, 133248, 179136, 101952, 20736]]

theorem e1_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[54306154, 297972339, 684601491, 853435935, 623763747, 267555798, 62439336, 6123600], [-57903212, -323641897, -755216310, -951906501, -699508656, -299812752, -69463008, -6718464], [14253806, 89401295, 228410397, 307400220, 235365696, 102748176, 23732352, 2239488], [4548084, 17573829, 24883728, 15163632, 2901312, -684288, -248832], [-1291792, -5098034, -7672872, -5484816, -1880064, -248832], [72800, 243808, 295584, 149760, 27648], [-896, -1872, -1152]]
def e1_stable_m11_den : List (List ℤ) := [[9108736, 51189568, 119642400, 151128576, 111638304, 48304512, 11352960, 1119744], [665344, 2438848, 2895264, 762336, -888192, -653184, -124416], [-471040, -1988608, -3187968, -2434176, -888192, -124416], [23552, 88832, 119424, 67968, 13824]]

theorem e1_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[13577536, 82892082, 210357747, 289130013, 233148861, 110491857, 28524312, 3096792], [-7564930, -52489315, -150032532, -229614615, -203705172, -104948460, -29113344, -3359232], [-1709112, -5476627, 214035, 21119274, 34466472, 24616872, 8413632, 1119744], [1644634, 9408231, 21427764, 24897312, 15546816, 4935168, 622080], [294528, 1216021, 1852032, 1288872, 397440, 41472], [-15408, -68276, -102720, -64512, -13824], [-448, -936, -576]]
def e1_stable_m13_den : List (List ℤ) := [[2802688, 16559104, 40983360, 55195488, 43751232, 20432736, 5209920, 559872], [1336576, 6772288, 13836384, 14633568, 8467200, 2545344, 311040], [111872, 457280, 700512, 501984, 167616, 20736], [-11776, -44416, -59712, -33984, -6912]]

theorem e1_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[332915268, 2112135144, 5733103581, 8709359787, 8108667405, 4742486415, 1703053350, 343590822, 29839428], [-255637526, -1730691303, -4990536198, -8004837285, -7813363518, -4754295486, -1762232112, -364065516, -32122656], [-14081020, 39777273, 463337919, 1228714920, 1598227524, 1169207622, 489459348, 109315008, 10077696], [46103906, 252852537, 566584578, 669106116, 446564016, 166634820, 31562784, 2239488], [103496, -5715207, -24808626, -39666510, -29962548, -10793088, -1492992], [-1448116, -5811270, -8751456, -6164100, -2029536, -248832], [79496, 290082, 378972, 209088, 41472], [-224, -468, -288]]
def e1_stable_m14_den : List (List ℤ) := [[54652416, 348126720, 948207456, 1445162256, 1349908416, 792199440, 285488064, 57806784, 5038848], [17655168, 94411488, 207810000, 244295568, 165558816, 64540800, 13343616, 1119744], [-1828224, -10393056, -23733648, -27807408, -17615232, -5723136, -746496], [-565248, -2343936, -3665664, -2706048, -943488, -124416], [35328, 133248, 179136, 101952, 20736]]

theorem e1_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[9203264, 53901414, 131929533, 175255137, 136616301, 62535321, 15569982, 1627128], [-6957334, -43830937, -114908928, -162379899, -133490268, -63799002, -16403472, -1749600], [-342876, 1548913, 12809799, 28796850, 30957228, 17501832, 4984416, 559872], [1284702, 6426851, 12653772, 12418380, 6289920, 1508544, 124416], [4420, -156539, -610026, -803736, -437184, -82944], [-40448, -143026, -174960, -86112, -13824], [2112, 6808, 7008, 2304]]
def e1_stable_m15_den : List (List ℤ) := [[1584128, 9264128, 22650816, 30070944, 23438592, 10733472, 2674944, 279936], [511744, 2469568, 4735008, 4610592, 2393280, 622080, 62208], [-52992, -273600, -545184, -521568, -238464, -41472], [-16384, -59392, -75264, -39168, -6912], [1024, 3328, 3456, 1152]]

theorem e1_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨12, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨12, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨0, 3, 1⟩ ⟨12, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨3, 0, 7, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨3, 0, 7, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨3, 0, 7, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨28, 0, 17, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 17, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨28, 0, 17, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR00
