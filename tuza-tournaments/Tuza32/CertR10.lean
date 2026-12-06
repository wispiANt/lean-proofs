module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR10

def e0_k3_m00_num : List ℤ := [479, 588, 180]
def e0_k3_m00_den : List ℤ := [380, 468, 144]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_k3_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m00_num t ∧ 0 < uni e0_k3_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m00_num t ∧ 0 < uni e0_k3_m00_den t := by
  constructor
  · exact ray_pos e0_k3_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m00_den (3) (by decide +kernel) t hl

def e0_k3_m01_num : List ℤ := [13807, 28872, 19827, 4482]
def e0_k3_m01_den : List ℤ := [10640, 22224, 15264, 3456]

theorem e0_k3_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m01_num t ∧ 0 < uni e0_k3_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m01_num t ∧ 0 < uni e0_k3_m01_den t := by
  constructor
  · exact ray_pos e0_k3_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m01_den (3) (by decide +kernel) t hl

def e0_k3_m02_num : List ℤ := [15931, 30849, 19800, 4212]
def e0_k3_m02_den : List ℤ := [12160, 24096, 15840, 3456]

theorem e0_k3_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m02_num t ∧ 0 < uni e0_k3_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m02_num t ∧ 0 < uni e0_k3_m02_den t := by
  constructor
  · exact ray_pos e0_k3_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m02_den (3) (by decide +kernel) t hl

def e0_k3_m04_num : List ℤ := [8312, 14961, 8955, 1782]
def e0_k3_m04_den : List ℤ := [8360, 14856, 8784, 1728]

theorem e0_k3_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m04_num t ∧ 0 < uni e0_k3_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m04_num t ∧ 0 < uni e0_k3_m04_den t := by
  constructor
  · exact ray_pos e0_k3_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m04_den (3) (by decide +kernel) t hl

def e0_k3_m08_num : List ℤ := [8249, 10068, 3060]
def e0_k3_m08_den : List ℤ := [6080, 7488, 2304]

theorem e0_k3_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m08_num t ∧ 0 < uni e0_k3_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m08_num t ∧ 0 < uni e0_k3_m08_den t := by
  constructor
  · exact ray_pos e0_k3_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m08_den (3) (by decide +kernel) t hl

def e0_k3_m03_num : List ℤ := [114677, 321195, 334566, 153630, 26244]
def e0_k3_m03_den : List ℤ := [85120, 241632, 255456, 119232, 20736]

theorem e0_k3_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m03_num t ∧ 0 < uni e0_k3_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m03_num t ∧ 0 < uni e0_k3_m03_den t := by
  constructor
  · exact ray_pos e0_k3_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m03_den (3) (by decide +kernel) t hl

def e0_k3_m05_num : List ℤ := [120713, 321600, 317799, 138240, 22356]
def e0_k3_m05_den : List ℤ := [117040, 308304, 301248, 129600, 20736]

theorem e0_k3_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m05_num t ∧ 0 < uni e0_k3_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m05_num t ∧ 0 < uni e0_k3_m05_den t := by
  constructor
  · exact ray_pos e0_k3_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m05_den (3) (by decide +kernel) t hl

def e0_k3_m09_num : List ℤ := [59323, 123618, 84528, 19008]
def e0_k3_m09_den : List ℤ := [42560, 88896, 61056, 13824]

theorem e0_k3_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m09_num t ∧ 0 < uni e0_k3_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m09_num t ∧ 0 < uni e0_k3_m09_den t := by
  constructor
  · exact ray_pos e0_k3_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m09_den (3) (by decide +kernel) t hl

def e0_k3_m06_num : List ℤ := [27925, 52974, 33264, 6912]
def e0_k3_m06_den : List ℤ := [26752, 51552, 32832, 6912]

theorem e0_k3_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m06_num t ∧ 0 < uni e0_k3_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m06_num t ∧ 0 < uni e0_k3_m06_den t := by
  constructor
  · exact ray_pos e0_k3_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m06_den (3) (by decide +kernel) t hl

def e0_k3_m10_num : List ℤ := [34202, 66093, 42300, 8964]
def e0_k3_m10_den : List ℤ := [24320, 48192, 31680, 6912]

theorem e0_k3_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m10_num t ∧ 0 < uni e0_k3_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m10_num t ∧ 0 < uni e0_k3_m10_den t := by
  constructor
  · exact ray_pos e0_k3_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m10_den (3) (by decide +kernel) t hl

def e0_k3_m12_num : List ℤ := [72931, 130458, 77580, 15336]
def e0_k3_m12_den : List ℤ := [66880, 118848, 70272, 13824]

theorem e0_k3_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m12_num t ∧ 0 < uni e0_k3_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m12_num t ∧ 0 < uni e0_k3_m12_den t := by
  constructor
  · exact ray_pos e0_k3_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m12_den (3) (by decide +kernel) t hl

def e0_k3_m07_num : List ℤ := [202427, 559254, 573678, 258984, 43416]
def e0_k3_m07_den : List ℤ := [187264, 521376, 539136, 245376, 41472]

theorem e0_k3_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m07_num t ∧ 0 < uni e0_k3_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m07_num t ∧ 0 < uni e0_k3_m07_den t := by
  constructor
  · exact ray_pos e0_k3_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m07_den (3) (by decide +kernel) t hl

def e0_k3_m11_num : List ℤ := [245734, 687195, 714402, 327240, 55728]
def e0_k3_m11_den : List ℤ := [170240, 483264, 510912, 238464, 41472]

theorem e0_k3_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m11_num t ∧ 0 < uni e0_k3_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m11_num t ∧ 0 < uni e0_k3_m11_den t := by
  constructor
  · exact ray_pos e0_k3_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m11_den (3) (by decide +kernel) t hl

def e0_k3_m13_num : List ℤ := [527897, 1400400, 1377396, 596160, 95904]
def e0_k3_m13_den : List ℤ := [468160, 1233216, 1204992, 518400, 82944]

theorem e0_k3_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m13_num t ∧ 0 < uni e0_k3_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m13_num t ∧ 0 < uni e0_k3_m13_den t := by
  constructor
  · exact ray_pos e0_k3_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m13_den (3) (by decide +kernel) t hl

def e0_k3_m14_num : List ℤ := [304990, 759675, 706554, 290844, 44712]
def e0_k3_m14_den : List ℤ := [267520, 676032, 637632, 266112, 41472]

theorem e0_k3_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m14_num t ∧ 0 < uni e0_k3_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m14_num t ∧ 0 < uni e0_k3_m14_den t := by
  constructor
  · exact ray_pos e0_k3_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m14_den (3) (by decide +kernel) t hl

def e0_k3_m15_num : List ℤ := [2204450, 7398237, 9859104, 6523308, 2143584, 279936]
def e0_k3_m15_den : List ℤ := [1872640, 6337344, 8519616, 5688576, 1886976, 248832]

theorem e0_k3_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k3_m15_num t ∧ 0 < uni e0_k3_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k3_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k3_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k3_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k3_m15_num t ∧ 0 < uni e0_k3_m15_den t := by
  constructor
  · exact ray_pos e0_k3_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k3_m15_den (3) (by decide +kernel) t hl

def e0_stable_m00_num : List (List ℤ) := [[5015, 6204, 1908], [-3780, -4680, -1440], [756, 936, 288]]
def e0_stable_m00_den : List (List ℤ) := [[380, 468, 144]]

theorem e0_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[1548360, 10928868, 28970190, 37817685, 25894242, 8892585, 1205766], [-1408072, -9848544, -25736607, -32900499, -21855258, -7195716, -921456], [415050, 2852535, 7262451, 8936028, 5598072, 1683504, 186624], [-36185, -237189, -564318, -625644, -322704, -62208], [3, -285, -846, -432]]
def e0_stable_m01_den : List (List ℤ) := [[118560, 852816, 2283408, 2978640, 2028240, 692064, 93312], [-18240, -122784, -294624, -322272, -163296, -31104]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[512480, 4097678, 11597907, 15193872, 10130643, 3346920, 434484], [-472410, -3709152, -10233969, -12954987, -8291322, -2609496, -318816], [139213, 1078694, 2882847, 3457134, 2058480, 588384, 62208], [-11697, -92137, -233814, -244008, -114912, -20736], [-6, 570, 1692, 864]]
def e0_stable_m02_den : List (List ℤ) := [[42560, 304736, 810240, 1046592, 703296, 235872, 31104], [-6080, -40928, -98208, -107424, -54432, -10368]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[126100, 908080, 2591655, 3844665, 3115287, 1294623, 214326], [-40470, -344148, -1178022, -2056554, -1914678, -887760, -159408], [-18207, -96085, -145956, -11772, 162540, 133488, 31104], [6520, 40274, 93318, 105264, 54864, 10368], [-3, 285, 846, 432]]
def e0_stable_m04_den : List (List ℤ) := [[7600, 60280, 184152, 281592, 229176, 94608, 15552], [3040, 20464, 49104, 53712, 27216, 5184]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[865440, 7402398, 24203691, 39130128, 33324939, 14274792, 2417364], [-220234, -2619048, -11071989, -21683403, -21248406, -10085472, -1842912], [-208387, -1200954, -1957725, -219294, 1960200, 1594080, 373248], [71027, 485967, 1175814, 1284768, 650592, 124416], [6, -570, -1692, -864]]
def e0_stable_m08_den : List (List ℤ) := [[72960, 600576, 1915200, 3056832, 2586816, 1104192, 186624], [36480, 245568, 589248, 644544, 326592, 62208]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[19758240, 164250642, 507008853, 771526728, 645297111, 303122088, 75085542, 7637004], [-21298118, -173306616, -518555367, -756492885, -600692112, -265147506, -60964812, -5668704], [8208083, 65332866, 187813341, 257682114, 188484084, 74686536, 14836608, 1119744], [-1285495, -10036479, -27250398, -33618348, -20884392, -6360768, -746496], [69784, 556326, 1419174, 1481004, 694656, 124416], [30, -2850, -8460, -4320]]
def e0_stable_m03_den : List (List ℤ) := [[1659840, 12650784, 37084608, 55401408, 46267200, 21858336, 5458752, 559872], [-492480, -3534048, -9428256, -12236832, -8276256, -2799360, -373248], [36480, 245568, 589248, 644544, 326592, 62208]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[9754200, 73598520, 226739160, 377841699, 366888366, 205884423, 61495524, 7532028], [-4642460, -38473896, -131620023, -241144911, -253228032, -150111306, -46145700, -5668704], [-921800, -3846627, -411705, 18194328, 34570476, 26599752, 9097920, 1119744], [723035, 4429911, 10184958, 11482992, 6068520, 1181952], [-78253, -447927, -1003104, -1170180, -637632, -124416], [42, -3990, -11844, -6048]]
def e0_stable_m05_den : List (List ℤ) := [[592800, 4975440, 16533936, 28593648, 28013040, 15629760, 4618944, 559872], [145920, 982272, 2356992, 2578176, 1306368, 248832], [-36480, -245568, -589248, -644544, -326592, -62208]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[3706720, 32850178, 115099281, 208814166, 213643737, 123862446, 37826352, 4712256], [-1521046, -16418368, -67463517, -137717415, -153021366, -93409848, -29229984, -3639168], [-746209, -3713612, -3155241, 9534654, 21840408, 17348256, 6003072, 746496], [443967, 2977531, 7160022, 7900920, 4046112, 777600], [-47180, -317420, -764808, -844128, -432000, -82944]]
def e0_stable_m09_den : List (List ℤ) := [[316160, 2748416, 9500352, 17076672, 17323200, 9958464, 3017088, 373248], [109440, 736704, 1767744, 1933632, 979776, 186624], [-24320, -163712, -392832, -429696, -217728, -41472]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[3284800, 27008590, 88328895, 150771690, 145480023, 79618626, 22974192, 2706048], [-1580010, -14093664, -50808435, -94992921, -98342586, -56384424, -16648416, -1959552], [-315231, -1515092, -417015, 7178274, 13297608, 9727776, 3172608, 373248], [245505, 1668197, 4002858, 4329000, 2159136, 404352], [-25396, -171604, -410232, -443232, -221184, -41472]]
def e0_stable_m06_den : List (List ℤ) := [[212800, 1779040, 5879616, 10094400, 9796032, 5399136, 1570752, 186624], [54720, 368352, 883872, 966816, 489888, 93312], [-12160, -81856, -196416, -214848, -108864, -20736]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[5467680, 54401946, 203572791, 378561303, 384572529, 217192671, 63991620, 7654500], [-2327998, -27011652, -116971920, -244557090, -268265682, -158395662, -47574540, -5668704], [-1122603, -6554325, -6767658, 16489926, 37673748, 28551528, 9424512, 1119744], [674730, 5081538, 12728772, 13472568, 6496200, 1197504], [-68663, -547005, -1386648, -1431756, -673920, -124416], [-42, 3990, 11844, 6048]]
def e0_stable_m10_den : List (List ℤ) := [[510720, 4422912, 15208128, 27143424, 27278208, 15489792, 4618944, 559872], [182400, 1227840, 2946240, 3222720, 1632960, 311040], [-36480, -245568, -589248, -644544, -326592, -62208]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[5565600, 49437750, 181055115, 357911514, 413793279, 279035442, 101065644, 15099048], [1009390, 2029272, -19537371, -91147869, -164063394, -147865500, -65627496, -11337408], [-1750339, -13651884, -40960719, -58677642, -37473192, -2546640, 7371648, 2239488], [-113071, 168753, 4062222, 11716056, 14200272, 7651584, 1492992], [153268, 971112, 2290428, 2588328, 1337472, 248832], [-60, 5700, 16920, 8640]]
def e0_stable_m12_den : List (List ℤ) := [[364800, 3440640, 13179456, 26775360, 31275072, 21041856, 7558272, 1119744], [328320, 2647872, 8250048, 12871872, 10673856, 4478976, 746496], [72960, 491136, 1178496, 1289088, 653184, 124416]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[126964800, 1087173330, 3806942265, 7206626646, 8092393371, 5535244026, 2260053090, 505529424, 47606616], [-80782390, -726308184, -2692077165, -5361338079, -6236715852, -4336790382, -1765337652, -386066736, -34852032], [-2690865, 20859924, 258986907, 824192118, 1211688720, 941454900, 394528968, 83001024, 6718464], [11384543, 76809099, 183322026, 193468716, 81594216, -3398112, -11664000, -2239488], [-2452362, -16773792, -41868774, -49541112, -29213784, -7993728, -746496], [152018, 995202, 2353356, 2579472, 1311552, 248832], [-12, 1140, 3384, 1728]]
def e0_stable_m07_den : List (List ℤ) := [[8299200, 73212960, 261327744, 499514688, 563744448, 386894880, 158443776, 35551872, 3359232], [857280, 4676448, 5823648, -6950880, -22267872, -19937664, -7744896, -1119744], [-802560, -5621376, -14436864, -17715456, -11052288, -3328128, -373248], [72960, 491136, 1178496, 1289088, 653184, 124416]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[23388640, 239842246, 955962141, 1969713639, 2332960137, 1650725487, 689358438, 156700008, 14941584], [-13617762, -154842228, -677886978, -1499918256, -1853062272, -1332996912, -553719240, -122751936, -11197440], [-3253025, -11786969, 36582624, 217144242, 367606728, 299793960, 128292336, 27340416, 2239488], [3643064, 27072408, 67785204, 71114220, 29616624, -756864, -3856896, -746496], [-743601, -5760809, -15156582, -17575848, -9996048, -2674944, -248832], [45476, 370212, 947160, 977472, 456192, 82944], [24, -2280, -6768, -3456]]
def e0_stable_m11_den : List (List ℤ) := [[2213120, 20187392, 74747712, 148037760, 172492416, 121678848, 50995008, 11664000, 1119744], [449920, 2736832, 5083968, 1761984, -4663872, -5712768, -2457216, -373248], [-279680, -1955648, -5008704, -6120000, -3792960, -1130112, -124416], [24320, 163712, 392832, 429696, 217728, 41472]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[23900000, 220311530, 854760225, 1839745548, 2408861673, 1959368292, 962160444, 259757280, 29463264], [627890, -22468960, -199200759, -657263133, -1137107646, -1124823672, -633355200, -187230528, -22394880], [-8187313, -62533018, -185285655, -264659742, -163321920, 13907376, 70302816, 31912704, 4478976], [683169, 9557377, 44457870, 95807304, 108022464, 62633088, 16796160, 1492992], [734786, 4306106, 8926548, 7920576, 1568160, -1327104, -497664], [-102128, -606672, -1395072, -1624896, -870912, -165888], [48, -4560, -13536, -6912]]
def e0_stable_m13_den : List (List ℤ) := [[1580800, 15639040, 63992256, 142385472, 189076032, 153731520, 74836224, 19968768, 2239488], [1179520, 9836992, 32259648, 54427968, 51147072, 26728704, 7153920, 746496], [97280, 508928, 589056, -638208, -1707264, -1140480, -248832], [-48640, -327424, -785664, -859392, -435456, -82944]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[36007200, 359162850, 1475330895, 3280381173, 4332061359, 3484544913, 1669560174, 436376484, 47711592], [714730, -34828596, -328576482, -1137058884, -1996187004, -1947492396, -1064229192, -303240672, -34852032], [-12524243, -104086347, -326470392, -475454610, -286487604, 25370172, 115082856, 49968576, 6718464], [1036356, 15354468, 75843756, 167463180, 183381408, 101694528, 26220672, 2239488], [1135865, 7348905, 15720210, 12875436, 2104056, -2083968, -746496], [-149224, -1028640, -2478168, -2661984, -1321920, -248832], [-12, 1140, 3384, 1728]]
def e0_stable_m14_den : List (List ℤ) := [[2553600, 25178880, 102578112, 226965888, 299251584, 241118208, 116033472, 30513024, 3359232], [1933440, 16079424, 52514496, 88077888, 82057536, 42332544, 11104128, 1119744], [182400, 1008960, 1472832, -312768, -2234304, -1648512, -373248], [-72960, -491136, -1178496, -1289088, -653184, -124416]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[154508000, 1592384510, 6895464405, 16566382521, 24412625559, 22922017713, 13734704088, 5073877908, 1050949728, 93218688], [-20940170, -386252900, -2434581024, -7583942502, -13442115078, -14370650154, -9396620460, -3660664752, -776962368, -68864256], [-54219561, -441985555, -1356069234, -1875765654, -811965924, 835523424, 1246621104, 644086080, 151725312, 13436928], [12813710, 136196718, 564847284, 1165759560, 1293429816, 779080032, 238287744, 28740096], [4191635, 23242845, 31128708, -23360796, -85218048, -71663616, -24758784, -2985984], [-1396950, -9445054, -22664844, -24662448, -12405312, -2343168], [99176, 669224, 1603824, 1744704, 877824, 165888]]
def e0_stable_m15_den : List (List ℤ) := [[11065600, 114215680, 494862912, 1188675072, 1750688640, 1643348736, 985048128, 364290048, 75582720, 6718464], [6675840, 56758464, 191336256, 335389248, 332237376, 186810624, 55427328, 6718464], [-498560, -5982656, -26609472, -57128256, -65012544, -39833856, -12317184, -1492992], [-437760, -2946816, -7070976, -7734528, -3919104, -746496], [48640, 327424, 785664, 859392, 435456, 82944]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨0, 3, 1⟩ ⟨8, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 10, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 10, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨16, 0, 10, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_k2_m00_num : List ℤ := [29, 18]
def e1_k2_m00_den : List ℤ := [38, 24]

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

def e1_k2_m01_num : List ℤ := [2219, 2973, 990]
def e1_k2_m01_den : List ℤ := [2432, 3360, 1152]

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

def e1_k2_m02_num : List ℤ := [407, 528, 171]
def e1_k2_m02_den : List ℤ := [684, 888, 288]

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

def e1_k2_m04_num : List ℤ := [199, 126]
def e1_k2_m04_den : List ℤ := [304, 192]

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

def e1_k2_m08_num : List ℤ := [358, 459, 147]
def e1_k2_m08_den : List ℤ := [456, 592, 192]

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

def e1_k2_m03_num : List ℤ := [16291, 32703, 21852, 4860]
def e1_k2_m03_den : List ℤ := [21888, 44832, 30528, 6912]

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

def e1_k2_m05_num : List ℤ := [1955, 2631, 882]
def e1_k2_m05_den : List ℤ := [2432, 3360, 1152]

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

def e1_k2_m09_num : List ℤ := [6817, 13653, 9096, 2016]
def e1_k2_m09_den : List ℤ := [7296, 14944, 10176, 2304]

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

def e1_k2_m06_num : List ℤ := [1331, 1752, 576]
def e1_k2_m06_den : List ℤ := [2736, 3552, 1152]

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

def e1_k2_m10_num : List ℤ := [844, 1089, 351]
def e1_k2_m10_den : List ℤ := [1368, 1776, 576]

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

def e1_k2_m12_num : List ℤ := [617, 798, 258]
def e1_k2_m12_den : List ℤ := [912, 1184, 384]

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

def e1_k2_m07_num : List ℤ := [13915, 28041, 18828, 4212]
def e1_k2_m07_den : List ℤ := [21888, 44832, 30528, 6912]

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

def e1_k2_m11_num : List ℤ := [16771, 33591, 22392, 4968]
def e1_k2_m11_den : List ℤ := [21888, 44832, 30528, 6912]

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

def e1_k2_m13_num : List ℤ := [6025, 12099, 8088, 1800]
def e1_k2_m13_den : List ℤ := [7296, 14944, 10176, 2304]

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

def e1_k2_m14_num : List ℤ := [1391, 1818, 594]
def e1_k2_m14_den : List ℤ := [2736, 3552, 1152]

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

def e1_k2_m15_num : List ℤ := [14395, 28929, 19368, 4320]
def e1_k2_m15_den : List ℤ := [21888, 44832, 30528, 6912]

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

def e1_k3_m00_num : List ℤ := [523, 645, 198]
def e1_k3_m00_den : List ℤ := [190, 234, 72]

theorem e1_k3_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m00_num t ∧ 0 < uni e1_k3_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m00_num t ∧ 0 < uni e1_k3_m00_den t := by
  constructor
  · exact ray_pos e1_k3_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m00_den (3) (by decide +kernel) t hl

def e1_k3_m01_num : List ℤ := [17369, 38959, 28236, 6660]
def e1_k3_m01_den : List ℤ := [6080, 13568, 9792, 2304]

theorem e1_k3_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m01_num t ∧ 0 < uni e1_k3_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m01_num t ∧ 0 < uni e1_k3_m01_den t := by
  constructor
  · exact ray_pos e1_k3_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m01_den (3) (by decide +kernel) t hl

def e1_k3_m02_num : List ℤ := [15760, 31845, 21105, 4590]
def e1_k3_m02_den : List ℤ := [5320, 11112, 7632, 1728]

theorem e1_k3_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m02_num t ∧ 0 < uni e1_k3_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m02_num t ∧ 0 < uni e1_k3_m02_den t := by
  constructor
  · exact ray_pos e1_k3_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m02_den (3) (by decide +kernel) t hl

def e1_k3_m04_num : List ℤ := [44605, 78939, 46260, 8964]
def e1_k3_m04_den : List ℤ := [18240, 31584, 18144, 3456]

theorem e1_k3_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m04_num t ∧ 0 < uni e1_k3_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m04_num t ∧ 0 < uni e1_k3_m04_den t := by
  constructor
  · exact ray_pos e1_k3_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m04_den (3) (by decide +kernel) t hl

def e1_k3_m08_num : List ℤ := [45611, 81246, 48069, 9450]
def e1_k3_m08_den : List ℤ := [16720, 29712, 17568, 3456]

theorem e1_k3_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m08_num t ∧ 0 < uni e1_k3_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m08_num t ∧ 0 < uni e1_k3_m08_den t := by
  constructor
  · exact ray_pos e1_k3_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m08_den (3) (by decide +kernel) t hl

def e1_k3_m03_num : List ℤ := [130511, 395719, 441918, 215388, 38664]
def e1_k3_m03_den : List ℤ := [42560, 131456, 149952, 74880, 13824]

theorem e1_k3_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m03_num t ∧ 0 < uni e1_k3_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m03_num t ∧ 0 < uni e1_k3_m03_den t := by
  constructor
  · exact ray_pos e1_k3_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m03_den (3) (by decide +kernel) t hl

def e1_k3_m05_num : List ℤ := [93008, 258485, 262707, 116172, 18900]
def e1_k3_m05_den : List ℤ := [36480, 99648, 99456, 43200, 6912]

theorem e1_k3_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m05_num t ∧ 0 < uni e1_k3_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m05_num t ∧ 0 < uni e1_k3_m05_den t := by
  constructor
  · exact ray_pos e1_k3_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m05_den (3) (by decide +kernel) t hl

def e1_k3_m09_num : List ℤ := [189407, 528639, 540618, 241200, 39744]
def e1_k3_m09_den : List ℤ := [66880, 185728, 189120, 84096, 13824]

theorem e1_k3_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m09_num t ∧ 0 < uni e1_k3_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m09_num t ∧ 0 < uni e1_k3_m09_den t := by
  constructor
  · exact ray_pos e1_k3_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m09_den (3) (by decide +kernel) t hl

def e1_k3_m06_num : List ℤ := [339019, 863187, 814194, 337392, 51840]
def e1_k3_m06_den : List ℤ := [127680, 330528, 316512, 133056, 20736]

theorem e1_k3_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m06_num t ∧ 0 < uni e1_k3_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m06_num t ∧ 0 < uni e1_k3_m06_den t := by
  constructor
  · exact ray_pos e1_k3_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m06_den (3) (by decide +kernel) t hl

def e1_k3_m10_num : List ℤ := [343829, 882906, 840537, 351972, 54756]
def e1_k3_m10_den : List ℤ := [117040, 308304, 301248, 129600, 20736]

theorem e1_k3_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m10_num t ∧ 0 < uni e1_k3_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m10_num t ∧ 0 < uni e1_k3_m10_den t := by
  constructor
  · exact ray_pos e1_k3_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m10_den (3) (by decide +kernel) t hl

def e1_k3_m12_num : List ℤ := [485699, 1126065, 975006, 373626, 53460]
def e1_k3_m12_den : List ℤ := [200640, 456864, 389088, 146880, 20736]

theorem e1_k3_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m12_num t ∧ 0 < uni e1_k3_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m12_num t ∧ 0 < uni e1_k3_m12_den t := by
  constructor
  · exact ray_pos e1_k3_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m12_den (3) (by decide +kernel) t hl

def e1_k3_m07_num : List ℤ := [704624, 2506979, 3509307, 2417094, 819612, 109512]
def e1_k3_m07_den : List ℤ := [255360, 916416, 1294080, 899136, 307584, 41472]

theorem e1_k3_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m07_num t ∧ 0 < uni e1_k3_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m07_num t ∧ 0 < uni e1_k3_m07_den t := by
  constructor
  · exact ray_pos e1_k3_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m07_den (3) (by decide +kernel) t hl

def e1_k3_m11_num : List ℤ := [1424057, 5097195, 7184544, 4988052, 1707264, 230688]
def e1_k3_m11_den : List ℤ := [468160, 1701376, 2438208, 1723392, 601344, 82944]

theorem e1_k3_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m11_num t ∧ 0 < uni e1_k3_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m11_num t ∧ 0 < uni e1_k3_m11_den t := by
  constructor
  · exact ray_pos e1_k3_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m11_den (3) (by decide +kernel) t hl

def e1_k3_m13_num : List ℤ := [1013176, 3371683, 4405923, 2834082, 899208, 112752]
def e1_k3_m13_den : List ℤ := [401280, 1315008, 1691904, 1071936, 335232, 41472]

theorem e1_k3_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m13_num t ∧ 0 < uni e1_k3_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m13_num t ∧ 0 < uni e1_k3_m13_den t := by
  constructor
  · exact ray_pos e1_k3_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m13_den (3) (by decide +kernel) t hl

def e1_k3_m14_num : List ℤ := [3694517, 11430177, 14023476, 8533782, 2577096, 309096]
def e1_k3_m14_den : List ℤ := [1404480, 4401888, 5464800, 3362688, 1026432, 124416]

theorem e1_k3_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m14_num t ∧ 0 < uni e1_k3_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m14_num t ∧ 0 < uni e1_k3_m14_den t := by
  constructor
  · exact ray_pos e1_k3_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m14_den (3) (by decide +kernel) t hl

def e1_k3_m15_num : List ℤ := [7681480, 31537141, 53222703, 47294928, 23357916, 6083424, 653184]
def e1_k3_m15_den : List ℤ := [2808960, 11612736, 19733376, 17654976, 8778240, 2301696, 248832]

theorem e1_k3_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k3_m15_num t ∧ 0 < uni e1_k3_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k3_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k3_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k3_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k3_m15_num t ∧ 0 < uni e1_k3_m15_den t := by
  constructor
  · exact ray_pos e1_k3_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k3_m15_den (3) (by decide +kernel) t hl

def e1_stable_m00_num : List (List ℤ) := [[1657, 2049, 630], [-1512, -1872, -576], [378, 468, 144]]
def e1_stable_m00_den : List (List ℤ) := [[190, 234, 72]]

theorem e1_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[315204, 2073579, 4926762, 5405751, 2760804, 529740], [-286957, -1896783, -4523490, -4980798, -2550204, -489888], [72227, 478233, 1143144, 1263060, 648000, 124416], [-6, 570, 1692, 864]]
def e1_stable_m01_den : List (List ℤ) := [[36480, 245568, 589248, 644544, 326592, 62208]]

theorem e1_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[158216, 1283570, 3646581, 4826241, 3267837, 1100709, 146286], [-173302, -1370136, -3792696, -4856706, -3163320, -1018656, -128304], [61423, 475393, 1273326, 1548774, 943380, 278640, 31104], [-5902, -45842, -115584, -121248, -57456, -10368], [-3, 285, 846, 432]]
def e1_stable_m02_den : List (List ℤ) := [[19760, 142136, 380568, 496440, 338040, 115344, 15552], [-3040, -20464, -49104, -53712, -27216, -5184]]

theorem e1_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[206168, 1440062, 3998565, 5749704, 4500549, 1808244, 290628], [-105202, -801740, -2466255, -3941145, -3407562, -1491048, -256608], [-16673, -68834, -9303, 291978, 489024, 298080, 62208], [12933, 81001, 189282, 212040, 109728, 20736], [-6, 570, 1692, 864]]
def e1_stable_m04_den : List (List ℤ) := [[18240, 141024, 417408, 616896, 485568, 194400, 31104], [6080, 40928, 98208, 107424, 54432, 10368]]

theorem e1_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[345840, 2855136, 8945010, 13872735, 11386170, 4727079, 780030], [-191272, -1753356, -6132807, -10529001, -9427752, -4203900, -734832], [-50990, -237087, -98145, 854118, 1468368, 890352, 186624], [35567, 242757, 586584, 641628, 325296, 62208], [3, -285, -846, -432]]
def e1_stable_m08_den : List (List ℤ) := [[45600, 361680, 1104912, 1689552, 1375056, 567648, 93312], [18240, 122784, 294624, 322272, 163296, 31104]]

theorem e1_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[3758964, 29882967, 84224124, 111488319, 75760758, 25638444, 3423384], [-4109857, -31952871, -87929640, -112844880, -73898568, -23942304, -3032640], [1462921, 11148429, 29727090, 36326016, 22302864, 6640704, 746496], [-141028, -1071252, -2684808, -2839968, -1363392, -248832], [-60, 5700, 16920, 8640]]
def e1_stable_m03_den : List (List ℤ) := [[474240, 3411264, 9133632, 11914560, 8112960, 2768256, 373248], [-72960, -491136, -1178496, -1289088, -653184, -124416]]

theorem e1_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[1228188, 8422689, 23118813, 33138963, 26013231, 10511208, 1700028], [-624111, -4692081, -14310819, -22842783, -19850022, -8749944, -1516320], [-97738, -387111, -7209, 1751922, 2908224, 1780704, 373248], [77231, 476907, 1110582, 1255608, 655776, 124416], [-42, 3990, 11844, 6048]]
def e1_stable_m05_den : List (List ℤ) := [[109440, 846144, 2504448, 3701376, 2913408, 1166400, 186624], [36480, 245568, 589248, 644544, 326592, 62208]]

theorem e1_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[456220, 3684933, 11418708, 17668089, 14554242, 6082128, 1010880], [-251411, -2278673, -7911492, -13558824, -12194280, -5476896, -964224], [-66337, -295257, -87822, 1146960, 1942272, 1181952, 248832], [47180, 317420, 764808, 844128, 432000, 82944]]
def e1_stable_m09_den : List (List ℤ) := [[60800, 482240, 1473216, 2252736, 1833408, 756864, 124416], [24320, 163712, 392832, 429696, 217728, 41472]]

theorem e1_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[2510840, 20306078, 65006697, 108431406, 102549753, 55321866, 15843600, 1866240], [-1710914, -14348820, -48237681, -84605715, -83447766, -46357272, -13475808, -1586304], [10515, 698232, 4910715, 12949650, 16177320, 10266912, 3172608, 373248], [194903, 1326363, 3183870, 3442968, 1716768, 321408], [-25396, -171604, -410232, -443232, -221184, -41472]]
def e1_stable_m06_den : List (List ℤ) := [[237120, 1942752, 6272448, 10524096, 10013760, 5440608, 1570752, 186624], [42560, 286496, 687456, 751968, 381024, 72576], [-12160, -81856, -196416, -214848, -108864, -20736]]

theorem e1_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[4072560, 39977796, 144637200, 260183961, 258030846, 143656497, 42089544, 5047596], [-3033820, -30539676, -116270523, -220105485, -226676718, -129103470, -38150028, -4548960], [-217260, 211419, 10366191, 34783614, 46528020, 30180600, 9424512, 1119744], [543759, 4048209, 10040184, 10640376, 5148360, 948672], [-69433, -541839, -1362204, -1418148, -673920, -124416], [-42, 3990, 11844, 6048]]
def e1_stable_m10_den : List (List ℤ) := [[592800, 4975440, 16533936, 28593648, 28013040, 15629760, 4618944, 559872], [145920, 982272, 2356992, 2578176, 1306368, 248832], [-36480, -245568, -589248, -644544, -326592, -62208]]

theorem e1_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[2781480, 23194434, 79864371, 148613400, 161761617, 102819132, 35238402, 5012604], [-369486, -5472588, -27894393, -69353415, -94706172, -72148158, -28556388, -4548960], [-835583, -5886270, -15548517, -18516114, -7082964, 4644216, 4805568, 1119744], [96515, 1061583, 4324482, 8435772, 8431128, 4074624, 746496], [76084, 489246, 1162674, 1303884, 668736, 124416], [-30, 2850, 8460, 4320]]
def e1_stable_m12_den : List (List ℤ) := [[273600, 2443680, 8799552, 16766784, 18387648, 11656224, 3965760, 559872], [200640, 1569504, 4714272, 7080480, 5663520, 2301696, 373248], [36480, 245568, 589248, 644544, 326592, 62208]]

theorem e1_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[14950380, 118953669, 377390583, 627682581, 594272133, 321593490, 92463444, 10935000], [-10155531, -84076281, -280643535, -491542371, -486142398, -271342548, -79286040, -9377856], [78788, 4303083, 29278143, 76382082, 95536584, 60952176, 18942336, 2239488], [1160047, 7785903, 18624978, 20290824, 10218960, 1928448], [-151720, -1004052, -2385756, -2604744, -1316736, -248832], [12, -1140, -3384, -1728]]
def e1_stable_m07_den : List (List ℤ) := [[1422720, 11656512, 37634688, 63144576, 60082560, 32643648, 9424512, 1119744], [255360, 1718976, 4124736, 4511808, 2286144, 435456], [-72960, -491136, -1178496, -1289088, -653184, -124416]]

theorem e1_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[5366380, 51689433, 185514474, 333088533, 330912648, 184909716, 54416448, 6555168], [-3988255, -39685273, -150204018, -283984722, -293213196, -167772384, -49836384, -5971968], [-275471, 444687, 13975068, 45782460, 61131888, 39823488, 12503808, 1492992], [718558, 5273110, 13038348, 13919184, 6804864, 1264896], [-92144, -705024, -1764720, -1853856, -891648, -165888], [-48, 4560, 13536, 6912]]
def e1_stable_m11_den : List (List ℤ) := [[790400, 6633920, 22045248, 38124864, 37350720, 20839680, 6158592, 746496], [194560, 1309696, 3142656, 3437568, 1741824, 331776], [-48640, -327424, -785664, -859392, -435456, -82944]]

theorem e1_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[1839620, 15082511, 51353253, 95065011, 103472451, 66002202, 22742856, 3254256], [-240369, -3582047, -18130077, -44828217, -61197066, -46806336, -18635184, -2985984], [-548488, -3797519, -9908403, -11710710, -4368168, 3162240, 3203712, 746496], [65265, 709085, 2855346, 5545944, 5565888, 2706048, 497664], [50468, 321036, 762336, 862992, 445824, 82944], [-24, 2280, 6768, 3456]]
def e1_stable_m13_den : List (List ℤ) := [[182400, 1629120, 5866368, 11177856, 12258432, 7770816, 2643840, 373248], [133760, 1046336, 3142848, 4720320, 3775680, 1534464, 248832], [24320, 163712, 392832, 429696, 217728, 41472]]

theorem e1_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[33619080, 320392290, 1249446879, 2635498026, 3312236853, 2551188474, 1179858798, 300318840, 32280120], [-10346622, -122639940, -586880991, -1474771077, -2138410044, -1843636626, -928900548, -251487504, -28133568], [-9456419, -71431056, -192576735, -208606482, -10082232, 174391380, 153270792, 53327808, 6718464], [2928441, 27442965, 101082078, 186564276, 184269816, 96896736, 24727680, 2239488], [764850, 4797264, 9550998, 6227712, -1202040, -2706048, -746496], [-149450, -1026594, -2469492, -2657232, -1321920, -248832], [-12, 1140, 3384, 1728]]
def e1_stable_m14_den : List (List ℤ) := [[3556800, 33409440, 129056256, 270765504, 339640128, 261856800, 121492224, 31072896, 3359232], [2061120, 16720032, 53103456, 86798304, 79333344, 40590720, 10730880, 1119744], [72960, 272256, -294912, -2246400, -3214080, -1835136, -373248], [-72960, -491136, -1178496, -1289088, -653184, -124416]]

theorem e1_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[22221620, 208560875, 806116323, 1693523061, 2127302217, 1641510036, 761566860, 194578848, 20995200], [-6790933, -80100855, -381016197, -954066321, -1383200118, -1195559352, -604782288, -164462400, -18475776], [-6204814, -46055397, -122612319, -130908366, -2202552, 116658144, 101772288, 35458560, 4478976], [1947141, 18065237, 66122334, 121930848, 120958272, 64001664, 16422912, 1492992], [504746, 3127258, 6225708, 4149504, -729216, -1783296, -497664], [-99176, -669224, -1603824, -1744704, -877824, -165888]]
def e1_stable_m15_den : List (List ℤ) := [[2371200, 22272960, 86037504, 180510336, 226426752, 174571200, 80994816, 20715264, 2239488], [1374080, 11146688, 35402304, 57865536, 52888896, 27060480, 7153920, 746496], [48640, 181504, -196608, -1497600, -2142720, -1223424, -248832], [-48640, -327424, -785664, -859392, -435456, -82944]]

theorem e1_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨8, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨0, 3, 1⟩ ⟨8, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨4, 0, 8, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨4, 0, 8, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨4, 0, 8, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨16, 0, 9, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨16, 0, 9, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨16, 0, 9, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR10
