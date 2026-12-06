module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR04E1Fixed

def e1_k4_m00_num : List ℤ := [409, 384, 90]
def e1_k4_m00_den : List ℤ := [325, 306, 72]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e1_k4_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m00_num t ∧ 0 < uni e1_k4_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m00_num t ∧ 0 < uni e1_k4_m00_den t := by
  constructor
  · exact ray_pos e1_k4_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m00_den (3) (by decide +kernel) t hl

def e1_k4_m01_num : List ℤ := [232135, 353859, 178704, 29916]
def e1_k4_m01_den : List ℤ := [156000, 240480, 122688, 20736]

theorem e1_k4_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m01_num t ∧ 0 < uni e1_k4_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m01_num t ∧ 0 < uni e1_k4_m01_den t := by
  constructor
  · exact ray_pos e1_k4_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m01_den (3) (by decide +kernel) t hl

def e1_k4_m02_num : List ℤ := [66730, 97977, 47745, 7722]
def e1_k4_m02_den : List ℤ := [71500, 106320, 52560, 8640]

theorem e1_k4_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m02_num t ∧ 0 < uni e1_k4_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m02_num t ∧ 0 < uni e1_k4_m02_den t := by
  constructor
  · exact ray_pos e1_k4_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m02_den (3) (by decide +kernel) t hl

def e1_k4_m04_num : List ℤ := [197165, 272145, 125028, 19116]
def e1_k4_m04_den : List ℤ := [182000, 249360, 113760, 17280]

theorem e1_k4_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m04_num t ∧ 0 < uni e1_k4_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m04_num t ∧ 0 < uni e1_k4_m04_den t := by
  constructor
  · exact ray_pos e1_k4_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m04_den (3) (by decide +kernel) t hl

def e1_k4_m08_num : List ℤ := [10336, 9675, 2259]
def e1_k4_m08_den : List ℤ := [7800, 7344, 1728]

theorem e1_k4_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m08_num t ∧ 0 < uni e1_k4_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m08_num t ∧ 0 < uni e1_k4_m08_den t := by
  constructor
  · exact ray_pos e1_k4_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m08_den (3) (by decide +kernel) t hl

def e1_k4_m03_num : List ℤ := [9977425, 20482335, 15706314, 5331420, 675864]
def e1_k4_m03_den : List ℤ := [8580000, 17906400, 13962240, 4821120, 622080]

theorem e1_k4_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m03_num t ∧ 0 < uni e1_k4_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m03_num t ∧ 0 < uni e1_k4_m03_den t := by
  constructor
  · exact ray_pos e1_k4_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m03_den (3) (by decide +kernel) t hl

def e1_k4_m05_num : List ℤ := [7168475, 14061690, 10297575, 3337524, 404028]
def e1_k4_m05_den : List ℤ := [5460000, 10756800, 7901280, 2566080, 311040]

theorem e1_k4_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m05_num t ∧ 0 < uni e1_k4_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m05_num t ∧ 0 < uni e1_k4_m05_den t := by
  constructor
  · exact ray_pos e1_k4_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m05_den (3) (by decide +kernel) t hl

def e1_k4_m09_num : List ℤ := [80845, 123093, 62064, 10368]
def e1_k4_m09_den : List ℤ := [52000, 80160, 40896, 6912]

theorem e1_k4_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m09_num t ∧ 0 < uni e1_k4_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m09_num t ∧ 0 < uni e1_k4_m09_den t := by
  constructor
  · exact ray_pos e1_k4_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m09_den (3) (by decide +kernel) t hl

def e1_k4_m06_num : List ℤ := [116755, 169287, 81360, 12960]
def e1_k4_m06_den : List ℤ := [154000, 223920, 108000, 17280]

theorem e1_k4_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m06_num t ∧ 0 < uni e1_k4_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m06_num t ∧ 0 < uni e1_k4_m06_den t := by
  constructor
  · exact ray_pos e1_k4_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m06_den (3) (by decide +kernel) t hl

def e1_k4_m10_num : List ℤ := [428980, 628707, 305685, 49302]
def e1_k4_m10_den : List ℤ := [429000, 637920, 315360, 51840]

theorem e1_k4_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m10_num t ∧ 0 < uni e1_k4_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m10_num t ∧ 0 < uni e1_k4_m10_den t := by
  constructor
  · exact ray_pos e1_k4_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m10_den (3) (by decide +kernel) t hl

def e1_k4_m12_num : List ℤ := [627895, 864165, 395784, 60318]
def e1_k4_m12_den : List ℤ := [546000, 748080, 341280, 51840]

theorem e1_k4_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m12_num t ∧ 0 < uni e1_k4_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m12_num t ∧ 0 < uni e1_k4_m12_den t := by
  constructor
  · exact ray_pos e1_k4_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m12_den (3) (by decide +kernel) t hl

def e1_k4_m07_num : List ℤ := [4563325, 9256290, 7008201, 2346840, 293220]
def e1_k4_m07_den : List ℤ := [4620000, 9489600, 7270560, 2462400, 311040]

theorem e1_k4_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m07_num t ∧ 0 < uni e1_k4_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m07_num t ∧ 0 < uni e1_k4_m07_den t := by
  constructor
  · exact ray_pos e1_k4_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m07_den (3) (by decide +kernel) t hl

def e1_k4_m11_num : List ℤ := [3516475, 7214145, 5526918, 1873800, 237168]
def e1_k4_m11_den : List ℤ := [2860000, 5968800, 4654080, 1607040, 207360]

theorem e1_k4_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m11_num t ∧ 0 < uni e1_k4_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m11_num t ∧ 0 < uni e1_k4_m11_den t := by
  constructor
  · exact ray_pos e1_k4_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m11_den (3) (by decide +kernel) t hl

def e1_k4_m13_num : List ℤ := [2510825, 4919130, 3596985, 1163808, 140616]
def e1_k4_m13_den : List ℤ := [1820000, 3585600, 2633760, 855360, 103680]

theorem e1_k4_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m13_num t ∧ 0 < uni e1_k4_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m13_num t ∧ 0 < uni e1_k4_m13_den t := by
  constructor
  · exact ray_pos e1_k4_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m13_den (3) (by decide +kernel) t hl

def e1_k4_m14_num : List ℤ := [4953845, 9447213, 6734286, 2126790, 251100]
def e1_k4_m14_den : List ℤ := [6006000, 11504880, 8242560, 2617920, 311040]

theorem e1_k4_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m14_num t ∧ 0 < uni e1_k4_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m14_num t ∧ 0 < uni e1_k4_m14_den t := by
  constructor
  · exact ray_pos e1_k4_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m14_den (3) (by decide +kernel) t hl

def e1_k4_m15_num : List ℤ := [21109075, 52516140, 52081911, 25737102, 6337440, 622080]
def e1_k4_m15_den : List ℤ := [20020000, 50361600, 50484960, 25211520, 6272640, 622080]

theorem e1_k4_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k4_m15_num t ∧ 0 < uni e1_k4_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k4_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k4_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k4_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k4_m15_num t ∧ 0 < uni e1_k4_m15_den t := by
  constructor
  · exact ray_pos e1_k4_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k4_m15_den (3) (by decide +kernel) t hl

def e1_k5_m00_num : List ℤ := [1705, 1608, 378]
def e1_k5_m00_den : List ℤ := [325, 306, 72]

theorem e1_k5_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m00_num t ∧ 0 < uni e1_k5_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m00_num t ∧ 0 < uni e1_k5_m00_den t := by
  constructor
  · exact ray_pos e1_k5_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m00_den (3) (by decide +kernel) t hl

def e1_k5_m01_num : List ℤ := [227975, 387255, 213300, 38340]
def e1_k5_m01_den : List ℤ := [41600, 70368, 38592, 6912]

theorem e1_k5_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m01_num t ∧ 0 < uni e1_k5_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m01_num t ∧ 0 < uni e1_k5_m01_den t := by
  constructor
  · exact ray_pos e1_k5_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m01_den (3) (by decide +kernel) t hl

def e1_k5_m02_num : List ℤ := [58105, 90678, 46251, 7722]
def e1_k5_m02_den : List ℤ := [11700, 18816, 9936, 1728]

theorem e1_k5_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m02_num t ∧ 0 < uni e1_k5_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m02_num t ∧ 0 < uni e1_k5_m02_den t := by
  constructor
  · exact ray_pos e1_k5_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m02_den (3) (by decide +kernel) t hl

def e1_k5_m04_num : List ℤ := [217475, 292443, 130104, 19116]
def e1_k5_m04_den : List ℤ := [41600, 54768, 23904, 3456]

theorem e1_k5_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m04_num t ∧ 0 < uni e1_k5_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m04_num t ∧ 0 < uni e1_k5_m04_den t := by
  constructor
  · exact ray_pos e1_k5_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m04_den (3) (by decide +kernel) t hl

def e1_k5_m08_num : List ℤ := [67645, 90830, 40491, 5994]
def e1_k5_m08_den : List ℤ := [13000, 17440, 7776, 1152]

theorem e1_k5_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m08_num t ∧ 0 < uni e1_k5_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m08_num t ∧ 0 < uni e1_k5_m08_den t := by
  constructor
  · exact ray_pos e1_k5_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m08_den (3) (by decide +kernel) t hl

def e1_k5_m03_num : List ℤ := [1946975, 4514385, 3857742, 1438884, 197640]
def e1_k5_m03_den : List ℤ := [374400, 882912, 769536, 293760, 41472]

theorem e1_k5_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m03_num t ∧ 0 < uni e1_k5_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m03_num t ∧ 0 < uni e1_k5_m03_den t := by
  constructor
  · exact ray_pos e1_k5_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m03_den (3) (by decide +kernel) t hl

def e1_k5_m05_num : List ℤ := [1817680, 3815607, 2933127, 981612, 120852]
def e1_k5_m05_den : List ℤ := [332800, 687744, 519840, 171072, 20736]

theorem e1_k5_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m05_num t ∧ 0 < uni e1_k5_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m05_num t ∧ 0 < uni e1_k5_m05_den t := by
  constructor
  · exact ray_pos e1_k5_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m05_den (3) (by decide +kernel) t hl

def e1_k5_m09_num : List ℤ := [1130995, 2373245, 1826058, 613152, 76032]
def e1_k5_m09_den : List ℤ := [208000, 435040, 333696, 111744, 13824]

theorem e1_k5_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m09_num t ∧ 0 < uni e1_k5_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m09_num t ∧ 0 < uni e1_k5_m09_den t := by
  constructor
  · exact ray_pos e1_k5_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m09_den (3) (by decide +kernel) t hl

def e1_k5_m06_num : List ℤ := [1852475, 3637377, 2637666, 838080, 98496]
def e1_k5_m06_den : List ℤ := [374400, 742512, 543744, 174528, 20736]

theorem e1_k5_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m06_num t ∧ 0 < uni e1_k5_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m06_num t ∧ 0 < uni e1_k5_m06_den t := by
  constructor
  · exact ray_pos e1_k5_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m06_den (3) (by decide +kernel) t hl

def e1_k5_m10_num : List ℤ := [576055, 1128940, 817389, 259596, 30564]
def e1_k5_m10_den : List ℤ := [117000, 234960, 174624, 57024, 6912]

theorem e1_k5_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m10_num t ∧ 0 < uni e1_k5_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m10_num t ∧ 0 < uni e1_k5_m10_den t := by
  constructor
  · exact ray_pos e1_k5_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m10_den (3) (by decide +kernel) t hl

def e1_k5_m12_num : List ℤ := [1078495, 1881515, 1225074, 352782, 37908]
def e1_k5_m12_den : List ℤ := [208000, 357040, 229056, 65088, 6912]

theorem e1_k5_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m12_num t ∧ 0 < uni e1_k5_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m12_num t ∧ 0 < uni e1_k5_m12_den t := by
  constructor
  · exact ray_pos e1_k5_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m12_den (3) (by decide +kernel) t hl

def e1_k5_m07_num : List ℤ := [15520720, 42222063, 45191601, 23788998, 6160212, 627912]
def e1_k5_m07_den : List ℤ := [2995200, 8186496, 8805024, 4658688, 1213056, 124416]

theorem e1_k5_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m07_num t ∧ 0 < uni e1_k5_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m07_num t ∧ 0 < uni e1_k5_m07_den t := by
  constructor
  · exact ray_pos e1_k5_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m07_den (3) (by decide +kernel) t hl

def e1_k5_m11_num : List ℤ := [9654955, 26241775, 28069032, 14773860, 3829248, 391392]
def e1_k5_m11_den : List ℤ := [1872000, 5163360, 5613504, 3007872, 794880, 82944]

theorem e1_k5_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m11_num t ∧ 0 < uni e1_k5_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m11_num t ∧ 0 < uni e1_k5_m11_den t := by
  constructor
  · exact ray_pos e1_k5_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m11_den (3) (by decide +kernel) t hl

def e1_k5_m13_num : List ℤ := [9017360, 22534915, 22120293, 10688274, 2546856, 239760]
def e1_k5_m13_den : List ℤ := [1664000, 4104320, 3974688, 1895040, 445824, 41472]

theorem e1_k5_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m13_num t ∧ 0 < uni e1_k5_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m13_num t ∧ 0 < uni e1_k5_m13_den t := by
  constructor
  · exact ray_pos e1_k5_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m13_den (3) (by decide +kernel) t hl

def e1_k5_m14_num : List ℤ := [9182455, 21697705, 20276196, 9376686, 2147688, 195048]
def e1_k5_m14_den : List ℤ := [1872000, 4461360, 4203744, 1960128, 452736, 41472]

theorem e1_k5_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m14_num t ∧ 0 < uni e1_k5_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m14_num t ∧ 0 < uni e1_k5_m14_den t := by
  constructor
  · exact ray_pos e1_k5_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m14_den (3) (by decide +kernel) t hl

def e1_k5_m15_num : List ℤ := [76964240, 240119195, 307742247, 207494496, 77677164, 15318720, 1244160]
def e1_k5_m15_den : List ℤ := [14976000, 46922880, 60398112, 40903488, 15382656, 3048192, 248832]

theorem e1_k5_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k5_m15_num t ∧ 0 < uni e1_k5_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k5_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k5_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k5_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k5_m15_num t ∧ 0 < uni e1_k5_m15_den t := by
  constructor
  · exact ray_pos e1_k5_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k5_m15_den (3) (by decide +kernel) t hl

def e1_k6_m00_num : List ℤ := [4297, 4056, 954]
def e1_k6_m00_den : List ℤ := [325, 306, 72]

theorem e1_k6_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m00_num t ∧ 0 < uni e1_k6_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m00_num t ∧ 0 < uni e1_k6_m00_den t := by
  constructor
  · exact ray_pos e1_k6_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m00_den (3) (by decide +kernel) t hl

def e1_k6_m01_num : List ℤ := [1534948, 4247421, 4253787, 1823904, 283500]
def e1_k6_m01_den : List ℤ := [114400, 315712, 314784, 134208, 20736]

theorem e1_k6_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m01_num t ∧ 0 < uni e1_k6_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m01_num t ∧ 0 < uni e1_k6_m01_den t := by
  constructor
  · exact ray_pos e1_k6_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m01_den (3) (by decide +kernel) t hl

def e1_k6_m02_num : List ℤ := [1339460, 3476004, 3264741, 1310769, 190026]
def e1_k6_m02_den : List ℤ := [100100, 261948, 250272, 103248, 15552]

theorem e1_k6_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m02_num t ∧ 0 < uni e1_k6_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m02_num t ∧ 0 < uni e1_k6_m02_den t := by
  constructor
  · exact ray_pos e1_k6_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m02_den (3) (by decide +kernel) t hl

def e1_k6_m04_num : List ℤ := [6500624, 13628403, 10409301, 3436452, 413100]
def e1_k6_m04_den : List ℤ := [514800, 1077504, 812592, 263520, 31104]

theorem e1_k6_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m04_num t ∧ 0 < uni e1_k6_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m04_num t ∧ 0 < uni e1_k6_m04_den t := by
  constructor
  · exact ray_pos e1_k6_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m04_den (3) (by decide +kernel) t hl

def e1_k6_m08_num : List ℤ := [6474632, 13716786, 10480041, 3449223, 414558]
def e1_k6_m08_den : List ℤ := [486200, 1027176, 784224, 258336, 31104]

theorem e1_k6_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m08_num t ∧ 0 < uni e1_k6_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m08_num t ∧ 0 < uni e1_k6_m08_den t := by
  constructor
  · exact ray_pos e1_k6_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m08_den (3) (by decide +kernel) t hl

def e1_k6_m03_num : List ℤ := [10872508, 39145539, 54935955, 37428210, 12338892, 1572696]
def e1_k6_m03_den : List ℤ := [800800, 2896384, 4097760, 2828160, 950400, 124416]

theorem e1_k6_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m03_num t ∧ 0 < uni e1_k6_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m03_num t ∧ 0 < uni e1_k6_m03_den t := by
  constructor
  · exact ray_pos e1_k6_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m03_den (3) (by decide +kernel) t hl

def e1_k6_m05_num : List ℤ := [13202884, 40951927, 49045722, 28352259, 7913484, 852444]
def e1_k6_m05_den : List ℤ := [1029600, 3184608, 3780192, 2152224, 589248, 62208]

theorem e1_k6_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m05_num t ∧ 0 < uni e1_k6_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m05_num t ∧ 0 < uni e1_k6_m05_den t := by
  constructor
  · exact ray_pos e1_k6_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m05_den (3) (by decide +kernel) t hl

def e1_k6_m09_num : List ℤ := [26279396, 82083789, 98643333, 56993346, 15875136, 1710720]
def e1_k6_m09_den : List ℤ := [1944800, 6053504, 7245600, 4170240, 1157760, 124416]

theorem e1_k6_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m09_num t ∧ 0 < uni e1_k6_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m09_num t ∧ 0 < uni e1_k6_m09_den t := by
  constructor
  · exact ray_pos e1_k6_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m09_den (3) (by decide +kernel) t hl

def e1_k6_m06_num : List ℤ := [46079792, 134936517, 152944569, 83836026, 22241952, 2286144]
def e1_k6_m06_den : List ℤ := [3603600, 10631328, 12153168, 6720192, 1798848, 186624]

theorem e1_k6_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m06_num t ∧ 0 < uni e1_k6_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m06_num t ∧ 0 < uni e1_k6_m06_den t := by
  constructor
  · exact ray_pos e1_k6_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m06_den (3) (by decide +kernel) t hl

def e1_k6_m10_num : List ℤ := [45865880, 135380238, 154070325, 84465045, 22360860, 2294892]
def e1_k6_m10_den : List ℤ := [3403400, 10107432, 11652624, 6513696, 1767744, 186624]

theorem e1_k6_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m10_num t ∧ 0 < uni e1_k6_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m10_num t ∧ 0 < uni e1_k6_m10_den t := by
  constructor
  · exact ray_pos e1_k6_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m10_den (3) (by decide +kernel) t hl

def e1_k6_m12_num : List ℤ := [111344368, 273136503, 261080469, 121879350, 27838890, 2493180]
def e1_k6_m12_den : List ℤ := [8751600, 21406368, 20279088, 9355392, 2109888, 186624]

theorem e1_k6_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m12_num t ∧ 0 < uni e1_k6_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m12_num t ∧ 0 < uni e1_k6_m12_den t := by
  constructor
  · exact ray_pos e1_k6_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m12_den (3) (by decide +kernel) t hl

def e1_k6_m07_num : List ℤ := [7197772, 24993301, 33596754, 21725217, 6713064, 788292]
def e1_k6_m07_den : List ℤ := [554400, 1934112, 2612640, 1697760, 527040, 62208]

theorem e1_k6_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m07_num t ∧ 0 < uni e1_k6_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m07_num t ∧ 0 < uni e1_k6_m07_den t := by
  constructor
  · exact ray_pos e1_k6_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m07_den (3) (by decide +kernel) t hl

def e1_k6_m11_num : List ℤ := [186129596, 736496499, 1178703129, 974211660, 437901444, 101510496, 9494496]
def e1_k6_m11_den : List ℤ := [13613600, 54043328, 87040224, 72665280, 33125760, 7817472, 746496]

theorem e1_k6_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m11_num t ∧ 0 < uni e1_k6_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m11_num t ∧ 0 < uni e1_k6_m11_den t := by
  constructor
  · exact ray_pos e1_k6_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m11_den (3) (by decide +kernel) t hl

def e1_k6_m13_num : List ℤ := [226116548, 781967399, 1089092520, 782974323, 307045458, 62396568, 5143824]
def e1_k6_m13_den : List ℤ := [17503200, 60315936, 83370912, 59268960, 22930560, 4593024, 373248]

theorem e1_k6_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m13_num t ∧ 0 < uni e1_k6_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m13_num t ∧ 0 < uni e1_k6_m13_den t := by
  constructor
  · exact ray_pos e1_k6_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m13_den (3) (by decide +kernel) t hl

def e1_k6_m14_num : List ℤ := [789192784, 2592551457, 3440839761, 2364018480, 888534846, 173603088, 13804344]
def e1_k6_m14_den : List ℤ := [61261200, 202354176, 270391824, 187162272, 70901568, 13965696, 1119744]

theorem e1_k6_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m14_num t ∧ 0 < uni e1_k6_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m14_num t ∧ 0 < uni e1_k6_m14_den t := by
  constructor
  · exact ray_pos e1_k6_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m14_den (3) (by decide +kernel) t hl

def e1_k6_m15_num : List ℤ := [1602380252, 6875094953, 12289426410, 11853050733, 6660697608, 2182056732, 386311680, 28553472]
def e1_k6_m15_den : List ℤ := [122522400, 527230752, 945492000, 915108192, 516127680, 169734528, 30170880, 2239488]

theorem e1_k6_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e1_k6_m15_num t ∧ 0 < uni e1_k6_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e1_k6_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e1_k6_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e1_k6_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e1_k6_m15_num t ∧ 0 < uni e1_k6_m15_den t := by
  constructor
  · exact ray_pos e1_k6_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e1_k6_m15_den (3) (by decide +kernel) t hl

end Tuza32.Cert.CertR04E1Fixed
