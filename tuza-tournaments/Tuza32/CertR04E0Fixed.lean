module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR04E0Fixed

def e0_k4_m00_num : List ℤ := [19, 9]
def e0_k4_m00_den : List ℤ := [25, 12]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_k4_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m00_num t ∧ 0 < uni e0_k4_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m00_num t ∧ 0 < uni e0_k4_m00_den t := by
  constructor
  · exact ray_pos e0_k4_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m00_den (3) (by decide +kernel) t hl

def e0_k4_m01_num : List ℤ := [6017, 6024, 1503]
def e0_k4_m01_den : List ℤ := [6600, 6768, 1728]

theorem e0_k4_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m01_num t ∧ 0 < uni e0_k4_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m01_num t ∧ 0 < uni e0_k4_m01_den t := by
  constructor
  · exact ray_pos e0_k4_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m01_den (3) (by decide +kernel) t hl

def e0_k4_m02_num : List ℤ := [3725, 3777, 954]
def e0_k4_m02_den : List ℤ := [12000, 11760, 2880]

theorem e0_k4_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m02_num t ∧ 0 < uni e0_k4_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m02_num t ∧ 0 < uni e0_k4_m02_den t := by
  constructor
  · exact ray_pos e0_k4_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m02_den (3) (by decide +kernel) t hl

def e0_k4_m04_num : List ℤ := [4345, 4092, 963]
def e0_k4_m04_den : List ℤ := [6500, 6120, 1440]

theorem e0_k4_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m04_num t ∧ 0 < uni e0_k4_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m04_num t ∧ 0 < uni e0_k4_m04_den t := by
  constructor
  · exact ray_pos e0_k4_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m04_den (3) (by decide +kernel) t hl

def e0_k4_m08_num : List ℤ := [4433, 4241, 1014]
def e0_k4_m08_den : List ℤ := [4800, 4704, 1152]

theorem e0_k4_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m08_num t ∧ 0 < uni e0_k4_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m08_num t ∧ 0 < uni e0_k4_m08_den t := by
  constructor
  · exact ray_pos e0_k4_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m08_den (3) (by decide +kernel) t hl

def e0_k4_m03_num : List ℤ := [60995, 92147, 46416, 7794]
def e0_k4_m03_den : List ℤ := [132000, 201360, 102240, 17280]

theorem e0_k4_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m03_num t ∧ 0 < uni e0_k4_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m03_num t ∧ 0 < uni e0_k4_m03_den t := by
  constructor
  · exact ray_pos e0_k4_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m03_den (3) (by decide +kernel) t hl

def e0_k4_m05_num : List ℤ := [351835, 515802, 251685, 40878]
def e0_k4_m05_den : List ℤ := [429000, 637920, 315360, 51840]

theorem e0_k4_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m05_num t ∧ 0 < uni e0_k4_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m05_num t ∧ 0 < uni e0_k4_m05_den t := by
  constructor
  · exact ray_pos e0_k4_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m05_den (3) (by decide +kernel) t hl

def e0_k4_m09_num : List ℤ := [56771, 84549, 41904, 6912]
def e0_k4_m09_den : List ℤ := [52800, 80544, 40896, 6912]

theorem e0_k4_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m09_num t ∧ 0 < uni e0_k4_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m09_num t ∧ 0 < uni e0_k4_m09_den t := by
  constructor
  · exact ray_pos e0_k4_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m09_den (3) (by decide +kernel) t hl

def e0_k4_m06_num : List ℤ := [34145, 51639, 25920, 4320]
def e0_k4_m06_den : List ℤ := [156000, 224880, 108000, 17280]

theorem e0_k4_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m06_num t ∧ 0 < uni e0_k4_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m06_num t ∧ 0 < uni e0_k4_m06_den t := by
  constructor
  · exact ray_pos e0_k4_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m06_den (3) (by decide +kernel) t hl

def e0_k4_m10_num : List ℤ := [11375, 10999, 2658]
def e0_k4_m10_den : List ℤ := [24000, 23520, 5760]

theorem e0_k4_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m10_num t ∧ 0 < uni e0_k4_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m10_num t ∧ 0 < uni e0_k4_m10_den t := by
  constructor
  · exact ray_pos e0_k4_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m10_den (3) (by decide +kernel) t hl

def e0_k4_m12_num : List ℤ := [259585, 369031, 174852, 27612]
def e0_k4_m12_den : List ℤ := [312000, 449760, 216000, 34560]

theorem e0_k4_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m12_num t ∧ 0 < uni e0_k4_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m12_num t ∧ 0 < uni e0_k4_m12_den t := by
  constructor
  · exact ray_pos e0_k4_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m12_den (3) (by decide +kernel) t hl

def e0_k4_m07_num : List ℤ := [635855, 1260269, 936834, 309510, 38340]
def e0_k4_m07_den : List ℤ := [1716000, 3409680, 2537280, 838080, 103680]

theorem e0_k4_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m07_num t ∧ 0 < uni e0_k4_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m07_num t ∧ 0 < uni e0_k4_m07_den t := by
  constructor
  · exact ray_pos e0_k4_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m07_den (3) (by decide +kernel) t hl

def e0_k4_m11_num : List ℤ := [55055, 81913, 40584, 6696]
def e0_k4_m11_den : List ℤ := [88000, 134240, 68160, 11520]

theorem e0_k4_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m11_num t ∧ 0 < uni e0_k4_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m11_num t ∧ 0 < uni e0_k4_m11_den t := by
  constructor
  · exact ray_pos e0_k4_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m11_den (3) (by decide +kernel) t hl

def e0_k4_m13_num : List ℤ := [3375955, 6591591, 4821318, 1565784, 190512]
def e0_k4_m13_den : List ℤ := [3432000, 6819360, 5074560, 1676160, 207360]

theorem e0_k4_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m13_num t ∧ 0 < uni e0_k4_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m13_num t ∧ 0 < uni e0_k4_m13_den t := by
  constructor
  · exact ray_pos e0_k4_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m13_den (3) (by decide +kernel) t hl

def e0_k4_m14_num : List ℤ := [119315, 171613, 82260, 13140]
def e0_k4_m14_den : List ℤ := [312000, 449760, 216000, 34560]

theorem e0_k4_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m14_num t ∧ 0 < uni e0_k4_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m14_num t ∧ 0 < uni e0_k4_m14_den t := by
  constructor
  · exact ray_pos e0_k4_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m14_den (3) (by decide +kernel) t hl

def e0_k4_m15_num : List ℤ := [610995, 1192791, 872766, 283680, 34560]
def e0_k4_m15_den : List ℤ := [1144000, 2273120, 1691520, 558720, 69120]

theorem e0_k4_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k4_m15_num t ∧ 0 < uni e0_k4_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k4_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k4_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k4_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k4_m15_num t ∧ 0 < uni e0_k4_m15_den t := by
  constructor
  · exact ray_pos e0_k4_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k4_m15_den (3) (by decide +kernel) t hl

def e0_k5_m00_num : List ℤ := [895, 843, 198]
def e0_k5_m00_den : List ℤ := [325, 306, 72]

theorem e0_k5_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m00_num t ∧ 0 < uni e0_k5_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m00_num t ∧ 0 < uni e0_k5_m00_den t := by
  constructor
  · exact ray_pos e0_k5_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m00_den (3) (by decide +kernel) t hl

def e0_k5_m01_num : List ℤ := [65810, 106411, 56439, 9846]
def e0_k5_m01_den : List ℤ := [23400, 37632, 19872, 3456]

theorem e0_k5_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m01_num t ∧ 0 < uni e0_k5_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m01_num t ∧ 0 < uni e0_k5_m01_den t := by
  constructor
  · exact ray_pos e0_k5_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m01_den (3) (by decide +kernel) t hl

def e0_k5_m02_num : List ℤ := [75065, 112785, 55980, 9180]
def e0_k5_m02_den : List ℤ := [26000, 40080, 20448, 3456]

theorem e0_k5_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m02_num t ∧ 0 < uni e0_k5_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m02_num t ∧ 0 < uni e0_k5_m02_den t := by
  constructor
  · exact ray_pos e0_k5_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m02_den (3) (by decide +kernel) t hl

def e0_k5_m04_num : List ℤ := [43180, 59115, 26865, 4050]
def e0_k5_m04_den : List ℤ := [19500, 26160, 11664, 1728]

theorem e0_k5_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m04_num t ∧ 0 < uni e0_k5_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m04_num t ∧ 0 < uni e0_k5_m04_den t := by
  constructor
  · exact ray_pos e0_k5_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m04_den (3) (by decide +kernel) t hl

def e0_k5_m08_num : List ℤ := [640795, 875631, 397944, 60156]
def e0_k5_m08_den : List ℤ := [218400, 299232, 136512, 20736]

theorem e0_k5_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m08_num t ∧ 0 < uni e0_k5_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m08_num t ∧ 0 < uni e0_k5_m08_den t := by
  constructor
  · exact ray_pos e0_k5_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m08_den (3) (by decide +kernel) t hl

def e0_k5_m03_num : List ℤ := [689285, 1501225, 1214250, 432234, 57132]
def e0_k5_m03_den : List ℤ := [234000, 516720, 424512, 153792, 20736]

theorem e0_k5_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m03_num t ∧ 0 < uni e0_k5_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m03_num t ∧ 0 < uni e0_k5_m03_den t := by
  constructor
  · exact ray_pos e0_k5_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m03_den (3) (by decide +kernel) t hl

def e0_k5_m05_num : List ℤ := [265930, 543925, 411755, 136908, 16884]
def e0_k5_m05_den : List ℤ := [117000, 234960, 174624, 57024, 6912]

theorem e0_k5_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m05_num t ∧ 0 < uni e0_k5_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m05_num t ∧ 0 < uni e0_k5_m05_den t := by
  constructor
  · exact ray_pos e0_k5_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m05_den (3) (by decide +kernel) t hl

def e0_k5_m09_num : List ℤ := [1960745, 4002063, 3026286, 1006560, 124416]
def e0_k5_m09_den : List ℤ := [655200, 1334496, 1008000, 335232, 41472]

theorem e0_k5_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m09_num t ∧ 0 < uni e0_k5_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m09_num t ∧ 0 < uni e0_k5_m09_den t := by
  constructor
  · exact ray_pos e0_k5_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m09_den (3) (by decide +kernel) t hl

def e0_k5_m06_num : List ℤ := [915575, 1757025, 1256130, 396576, 46656]
def e0_k5_m06_den : List ℤ := [390000, 757200, 547200, 174528, 20736]

theorem e0_k5_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m06_num t ∧ 0 < uni e0_k5_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m06_num t ∧ 0 < uni e0_k5_m06_den t := by
  constructor
  · exact ray_pos e0_k5_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m06_den (3) (by decide +kernel) t hl

def e0_k5_m10_num : List ℤ := [3349505, 6463080, 4645935, 1475172, 174636]
def e0_k5_m10_den : List ℤ := [1092000, 2151360, 1580256, 513216, 62208]

theorem e0_k5_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m10_num t ∧ 0 < uni e0_k5_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m10_num t ∧ 0 < uni e0_k5_m10_den t := by
  constructor
  · exact ray_pos e0_k5_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m10_den (3) (by decide +kernel) t hl

def e0_k5_m12_num : List ℤ := [2614855, 4682345, 3136470, 931428, 103464]
def e0_k5_m12_den : List ℤ := [1092000, 1932960, 1281024, 376704, 41472]

theorem e0_k5_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m12_num t ∧ 0 < uni e0_k5_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m12_num t ∧ 0 < uni e0_k5_m12_den t := by
  constructor
  · exact ray_pos e0_k5_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m12_den (3) (by decide +kernel) t hl

def e0_k5_m07_num : List ℤ := [2815225, 7308475, 7522580, 3838098, 970848, 97416]
def e0_k5_m07_den : List ℤ := [1170000, 3051600, 3156000, 1617984, 411264, 41472]

theorem e0_k5_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m07_num t ∧ 0 < uni e0_k5_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m07_num t ∧ 0 < uni e0_k5_m07_den t := by
  constructor
  · exact ray_pos e0_k5_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m07_den (3) (by decide +kernel) t hl

def e0_k5_m11_num : List ℤ := [10240315, 26671230, 27550665, 14111982, 3585384, 361584]
def e0_k5_m11_den : List ℤ := [3276000, 8638080, 9043488, 4700160, 1213056, 124416]

theorem e0_k5_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m11_num t ∧ 0 < uni e0_k5_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m11_num t ∧ 0 < uni e0_k5_m11_den t := by
  constructor
  · exact ray_pos e0_k5_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m11_den (3) (by decide +kernel) t hl

def e0_k5_m13_num : List ℤ := [8036365, 19821365, 19367220, 9380628, 2254176, 215136]
def e0_k5_m13_den : List ℤ := [3276000, 7982880, 7708992, 3692160, 877824, 82944]

theorem e0_k5_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m13_num t ∧ 0 < uni e0_k5_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m13_num t ∧ 0 < uni e0_k5_m13_den t := by
  constructor
  · exact ray_pos e0_k5_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m13_den (3) (by decide +kernel) t hl

def e0_k5_m14_num : List ℤ := [13801925, 32360050, 30201075, 14027994, 3243564, 298728]
def e0_k5_m14_den : List ℤ := [5460000, 12940800, 12204000, 5726592, 1337472, 124416]

theorem e0_k5_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m14_num t ∧ 0 < uni e0_k5_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m14_num t ∧ 0 < uni e0_k5_m14_den t := by
  constructor
  · exact ray_pos e0_k5_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m14_den (3) (by decide +kernel) t hl

def e0_k5_m15_num : List ℤ := [42364775, 127982500, 159922785, 105832512, 39131532, 7667136, 622080]
def e0_k5_m15_den : List ℤ := [16380000, 49742400, 62493600, 41587776, 15465600, 3048192, 248832]

theorem e0_k5_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k5_m15_num t ∧ 0 < uni e0_k5_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k5_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k5_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k5_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k5_m15_num t ∧ 0 < uni e0_k5_m15_den t := by
  constructor
  · exact ray_pos e0_k5_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k5_m15_den (3) (by decide +kernel) t hl

def e0_k6_m00_num : List ℤ := [2839, 2679, 630]
def e0_k6_m00_den : List ℤ := [325, 306, 72]

theorem e0_k6_m00_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m00_num t ∧ 0 < uni e0_k6_m00_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m00_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m00_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m00_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m00_num t ∧ 0 < uni e0_k6_m00_den t := by
  constructor
  · exact ray_pos e0_k6_m00_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m00_den (3) (by decide +kernel) t hl

def e0_k6_m01_num : List ℤ := [1769084, 4638483, 4448430, 1843965, 279126]
def e0_k6_m01_den : List ℤ := [200200, 523896, 500544, 206496, 31104]

theorem e0_k6_m01_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m01_num t ∧ 0 < uni e0_k6_m01_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m01_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m01_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m01_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m01_num t ∧ 0 < uni e0_k6_m01_den t := by
  constructor
  · exact ray_pos e0_k6_m01_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m01_den (3) (by decide +kernel) t hl

def e0_k6_m02_num : List ℤ := [2047652, 5127807, 4670127, 1831896, 261468]
def e0_k6_m02_den : List ℤ := [228800, 574224, 528912, 211680, 31104]

theorem e0_k6_m02_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m02_num t ∧ 0 < uni e0_k6_m02_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m02_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m02_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m02_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m02_num t ∧ 0 < uni e0_k6_m02_den t := by
  constructor
  · exact ray_pos e0_k6_m02_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m02_den (3) (by decide +kernel) t hl

def e0_k6_m04_num : List ℤ := [1916176, 4022421, 3089106, 1030239, 125874]
def e0_k6_m04_den : List ℤ := [243100, 513588, 392112, 129168, 15552]

theorem e0_k6_m04_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m04_num t ∧ 0 < uni e0_k6_m04_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m04_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m04_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m04_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m04_num t ∧ 0 < uni e0_k6_m04_den t := by
  constructor
  · exact ray_pos e0_k6_m04_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m04_den (3) (by decide +kernel) t hl

def e0_k6_m08_num : List ℤ := [8252036, 17673687, 13688667, 4580388, 561492]
def e0_k6_m08_den : List ℤ := [915200, 1953696, 1511712, 506304, 62208]

theorem e0_k6_m08_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m08_num t ∧ 0 < uni e0_k6_m08_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m08_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m08_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m08_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m08_num t ∧ 0 < uni e0_k6_m08_den t := by
  constructor
  · exact ray_pos e0_k6_m08_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m08_den (3) (by decide +kernel) t hl

def e0_k6_m03_num : List ℤ := [14495644, 48769089, 64361349, 41550894, 13096242, 1610604]
def e0_k6_m03_den : List ℤ := [1601600, 5392368, 7147728, 4655232, 1487808, 186624]

theorem e0_k6_m03_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m03_num t ∧ 0 < uni e0_k6_m03_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m03_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m03_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m03_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m03_num t ∧ 0 < uni e0_k6_m03_den t := by
  constructor
  · exact ray_pos e0_k6_m03_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m03_den (3) (by decide +kernel) t hl

def e0_k6_m05_num : List ℤ := [27170884, 80421873, 93042720, 52527771, 14462388, 1552284]
def e0_k6_m05_den : List ℤ := [3403400, 10107432, 11652624, 6513696, 1767744, 186624]

theorem e0_k6_m05_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m05_num t ∧ 0 < uni e0_k6_m05_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m05_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m05_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m05_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m05_num t ∧ 0 < uni e0_k6_m05_den t := by
  constructor
  · exact ray_pos e0_k6_m05_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m05_den (3) (by decide +kernel) t hl

def e0_k6_m09_num : List ℤ := [58412572, 175339017, 204776811, 116192070, 32073408, 3452544]
def e0_k6_m09_den : List ℤ := [6406400, 19167072, 22304160, 12614400, 3473280, 373248]

theorem e0_k6_m09_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m09_num t ∧ 0 < uni e0_k6_m09_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m09_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m09_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m09_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m09_num t ∧ 0 < uni e0_k6_m09_den t := by
  constructor
  · exact ray_pos e0_k6_m09_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m09_den (3) (by decide +kernel) t hl

def e0_k6_m06_num : List ℤ := [31491748, 89474919, 99063189, 53452170, 14069376, 1446336]
def e0_k6_m06_den : List ℤ := [3889600, 11134608, 12436848, 6772032, 1798848, 186624]

theorem e0_k6_m06_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m06_num t ∧ 0 < uni e0_k6_m06_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m06_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m06_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m06_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m06_num t ∧ 0 < uni e0_k6_m06_den t := by
  constructor
  · exact ray_pos e0_k6_m06_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m06_den (3) (by decide +kernel) t hl

def e0_k6_m10_num : List ℤ := [33792080, 97465392, 109101627, 59307579, 15690348, 1620324]
def e0_k6_m10_den : List ℤ := [3660800, 10560384, 11907936, 6560352, 1767744, 186624]

theorem e0_k6_m10_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m10_num t ∧ 0 < uni e0_k6_m10_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m10_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m10_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m10_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m10_num t ∧ 0 < uni e0_k6_m10_den t := by
  constructor
  · exact ray_pos e0_k6_m10_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m10_den (3) (by decide +kernel) t hl

def e0_k6_m12_num : List ℤ := [127011268, 315007551, 305608653, 145367190, 33967188, 3124008]
def e0_k6_m12_den : List ℤ := [15558400, 38704032, 37421280, 17677440, 4095360, 373248]

theorem e0_k6_m12_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m12_num t ∧ 0 < uni e0_k6_m12_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m12_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m12_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m12_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m12_num t ∧ 0 < uni e0_k6_m12_den t := by
  constructor
  · exact ray_pos e0_k6_m12_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m12_den (3) (by decide +kernel) t hl

def e0_k6_m07_num : List ℤ := [223197596, 826252377, 1249184511, 985982652, 428107842, 96898680, 8928792]
def e0_k6_m07_den : List ℤ := [27227200, 101279856, 153865584, 122025312, 53224128, 12099456, 1119744]

theorem e0_k6_m07_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m07_num t ∧ 0 < uni e0_k6_m07_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m07_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m07_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m07_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m07_num t ∧ 0 < uni e0_k6_m07_den t := by
  constructor
  · exact ray_pos e0_k6_m07_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m07_den (3) (by decide +kernel) t hl

def e0_k6_m11_num : List ℤ := [239137840, 895399152, 1366492797, 1086494283, 474312510, 107800632, 9972720]
def e0_k6_m11_den : List ℤ := [25625600, 95887488, 146717856, 117370080, 51736320, 11912832, 1119744]

theorem e0_k6_m11_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m11_num t ∧ 0 < uni e0_k6_m11_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m11_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m11_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m11_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m11_num t ∧ 0 < uni e0_k6_m11_den t := by
  constructor
  · exact ray_pos e0_k6_m11_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m11_den (3) (by decide +kernel) t hl

def e0_k6_m13_num : List ℤ := [900100316, 3006897249, 4091510169, 2902661352, 1133188380, 231056064, 19245600]
def e0_k6_m13_den : List ℤ := [108908800, 364278624, 494173152, 348269760, 134732160, 27184896, 2239488]

theorem e0_k6_m13_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m13_num t ∧ 0 < uni e0_k6_m13_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m13_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m13_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m13_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m13_num t ∧ 0 < uni e0_k6_m13_den t := by
  constructor
  · exact ray_pos e0_k6_m13_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m13_den (3) (by decide +kernel) t hl

def e0_k6_m14_num : List ℤ := [521371984, 1680014736, 2202084747, 1504890549, 566445150, 111526308, 8987112]
def e0_k6_m14_den : List ℤ := [62233600, 201491328, 265797216, 182973600, 69413760, 13779072, 1119744]

theorem e0_k6_m14_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m14_num t ∧ 0 < uni e0_k6_m14_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m14_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m14_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m14_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m14_num t ∧ 0 < uni e0_k6_m14_den t := by
  constructor
  · exact ray_pos e0_k6_m14_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m14_den (3) (by decide +kernel) t hl

def e0_k6_m15_num : List ℤ := [3693689648, 15080506512, 25862829165, 24139111617, 13241636352, 4270539348, 750228480, 55427328]
def e0_k6_m15_den : List ℤ := [435635200, 1783840896, 3069528480, 2875598496, 1583737920, 512936064, 90512640, 6718464]

theorem e0_k6_m15_early (t : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) :
    0 < uni e0_k6_m15_num t ∧ 0 < uni e0_k6_m15_den t := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact interval_pos e0_k6_m15_num ⟨0, 3, 1⟩ (by decide +kernel) t hl hh
  · exact interval_pos e0_k6_m15_den ⟨0, 3, 1⟩ (by decide +kernel) t hl hh

theorem e0_k6_m15_ray (t : ℚ) (hl : 3 ≤ t) :
    0 < uni e0_k6_m15_num t ∧ 0 < uni e0_k6_m15_den t := by
  constructor
  · exact ray_pos e0_k6_m15_num (3) (by decide +kernel) t hl
  · exact ray_pos e0_k6_m15_den (3) (by decide +kernel) t hl

end Tuza32.Cert.CertR04E0Fixed
