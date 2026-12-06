module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR02

def e0_stable_m00_num : List (List ℤ) := [[3], [-4], [4]]
def e0_stable_m00_den : List (List ℤ) := [[2]]

private theorem span_1_3_1_lower : (⟨1, 3, 1⟩ : Span).lower = 1 := by decide +kernel
private theorem span_1_3_1_upper : (⟨1, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_stable_m00_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[-24, -42, 2277, -8370, 7695], [-14, -300, -810, 8478, -9720], [27, 510, 108, -8424, 10368], [-74, -582, 3384, -3456], [13, -24]]
def e0_stable_m01_den : List (List ℤ) := [[-16, -24, 1512, -5616, 5184], [-32, -240, 1584, -1728]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[46, 357, -2331, 2538], [-37, -360, 3114, -3888], [-21, 318, -2592, 3456], [78, -144]]
def e0_stable_m02_den : List (List ℤ) := [[32, 240, -1584, 1728]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[-12, -18, 1080, -3969, 3645], [40, 108, -2763, 7776, -5832], [-74, -147, 3330, -7992, 5184], [87, 96, -1512, 1728], [-39, 72]]
def e0_stable_m04_den : List (List ℤ) := [[-8, -12, 756, -2808, 2592], [16, 120, -792, 864]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[-96, -402, 6957, -20115, 16362], [246, 1476, -14499, 30456, -19440], [-241, -1677, 15516, -32400, 20736], [83, 1128, -6480, 6912], [26, -48]]
def e0_stable_m08_den : List (List ℤ) := [[-64, -288, 4608, -12960, 10368], [64, 480, -3168, 3456]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[-46, -93, 4491, -16416, 15066], [-51, -552, -936, 17172, -22032], [85, 432, -1224, -12528, 20736], [-56, -228, 4752, -6912], [-130, 240]]
def e0_stable_m03_den : List (List ℤ) := [[-32, -48, 3024, -11232, 10368], [-64, -480, 3168, -3456]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[24, -102, -2421, 20898, -54513, 43254], [-34, 324, 2754, -33534, 88614, -66096], [-3, -1110, 2520, 26676, -85536, 62208], [122, 1638, -9468, 10368], [-303, -1098, 7200, -6912], [182, -336]]
def e0_stable_m05_den : List (List ℤ) := [[16, -72, -1656, 14688, -38880, 31104], [0], [-64, -480, 3168, -3456]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[96, -1302, 6147, -12015, 8100], [-62, 1500, -7731, 14472, -9072], [-223, -369, 7128, -15984, 10368], [419, -1704, 1584], [-284, 1200, -1152]]
def e0_stable_m09_den : List (List ℤ) := [[64, -864, 4032, -7776, 5184], [64, -288, 288], [-128, 576, -576]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[-46, 471, -1395, 1188], [129, -1080, 2772, -2160], [-157, 1188, -2592, 1728], [100, -528, 576]]
def e0_stable_m06_den : List (List ℤ) := [[-32, 336, -1008, 864], [64, -288, 288]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[-92, -408, 6849, -19737, 16038], [188, 1392, -13581, 30888, -22032], [-17, -1623, 13284, -29808, 20736], [-243, 1560, -6192, 6912], [182, -336]]
def e0_stable_m10_den : List (List ℤ) := [[-64, -288, 4608, -12960, 10368], [64, 480, -3168, 3456]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[96, -174, -8937, 58617, -129276, 92340], [-438, -36, 35037, -164160, 258876, -132192], [941, 855, -54144, 204120, -274752, 124416], [-1213, -576, 42120, -114048, 82944], [892, -204, -10944, 13824], [-260, 480]]
def e0_stable_m12_den : List (List ℤ) := [[64, -96, -6336, 40608, -88128, 62208], [-192, -672, 15264, -48384, 41472], [128, 960, -6336, 6912]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[46, -183, -4833, 41094, -106758, 84564], [-41, 444, 4986, -62532, 180468, -147744], [-83, -1350, 4320, 40824, -150336, 124416], [214, 1716, -14184, 17280], [-266, -1548, 12096, -13824], [52, -96]]
def e0_stable_m07_den : List (List ℤ) := [[32, -144, -3312, 29376, -77760, 62208], [0], [-128, -960, 6336, -6912]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[92, -120, -9405, 60723, -133488, 95256], [-12, 504, 9063, -73980, 170424, -124416], [-331, -1587, 3420, 52704, -160704, 124416], [297, 828, -12096, 15552], [212, -1848, 10944, -13824], [-312, 576]]
def e0_stable_m11_den : List (List ℤ) := [[64, -96, -6336, 40608, -88128, 62208], [64, 480, -3168, 3456], [-128, -960, 6336, -6912]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[-96, 726, 8145, -112779, 479358, -861192, 548208], [254, -2196, -18711, 262980, -984960, 1461888, -746496], [-109, 5259, -10368, -212112, 1006992, -1524096, 746496], [-633, -9540, 65952, -38016, -228096, 248832], [1666, 7512, -78192, 152064, -82944], [-1760, -1536, 25344, -27648], [624, -1152]]
def e0_stable_m13_den : List (List ℤ) := [[-64, 480, 5760, -78624, 331776, -590976, 373248], [64, -288, -6624, 58752, -155520, 124416], [256, 1152, -18432, 51840, -41472], [-256, -1920, 12672, -13824]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[92, -144, -8865, 57591, -126684, 90396], [-372, -312, 33399, -158328, 263412, -147744], [601, 1977, -49752, 189000, -264384, 124416], [-439, -2856, 39960, -107136, 82944], [84, 1884, -12096, 13824], [52, -96]]
def e0_stable_m14_den : List (List ℤ) := [[64, -96, -6336, 40608, -88128, 62208], [-192, -672, 15264, -48384, 41472], [128, 960, -6336, 6912]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[-92, 1776, -13059, 45387, -74034, 44712], [196, -3936, 28359, -90936, 131544, -69984], [99, 1461, -22284, 85104, -124416, 62208], [-727, 3864, -720, -19008, 20736], [926, -5976, 11520, -6912], [-456, 2208, -2304]]
def e0_stable_m15_den : List (List ℤ) := [[-64, 1248, -9216, 31968, -51840, 31104], [64, -1056, 6048, -13824, 10368], [256, -1920, 4608, -3456], [-256, 1152, -1152]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨1, 3, 1⟩ ⟨2, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 1, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 1, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨10, 0, 1, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m00_num : List (List ℤ) := [[1], [0], [2]]
def e1_stable_m00_den : List (List ℤ) := [[1]]

theorem e1_stable_m00_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[64, 450, -3303, 3726], [10, 66, -342, 432], [121, 1122, -6624, 6912], [-26, 48]]
def e1_stable_m01_den : List (List ℤ) := [[64, 480, -3168, 3456]]

theorem e1_stable_m01_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[-8, -12, 702, -2565, 2349], [-16, -84, 297, 108, -648], [-22, 225, 594, -4536, 5184], [-69, 84, 1080, -1728], [-39, 72]]
def e1_stable_m02_den : List (List ℤ) := [[-8, -12, 756, -2808, 2592], [-16, -120, 792, -864]]

theorem e1_stable_m02_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[0, 90, 711, -4617, 5022], [34, 246, -1323, 2484, -1296], [-1, 237, 2016, -10800, 10368], [15, 444, -3024, 3456], [-78, 144]]
def e1_stable_m04_den : List (List ℤ) := [[0, 96, 720, -4752, 5184], [32, 240, -1584, 1728]]

theorem e1_stable_m04_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[-16, -30, 1521, -5562, 5103], [34, 258, -1692, 1350, 648], [-39, -30, 2916, -11016, 10368], [68, 522, -3240, 3456], [13, -24]]
def e1_stable_m08_den : List (List ℤ) := [[-16, -24, 1512, -5616, 5184], [32, 240, -1584, 1728]]

theorem e1_stable_m08_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[-64, -66, 5571, -21600, 20412], [-138, -618, 3384, -2160, -2592], [-189, 1464, 6696, -38880, 41472], [-512, 144, 9504, -13824], [-260, 480]]
def e1_stable_m03_den : List (List ℤ) := [[-64, -96, 6048, -22464, 20736], [-128, -960, 6336, -6912]]

theorem e1_stable_m03_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[0, 180, 1332, -9639, 10854], [68, 492, -2583, 4212, -1296], [8, 519, 4176, -22032, 20736], [23, 972, -6192, 6912], [-182, 336]]
def e1_stable_m05_den : List (List ℤ) := [[0, 192, 1440, -9504, 10368], [64, 480, -3168, 3456]]

theorem e1_stable_m05_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[-64, 678, -2097, 1836], [126, -546, 252, 432], [-129, 1356, -4032, 3456], [284, -1200, 1152]]
def e1_stable_m09_den : List (List ℤ) := [[-64, 672, -2016, 1728], [128, -576, 576]]

theorem e1_stable_m09_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[0, -90, 909, -2673, 2268], [-34, 186, -639, 1512, -1296], [-67, 141, 1368, -5616, 5184], [-37, 168, -144], [-100, 528, -576]]
def e1_stable_m06_den : List (List ℤ) := [[0, -96, 1008, -3024, 2592], [-32, 144, -144], [-64, 288, -288]]

theorem e1_stable_m06_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[16, -66, -1593, 13554, -35073, 27702], [-2, -66, 1404, -7290, 9234, -3888], [-17, -1146, 3132, 16524, -67392, 62208], [60, -150, 1764, -2592], [-219, -258, 5184, -6912], [-182, 336]]
def e1_stable_m10_den : List (List ℤ) := [[16, -72, -1656, 14688, -38880, 31104], [0], [-64, -480, 3168, -3456]]

theorem e1_stable_m10_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[0, -90, -207, 8937, -32400, 29646], [-34, 138, 4347, -20196, 23814, -3888], [73, 243, -3348, 26460, -75168, 62208], [-31, 180, 9756, -43200, 41472], [116, 438, -5472, 6912], [-130, 240]]
def e1_stable_m12_den : List (List ℤ) := [[0, -96, -144, 9072, -33696, 31104], [-32, 144, 4464, -20736, 20736], [64, 480, -3168, 3456]]

theorem e1_stable_m12_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[0, -180, -252, 16335, -62856, 59292], [-68, -444, 3303, -10368, 26244, -23328], [-144, -1311, 6120, 24408, -129600, 124416], [-87, -768, 4104, -3456], [-160, -1716, 12096, -13824], [52, -96]]
def e1_stable_m07_den : List (List ℤ) := [[0, -192, -288, 18144, -67392, 62208], [-64, -480, 3168, -3456], [-128, -960, 6336, -6912]]

theorem e1_stable_m07_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[64, -294, -6147, 55026, -148392, 120528], [2, -318, 4842, -22248, 19440], [-75, -4218, 10584, 74304, -279936, 248832], [174, -504, 6912, -10368], [-848, -1680, 21888, -27648], [-624, 1152]]
def e1_stable_m11_den : List (List ℤ) := [[64, -288, -6624, 58752, -155520, 124416], [0], [-256, -1920, 12672, -13824]]

theorem e1_stable_m11_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[0, -180, -324, 17739, -68040, 64152], [-68, 276, 8451, -40068, 43416], [136, 501, -6444, 52704, -150336, 124416], [-35, 324, 20448, -88128, 82944], [244, 840, -10944, 13824], [-312, 576]]
def e1_stable_m13_den : List (List ℤ) := [[0, -192, -288, 18144, -67392, 62208], [-64, 288, 8928, -41472, 41472], [128, 960, -6336, 6912]]

theorem e1_stable_m13_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[0, 90, -333, -9531, 79218, -203634, 160380], [34, -162, -3321, 33372, -114858, 153576, -69984], [-5, -153, -4032, -2916, 154548, -458784, 373248], [-91, -1404, 3132, 37584, -139968, 124416], [46, -714, -4860, 36288, -41472], [-242, -1464, 11808, -13824], [-52, 96]]
def e1_stable_m14_den : List (List ℤ) := [[0, 96, -432, -9936, 88128, -233280, 186624], [32, -144, -3312, 29376, -77760, 62208], [0, -384, -2880, 19008, -20736], [-128, -960, 6336, -6912]]

theorem e1_stable_m14_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[0, 180, -2916, 16605, -38394, 29160], [68, -1140, 7101, -19980, 22680, -7776], [0, -381, -3168, 33264, -82944, 62208], [-189, -372, 9072, -25920, 20736], [26, -1560, 6912, -6912], [-456, 2208, -2304]]
def e1_stable_m15_den : List (List ℤ) := [[0, 192, -3168, 18144, -41472, 31104], [64, -1056, 6048, -13824, 10368], [0, -768, 3456, -3456], [-256, 1152, -1152]]

theorem e1_stable_m15_early (t k : ℚ) (hl : 1 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_1_3_1_lower] at hl
  rw [← span_1_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨1, 3, 1⟩ ⟨0, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 0, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 0, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨8, 0, 0, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR02
