module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR06

def e0_stable_m00_num : List (List ℤ) := [[3], [-4], [4]]
def e0_stable_m00_den : List (List ℤ) := [[2]]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[8448, 34350, 50877, 32670, 7695], [-12478, -49404, -70578, -43362, -9720], [13699, 54174, 77004, 46872, 10368], [-3026, -9990, -10440, -3456], [-19, -24]]
def e0_stable_m01_den : List (List ℤ) := [[5712, 23208, 34344, 22032, 5184], [-1632, -5232, -5328, -1728]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[798, 2559, 2607, 846], [-1399, -4264, -4146, -1296], [1329, 3946, 3744, 1152], [-38, -48]]
def e0_stable_m02_den : List (List ℤ) := [[544, 1744, 1776, 576]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[1332, 5418, 8028, 5157, 1215], [-1576, -7028, -11289, -7776, -1944], [1030, 5087, 8886, 6552, 1728], [541, 1760, 1800, 576], [19, 24]]
def e0_stable_m04_den : List (List ℤ) := [[952, 3868, 5724, 3672, 864], [272, 872, 888, 288]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[15768, 66006, 101025, 67149, 16362], [-12810, -59076, -100035, -73224, -19440], [13843, 63507, 107100, 78192, 20736], [6451, 20712, 21168, 6912], [-38, -48]]
def e0_stable_m08_den : List (List ℤ) := [[9792, 41184, 63360, 42336, 10368], [3264, 10464, 10656, 3456]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[16518, 67179, 99531, 63936, 15066], [-31379, -120360, -167256, -100332, -22032], [34325, 126960, 169848, 98064, 20736], [-8296, -24420, -22896, -6912], [190, 240]]
def e0_stable_m03_den : List (List ℤ) := [[11424, 46416, 68688, 44064, 10368], [-3264, -10464, -10656, -3456]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[55104, 271554, 524979, 499122, 233847, 43254], [-72658, -375468, -752886, -735966, -352026, -66096], [58037, 319914, 671400, 676404, 329184, 62208], [10050, 31686, 32004, 10368], [-5351, -18762, -20448, -6912], [-266, -336]]
def e0_stable_m05_den : List (List ℤ) := [[39984, 196728, 379656, 360288, 168480, 31104], [0], [-3264, -10464, -10656, -3456]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[2136, 9270, 14829, 10395, 2700], [-2058, -9316, -15537, -11304, -3024], [2279, 10565, 17928, 13104, 3456], [321, 840, 528], [-244, -624, -384]]
def e0_stable_m09_den : List (List ℤ) := [[1344, 5856, 9408, 6624, 1728], [64, 160, 96], [-128, -320, -192]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[306, 1029, 1119, 396], [-501, -1736, -1956, -720], [305, 1164, 1440, 576], [140, 336, 192]]
def e0_stable_m06_den : List (List ℤ) := [[224, 752, 816, 288], [64, 160, 96]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[15444, 64656, 98973, 65799, 16038], [-18516, -78984, -125037, -86616, -22032], [16315, 71433, 115236, 80784, 20736], [7213, 21912, 21456, 6912], [-266, -336]]
def e0_stable_m10_den : List (List ℤ) := [[9792, 41184, 63360, 42336, 10368], [3264, 10464, 10656, 3456]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[103464, 522090, 1035387, 1010745, 486324, 92340], [-66198, -416556, -993699, -1133568, -622404, -132192], [45601, 306135, 780768, 950616, 554688, 124416], [64707, 289920, 470664, 328320, 82944], [13932, 44340, 44352, 13824], [380, 480]]
def e0_stable_m12_den : List (List ℤ) := [[68544, 347040, 690624, 676512, 326592, 62208], [42432, 175200, 264096, 172800, 41472], [6528, 20928, 21312, 6912]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[107562, 530193, 1025271, 975078, 457002, 84564], [-191033, -943380, -1822230, -1726596, -804492, -147744], [151717, 768570, 1513152, 1450872, 679104, 124416], [18246, 56052, 54936, 17280], [-13594, -43020, -43200, -13824], [-76, -96]]
def e0_stable_m07_den : List (List ℤ) := [[79968, 393456, 759312, 720576, 336960, 62208], [0], [-6528, -20928, -21312, -6912]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[35556, 179424, 355845, 347409, 167184, 31752], [-48084, -240032, -472707, -458964, -219672, -41472], [48315, 243663, 483060, 469152, 222912, 41472], [5587, 17172, 16704, 5184], [-5188, -15464, -14784, -4608], [152, 192]]
def e0_stable_m11_den : List (List ℤ) := [[22848, 115680, 230208, 225504, 108864, 20736], [1088, 3488, 3552, 1152], [-2176, -6976, -7104, -2304]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[238056, 1405962, 3415287, 4374279, 3118986, 1174824, 182736], [-186486, -1253780, -3403437, -4796820, -3715200, -1503360, -248832], [146685, 1061337, 3048384, 4484304, 3584304, 1482624, 248832], [113821, 577684, 1126368, 1056384, 476928, 82944], [-9674, -58808, -118224, -96768, -27648], [-8096, -27136, -28416, -9216], [-304, -384]]
def e0_stable_m13_den : List (List ℤ) := [[159936, 946848, 2305536, 2959776, 2115072, 798336, 124416], [53312, 262304, 506208, 480384, 224640, 41472], [-13056, -54912, -84480, -56448, -13824], [-4352, -13952, -14208, -4608]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[101196, 510696, 1012923, 988983, 475956, 90396], [-106788, -592848, -1292265, -1380024, -721548, -147744], [51493, 336633, 835272, 990792, 565056, 124416], [74985, 318744, 496152, 335232, 82944], [13860, 43356, 43200, 13824], [-76, -96]]
def e0_stable_m14_den : List (List ℤ) := [[68544, 347040, 690624, 676512, 326592, 62208], [42432, 175200, 264096, 172800, 41472], [6528, 20928, 21312, 6912]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[13692, 71208, 146211, 148473, 74682, 14904], [-16452, -90664, -197043, -211176, -111672, -23328], [11029, 66439, 155196, 175824, 96768, 20736], [7875, 32392, 48144, 30528, 6912], [-982, -4040, -5376, -2304], [-536, -1312, -768]]
def e0_stable_m15_den : List (List ℤ) := [[9408, 49056, 100992, 102816, 51840, 10368], [3136, 13216, 20448, 13824, 3456], [-768, -2688, -3072, -1152], [-256, -640, -384]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨2, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨2, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨0, 3, 1⟩ ⟨2, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨1, 0, 5, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨1, 0, 5, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨1, 0, 5, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨10, 0, 5, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨10, 0, 5, 3, 2⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨10, 0, 5, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m00_num : List (List ℤ) := [[1], [0], [2]]
def e1_stable_m00_den : List (List ℤ) := [[1]]

theorem e1_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[3624, 11514, 11601, 3726], [514, 1458, 1386, 432], [6225, 20322, 21024, 6912], [38, 48]]
def e1_stable_m01_den : List (List ℤ) := [[3264, 10464, 10656, 3456]]

theorem e1_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[856, 3484, 5166, 3321, 783], [-464, -1620, -2061, -1116, -216], [2322, 8923, 12582, 7704, 1728], [-711, -2084, -1944, -576], [19, 24]]
def e1_stable_m02_den : List (List ℤ) := [[952, 3868, 5724, 3672, 864], [-272, -872, -888, -288]]

theorem e1_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[2104, 8326, 11937, 7389, 1674], [-66, -774, -1737, -1476, -432], [3689, 15439, 23136, 14832, 3456], [1141, 3604, 3600, 1152], [38, 48]]
def e1_stable_m04_den : List (List ℤ) := [[2176, 8608, 12336, 7632, 1728], [544, 1744, 1776, 576]]

theorem e1_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[5592, 22746, 33705, 21654, 5103], [2618, 9090, 10620, 4806, 648], [11761, 47298, 69444, 44280, 10368], [3196, 10314, 10584, 3456], [-19, -24]]
def e1_stable_m08_den : List (List ℤ) := [[5712, 23208, 34344, 22032, 5184], [1632, 5232, 5328, 1728]]

theorem e1_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[23064, 93126, 136899, 87264, 20412], [-8258, -27690, -32904, -15984, -2592], [52579, 205176, 293544, 182304, 41472], [-16192, -48240, -45792, -13824], [380, 480]]
def e1_stable_m03_den : List (List ℤ) := [[22848, 92832, 137376, 88128, 20736], [-6528, -20928, -21312, -6912]]

theorem e1_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[14064, 55236, 78552, 48249, 10854], [2020, 3780, 441, -2700, -1296], [21436, 90759, 137232, 88560, 20736], [6695, 21324, 21456, 6912], [266, 336]]
def e1_stable_m05_den : List (List ℤ) := [[13056, 51648, 74016, 45792, 10368], [3264, 10464, 10656, 3456]]

theorem e1_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[488, 1626, 1749, 612], [290, 810, 660, 144], [901, 3012, 3264, 1152], [244, 624, 384]]
def e1_stable_m09_den : List (List ℤ) := [[448, 1504, 1632, 576], [128, 320, 192]]

theorem e1_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[776, 3194, 4803, 3141, 756], [-478, -1914, -2805, -1800, -432], [1875, 7663, 11400, 7344, 1728], [-23, -72, -48], [-140, -336, -192]]
def e1_stable_m06_den : List (List ℤ) := [[896, 3680, 5520, 3600, 864], [-32, -80, -48], [-64, -160, -96]]

theorem e1_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[35112, 173190, 335151, 318978, 149607, 27702], [-2074, -9090, -21420, -27162, -16686, -3888], [92343, 439398, 824940, 763020, 347328, 62208], [-3148, -9270, -8604, -2592], [-7731, -23298, -22464, -6912], [266, 336]]
def e1_stable_m10_den : List (List ℤ) := [[39984, 196728, 379656, 360288, 168480, 31104], [0], [-3264, -10464, -10656, -3456]]

theorem e1_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[43224, 208302, 392661, 363177, 165240, 29646], [18886, 68370, 85419, 37692, -2106, -3888], [81741, 402771, 775260, 731484, 339552, 62208], [46225, 189012, 279324, 177984, 41472], [7356, 22710, 22176, 6912], [190, 240]]
def e1_stable_m12_den : List (List ℤ) := [[45696, 219936, 414000, 382320, 173664, 31104], [24480, 98064, 142704, 89856, 20736], [3264, 10464, 10656, 3456]]

theorem e1_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[89232, 427260, 800064, 735183, 332424, 59292], [-34724, -166740, -311193, -285120, -129276, -23328], [181532, 882465, 1670472, 1545048, 699840, 124416], [-2007, -8256, -9720, -3456], [-13712, -43188, -43200, -13824], [-76, -96]]
def e1_stable_m07_den : List (List ℤ) := [[91392, 439872, 828000, 764640, 347328, 62208], [-3264, -10464, -10656, -3456], [-6528, -20928, -21312, -6912]]

theorem e1_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[52696, 258150, 496023, 468774, 218376, 40176], [5630, 26086, 41070, 27144, 6480], [117695, 566082, 1073352, 1001664, 459648, 82944], [-4262, -12456, -11520, -3456], [-9904, -30256, -29568, -9216], [304, 384]]
def e1_stable_m11_den : List (List ℤ) := [[53312, 262304, 506208, 480384, 224640, 41472], [0], [-4352, -13952, -14208, -4608]]

theorem e1_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[32176, 154068, 288504, 265113, 119880, 21384], [19188, 73588, 103761, 63828, 14472], [54476, 268359, 516636, 487584, 226368, 41472], [29999, 123756, 184224, 118080, 27648], [4892, 15128, 14784, 4608], [152, 192]]
def e1_stable_m13_den : List (List ℤ) := [[30464, 146624, 276000, 254880, 115776, 20736], [16320, 65376, 95136, 59904, 13824], [2176, 6976, 7104, 2304]]

theorem e1_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[270312, 1536594, 3582855, 4396005, 2998458, 1079406, 160380], [-36038, -262650, -772425, -1166724, -957258, -406296, -69984], [637999, 3626151, 8452656, 10359900, 7049268, 2527200, 373248], [174613, 846372, 1609596, 1502928, 689472, 124416], [-54602, -213354, -302076, -184896, -41472], [-13970, -43704, -43488, -13824], [76, 96]]
def e1_stable_m14_den : List (List ℤ) := [[319872, 1813728, 4217616, 5160240, 3509568, 1259712, 186624], [79968, 393456, 759312, 720576, 336960, 62208], [-26112, -103296, -148032, -91584, -20736], [-6528, -20928, -21312, -6912]]

theorem e1_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[11984, 59244, 115056, 110079, 52002, 9720], [908, 1132, -5073, -12420, -9720, -2592], [24236, 121729, 239904, 232272, 110592, 20736], [6513, 27396, 42192, 28224, 6912], [-2050, -6664, -6912, -2304], [-536, -1312, -768]]
def e1_stable_m15_den : List (List ℤ) := [[12544, 62272, 121440, 116640, 55296, 10368], [3136, 13216, 20448, 13824, 3456], [-1024, -3328, -3456, -1152], [-256, -640, -384]]

theorem e1_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨0, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨0, 3, 1⟩ ⟨0, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨0, 0, 4, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨0, 0, 4, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨0, 0, 4, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨8, 0, 4, 3, 2⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨8, 0, 4, 3, 2⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨8, 0, 4, 3, 2⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR06
