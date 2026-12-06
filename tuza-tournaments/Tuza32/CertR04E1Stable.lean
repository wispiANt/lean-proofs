module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR04E1Stable

def e1_stable_m00_num : List (List ℤ) := [[8185, 7728, 1818], [-4536, -4284, -1008], [648, 612, 144]]
def e1_stable_m00_den : List (List ℤ) := [[325, 306, 72]]

private theorem span_1_18_6_lower : (⟨1, 18, 6⟩ : Span).lower = (1/6) := by decide +kernel
private theorem span_1_18_6_upper : (⟨1, 18, 6⟩ : Span).upper = 3 := by decide +kernel

theorem e1_stable_m00_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e1_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m00_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m00_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m00_num t k ∧ 0 < poly e1_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m00_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m00_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m01_num : List (List ℤ) := [[27181200, 192689190, 478552995, 577145250, 362054205, 113272020, 13953060], [-16489090, -116023290, -285210855, -340214499, -210196458, -64496088, -7768224], [3006947, 20914290, 49925205, 57686094, 34169040, 9929952, 1119744], [-127037, -857349, -1768374, -1717416, -764640, -124416], [118, 2046, -756, -864]]
def e1_stable_m01_den : List (List ℤ) := [[1060800, 7394784, 18893088, 23142240, 14580000, 4556736, 559872], [-62400, -401952, -898560, -885600, -388800, -62208]]

theorem e1_stable_m01_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m01_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m01_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m01_num t k ∧ 0 < poly e1_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m01_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m01_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m02_num : List (List ℤ) := [[17115640, 111613072, 365889144, 556216803, 437742495, 186277563, 40781961, 3599802], [-13272084, -86302820, -274385709, -397424061, -296171343, -118809909, -24369498, -1994544], [3362612, 21131957, 66573513, 91196496, 62704746, 22735404, 4097952, 279936], [-309663, -1744487, -5780844, -7244082, -4195260, -1158624, -124416], [8156, 27773, 157605, 174762, 71712, 10368], [59, 1023, -378, -432]]
def e1_stable_m02_den : List (List ℤ) := [[839800, 6119404, 16805724, 23044212, 17328060, 7252416, 1582416, 139968], [-137800, -950044, -2386272, -2854260, -1744200, -526176, -62208], [5200, 33496, 74880, 73800, 32400, 5184]]

theorem e1_stable_m02_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m02_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m02_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m02_num t k ∧ 0 < poly e1_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m02_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m02_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m04_num : List (List ℤ) := [[17919400, 151243822, 427435011, 624894129, 530003385, 261209853, 68941044, 7497036], [-4214750, -41446038, -137174928, -230350410, -221725728, -121359870, -34676100, -3989088], [-1511585, -9269165, -14113782, -4973256, 9307980, 10792440, 4183488, 559872], [488192, 3508558, 7282722, 7915392, 4504248, 1228608, 124416], [-24367, -188173, -289920, -263556, -122688, -20736], [118, 2046, -756, -864]]
def e1_stable_m04_den : List (List ℤ) := [[530400, 4227792, 13143936, 21017664, 18861120, 9568368, 2558304, 279936], [145600, 1000288, 2498592, 2964960, 1792800, 533952, 62208], [-10400, -66992, -149760, -147600, -64800, -10368]]

theorem e1_stable_m04_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m04_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m04_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m04_num t k ∧ 0 < poly e1_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m04_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m04_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m08_num : List (List ℤ) := [[29618640, 238773720, 796339206, 1355056209, 1275572205, 671023845, 184510629, 20640906], [-6616624, -66928308, -276753555, -557679951, -594395253, -341423991, -99819054, -11652336], [-4277618, -25572681, -48420747, -22668660, 25335342, 31989492, 12480480, 1679616], [1301715, 8653299, 21441744, 24295734, 13604436, 3654720, 373248], [-60022, -371745, -896499, -896670, -391392, -62208], [-59, -1023, 378, 432]]
def e1_stable_m08_den : List (List ℤ) := [[1326000, 10834680, 34708536, 57267432, 52938360, 27565920, 7534944, 839808], [452400, 3101352, 7720416, 9116280, 5475600, 1617408, 186624], [-31200, -200976, -449280, -442800, -194400, -31104]]

theorem e1_stable_m08_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m08_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m08_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m08_num t k ∧ 0 < poly e1_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m08_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m08_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m03_num : List (List ℤ) := [[419617200, 2802805650, 8863329501, 13237369920, 10352700315, 4400688690, 964493244, 85293000], [-321589990, -2134957734, -6579093951, -9408260511, -6992945298, -2809533924, -577957032, -47449152], [81325117, 523061364, 1591832097, 2157724494, 1484148744, 540365904, 97884288, 6718464], [-7523637, -44042073, -137915370, -170868744, -99290448, -27620352, -2985984], [203228, 817248, 3729852, 4069224, 1689984, 248832], [1180, 20460, -7560, -8640]]
def e1_stable_m03_den : List (List ℤ) := [[20155200, 146865696, 403337376, 553061088, 415873440, 174057984, 37977984, 3359232], [-3307200, -22801056, -57270528, -68502240, -41860800, -12628224, -1492992], [124800, 803904, 1797120, 1771200, 777600, 124416]]

theorem e1_stable_m03_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m03_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m03_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m03_num t k ∧ 0 < poly e1_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m03_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m03_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m05_num : List (List ℤ) := [[108912480, 928011606, 2590660269, 3736426293, 3142271475, 1543954689, 407703456, 44431092], [-25159338, -250562322, -824479776, -1367412408, -1308328362, -716450022, -205423452, -23724576], [-9118687, -56542185, -82643094, -27929610, 55452600, 64204488, 25007616, 3359232], [2942252, 21428352, 43266672, 46800180, 26801928, 7356096, 746496], [-148469, -1178103, -1710360, -1534140, -725760, -124416], [826, 14322, -5292, -6048]]
def e1_stable_m05_den : List (List ℤ) := [[3182400, 25366752, 78863616, 126105984, 113166720, 57410208, 15349824, 1679616], [873600, 6001728, 14991552, 17789760, 10756800, 3203712, 373248], [-62400, -401952, -898560, -885600, -388800, -62208]]

theorem e1_stable_m05_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m05_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m05_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m05_num t k ∧ 0 < poly e1_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m05_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m05_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m09_num : List (List ℤ) := [[40267120, 329936010, 1078386009, 1800319968, 1677587355, 879761250, 242113536, 27153792], [-8698702, -89613574, -370425399, -735679611, -779054058, -447715512, -131359968, -15396480], [-5743263, -34898884, -63088311, -28643526, 33656472, 42304032, 16578432, 2239488], [1745227, 11807587, 28294122, 31915512, 17985888, 4862592, 497664], [-81580, -529052, -1175640, -1163808, -514944, -82944]]
def e1_stable_m09_den : List (List ℤ) := [[1768000, 14446240, 46278048, 76356576, 70584480, 36754560, 10046592, 1119744], [603200, 4135136, 10293888, 12155040, 7300800, 2156544, 248832], [-41600, -267968, -599040, -590400, -259200, -41472]]

theorem e1_stable_m09_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m09_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m09_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m09_num t k ∧ 0 < poly e1_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m09_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m09_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m06_num : List (List ℤ) := [[292055800, 2422048138, 7825383789, 13445088345, 13524974649, 8186504517, 2925112986, 566753760, 45769536], [-109024090, -985548818, -3417277446, -6342182604, -6809321538, -4311013752, -1577526840, -306739872, -24354432], [-17005623, -76583685, -55760316, 282948480, 626562000, 530618688, 220605120, 44323200, 3359232], [11286622, 75268176, 186633222, 211864788, 116674128, 28268352, 1213056, -373248], [-1315241, -8760605, -21460842, -24195168, -13530240, -3639168, -373248], [42836, 272740, 618024, 605664, 262656, 41472]]
def e1_stable_m06_den : List (List ℤ) := [[10077600, 83510448, 275101536, 478199232, 484467264, 294965712, 106017984, 20668608, 1679616], [1705600, 11423488, 27187104, 29290464, 14130720, 1765152, -730944, -186624], [-488800, -3335824, -8244576, -9632880, -5702400, -1653696, -186624], [20800, 133984, 299520, 295200, 129600, 20736]]

theorem e1_stable_m06_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m06_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m06_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m06_num t k ∧ 0 < poly e1_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m06_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m06_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m10_num : List (List ℤ) := [[441722160, 3292453920, 13299382314, 27696499641, 31480146099, 20514328515, 7670828871, 1530838764, 126207396], [-175784536, -1538228316, -6498078003, -14624956431, -17595550053, -11828585115, -4468176594, -885070152, -71173728], [-55990254, -269466777, -525759579, 377970408, 1625338548, 1519221906, 649366956, 131919840, 10077696], [30025243, 181073019, 552932640, 662159070, 361769004, 85742064, 3592512, -1119744], [-3358228, -18561627, -62969877, -76022928, -41894820, -10995264, -1119744], [94149, 287997, 1917126, 2104920, 852768, 124416], [826, 14322, -5292, -6048]]
def e1_stable_m10_den : List (List ℤ) := [[25194000, 213814920, 724470264, 1296332424, 1349433432, 841382640, 308559456, 61166016, 5038848], [5943600, 39970728, 95878944, 104996952, 52857360, 8452512, -1819584, -559872], [-1497600, -10208448, -25183008, -29341440, -17301600, -4992192, -559872], [62400, 401952, 898560, 885600, 388800, 62208]]

theorem e1_stable_m10_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m10_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m10_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m10_num t k ∧ 0 < poly e1_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m10_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m10_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m12_num : List (List ℤ) := [[246134040, 2363461890, 8458213149, 16062502527, 18303447933, 12948535665, 5552205426, 1315423638, 131561172], [39723246, 181772550, -277948008, -2195852058, -4289352732, -4226451858, -2275800948, -633775104, -71173728], [-45898319, -394330611, -1158522642, -1666402632, -1248377994, -383283414, 52875828, 60116256, 10077696], [-1604344, 5919414, 87226290, 221123088, 267067368, 164407968, 49035456, 5598720], [2505249, 17299743, 35646282, 38036682, 20227644, 4805568, 373248], [-140414, -1044414, -1717236, -1626912, -754272, -124416], [590, 10230, -3780, -4320]]
def e1_stable_m12_den : List (List ℤ) := [[7956000, 72964080, 273259296, 551855808, 661234752, 483025680, 210605184, 50248512, 5038848], [5366400, 42991872, 134347680, 215555040, 193428000, 97689888, 25894080, 2799360], [717600, 4809648, 11539296, 12880080, 7128000, 1881792, 186624], [-62400, -401952, -898560, -885600, -388800, -62208]]

theorem e1_stable_m12_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m12_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m12_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m12_num t k ∧ 0 < poly e1_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m12_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m12_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m07_num : List (List ℤ) := [[1778860320, 14931090114, 47570548635, 80581000149, 80354989143, 48449749941, 17297937990, 3354394356, 271310472], [-654482622, -5989451070, -20594255598, -37756688922, -40273797132, -25464842856, -9332990424, -1819549008, -144866880], [-103226425, -473641689, -298512288, 1716836958, 3719269224, 3147469164, 1313290584, 264959424, 20155392], [68066986, 460705122, 1109818620, 1251639648, 692434656, 169073568, 7371648, -2239488], [-7960719, -54263475, -127646082, -142714980, -80254152, -21741696, -2239488], [263792, 1774152, 3647736, 3518640, 1550016, 248832], [-236, -4092, 1512, 1728]]
def e1_stable_m07_den : List (List ℤ) := [[60465600, 501062688, 1650609216, 2869195392, 2906803584, 1769794272, 636107904, 124011648, 10077696], [10233600, 68540928, 163122624, 175742784, 84784320, 10590912, -4385664, -1119744], [-2932800, -20014944, -49467456, -57797280, -34214400, -9922176, -1119744], [124800, 803904, 1797120, 1771200, 777600, 124416]]

theorem e1_stable_m07_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m07_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m07_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m07_num t k ∧ 0 < poly e1_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m07_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m07_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m11_num : List (List ℤ) := [[603699280, 4614442110, 18117343671, 36906257358, 41494662153, 26929577520, 10064036484, 2010733632, 166072032], [-233584778, -2080513178, -8726552307, -19345643091, -23111034318, -15517921680, -5871758688, -1166306688, -94058496], [-75656273, -374013554, -675002295, 527055066, 2147304600, 2003228496, 859084704, 175239936, 13436928], [40295735, 248219531, 730314750, 868849632, 476820000, 113902848, 4852224, -1492992], [-4526314, -25932298, -83196300, -99684864, -55231200, -14598144, -1492992], [130128, 477168, 2515392, 2729088, 1119744, 165888], [944, 16368, -6048, -6912]]
def e1_stable_m11_den : List (List ℤ) := [[33592000, 285086560, 965960352, 1728443232, 1799244576, 1121843520, 411412608, 81554688, 6718464], [7924800, 53294304, 127838592, 139995936, 70476480, 11270016, -2426112, -746496], [-1996800, -13611264, -33577344, -39121920, -23068800, -6656256, -746496], [83200, 535936, 1198080, 1180800, 518400, 82944]]

theorem e1_stable_m11_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m11_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m11_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m11_num t k ∧ 0 < poly e1_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m11_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m11_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m13_num : List (List ℤ) := [[166416160, 1612681210, 5723323119, 10738871289, 12113506935, 8518018725, 3644956746, 864144936, 86605200], [27628154, 131995650, -174087738, -1450904022, -2818644264, -2769603516, -1493355528, -417267936, -47029248], [-30594733, -265788149, -771756960, -1093879314, -814406940, -249423624, 35750160, 40030848, 6718464], [-1080514, 3982686, 59548500, 146675736, 176024448, 108765504, 32596992, 3732480], [1675121, 11698189, 23428218, 25033320, 13447728, 3214080, 248832], [-94924, -725340, -1122552, -1056096, -497664, -82944], [472, 8184, -3024, -3456]]
def e1_stable_m13_den : List (List ℤ) := [[5304000, 48642720, 182172864, 367903872, 440823168, 322017120, 140403456, 33499008, 3359232], [3577600, 28661248, 89565120, 143703360, 128952000, 65126592, 17262720, 1866240], [478400, 3206432, 7692864, 8586720, 4752000, 1254528, 124416], [-41600, -267968, -599040, -590400, -259200, -41472]]

theorem e1_stable_m13_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m13_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m13_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m13_num t k ∧ 0 < poly e1_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m13_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m13_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m14_num : List (List ℤ) := [[3950354760, 37124636550, 146772840051, 319388975991, 421858526193, 351195140313, 184685673564, 59329771434, 10595962512, 803538792], [75421194, -2319871134, -21603345858, -74592584208, -133431154686, -136740445812, -82948328964, -29329358364, -5561785944, -434600640], [-860869913, -6908256219, -21698721180, -33669870264, -25498356282, -6179469102, 3531789216, 2814948936, 702919296, 60466176], [65841114, 834603180, 3725085870, 8165164068, 9288551556, 5686859988, 1842824520, 281195712, 13436928], [46596983, 286620423, 632256588, 512404110, 53461296, -130984776, -64012032, -8957952], [-7055768, -45712176, -113707116, -124774452, -66075912, -16407360, -1492992], [246738, 1493238, 3716640, 3692952, 1586304, 248832], [236, 4092, -1512, -1728]]
def e1_stable_m14_den : List (List ℤ) := [[151164000, 1434053520, 5629711104, 12124816128, 15874595136, 13144896432, 6899652576, 2218352832, 397229184, 30233088], [86049600, 703115808, 2264038560, 3797920224, 3645992736, 2050624512, 656916480, 108055296, 6718464], [2901600, 9705168, -20590848, -117152784, -174143520, -116857728, -36951552, -4478976], [-2620800, -17630784, -42562944, -47977920, -26956800, -7278336, -746496], [124800, 803904, 1797120, 1771200, 777600, 124416]]

theorem e1_stable_m14_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m14_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m14_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m14_num t k ∧ 0 < poly e1_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m14_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m14_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e1_stable_m15_num : List (List ℤ) := [[2677779040, 25467477550, 99676572441, 214013259261, 279735193035, 231424914105, 121363994844, 38970820764, 6966207360, 529079040], [67401006, -1408319666, -14293367832, -49475246760, -87920975394, -89773485030, -54444615588, -19284499440, -3666181824, -287214336], [-576126475, -4682227593, -14494404546, -22144966362, -16639361928, -3992763456, 2352920400, 1868246208, 467493120, 40310784], [43677708, 562830352, 2508981264, 5403663540, 6113850840, 3750963552, 1220738688, 186997248, 8957952], [31180703, 194172705, 413315844, 334901340, 37024992, -85670784, -42425856, -5971968], [-4738734, -31364942, -74884020, -81858672, -43706304, -10927872, -995328], [168616, 1080008, 2431824, 2390976, 1043712, 165888]]
def e1_stable_m15_den : List (List ℤ) := [[100776000, 956035680, 3753140736, 8083210752, 10583063424, 8763264288, 4599768384, 1478901888, 264819456, 20155392], [57366400, 468743872, 1509359040, 2531946816, 2430661824, 1367083008, 437944320, 72036864, 4478976], [1934400, 6470112, -13727232, -78101856, -116095680, -77905152, -24634368, -2985984], [-1747200, -11753856, -28375296, -31985280, -17971200, -4852224, -497664], [83200, 535936, 1198080, 1180800, 518400, 82944]]

theorem e1_stable_m15_early (t k : ℚ) (hl : (1/6) ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_1_18_6_lower] at hl
  rw [← span_1_18_6_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨1, 18, 6⟩ ⟨28, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e1_stable_m15_num ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e1_stable_m15_den ⟨3, 24, 1⟩ ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e1_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e1_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 27, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 27, 6, 4⟩ : Band).upper t) :
    0 < poly e1_stable_m15_num t k ∧ 0 < poly e1_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e1_stable_m15_num (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e1_stable_m15_den (24) ⟨44, 0, 27, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR04E1Stable
