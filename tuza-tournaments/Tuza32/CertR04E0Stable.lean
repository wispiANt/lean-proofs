module

public import Tuza32.CertSound

@[expose] public section

-- Generated coefficient certificates.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Tuza32.Cert.CertR04E0Stable

def e0_stable_m00_num : List (List ℤ) := [[10615, 10023, 2358], [-5184, -4896, -1152], [648, 612, 144]]
def e0_stable_m00_den : List (List ℤ) := [[325, 306, 72]]

private theorem span_0_3_1_lower : (⟨0, 3, 1⟩ : Span).lower = 0 := by decide +kernel
private theorem span_0_3_1_upper : (⟨0, 3, 1⟩ : Span).upper = 3 := by decide +kernel

theorem e0_stable_m00_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

private theorem span_3_24_1_lower : (⟨3, 24, 1⟩ : Span).lower = 3 := by decide +kernel
private theorem span_3_24_1_upper : (⟨3, 24, 1⟩ : Span).upper = 24 := by decide +kernel

theorem e0_stable_m00_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m00_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m00_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m00_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m00_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m00_num t k ∧ 0 < poly e0_stable_m00_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m00_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m00_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m01_num : List (List ℤ) := [[161042640, 1193633922, 3232991313, 4404949452, 3313402200, 1391421888, 304826247, 27061938], [-105717014, -773263026, -2046223161, -2709312759, -1963669311, -786303531, -162186462, -13331952], [24023845, 172523652, 439037325, 553568472, 375367446, 137109348, 24844320, 1679616], [-2141823, -14974257, -35312742, -40411062, -23659452, -6765120, -746496], [63355, 434952, 878787, 851850, 381024, 62208], [-59, -1023, 378, 432]]
def e0_stable_m01_den : List (List ℤ) := [[5038800, 36716424, 100834344, 138265272, 103968360, 43514496, 9494496, 839808], [-826800, -5700264, -14317632, -17125560, -10465200, -3157056, -373248], [31200, 200976, 449280, 442800, 194400, 31104]]

theorem e0_stable_m01_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m01_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m01_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m01_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m01_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m01_num t k ∧ 0 < poly e0_stable_m01_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m01_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m01_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m02_num : List (List ℤ) := [[58777120, 391081210, 1164418755, 1658695455, 1251054585, 516110535, 110137320, 9491580], [-37691942, -246317294, -730935672, -1010786112, -729463374, -285179130, -57094308, -4548960], [8310911, 52100869, 155591994, 205655850, 137650968, 48700440, 8538048, 559872], [-701764, -3944344, -12468888, -15198372, -8632872, -2348352, -248832], [17701, 61759, 325344, 353196, 143424, 20736], [118, 2046, -756, -864]]
def e0_stable_m02_den : List (List ℤ) := [[1768000, 12855040, 35185872, 48016944, 35871120, 14884560, 3211488, 279936], [-280800, -1933584, -4847424, -5782320, -3520800, -1057536, -124416], [10400, 66992, 149760, 147600, 64800, 10368]]

theorem e0_stable_m02_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m02_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m02_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m02_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m02_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m02_num t k ∧ 0 < poly e0_stable_m02_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m02_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m02_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m04_num : List (List ℤ) := [[7886840, 69400430, 209273385, 326793420, 294482520, 152689860, 41943015, 4702050], [-1141534, -13956994, -55035435, -104296149, -110053593, -64306629, -19204290, -2274480], [-987639, -6441248, -11548335, -8040636, 1224342, 4396356, 1982880, 279936], [244355, 1783817, 3730722, 4101390, 2336364, 629856, 62208], [-11489, -90980, -139893, -129942, -61344, -10368], [59, 1023, -378, -432]]
def e0_stable_m04_den : List (List ℤ) := [[221000, 1805780, 5784756, 9544572, 8823060, 4594320, 1255824, 139968], [75400, 516892, 1286736, 1519380, 912600, 269568, 31104], [-5200, -33496, -74880, -73800, -32400, -5184]]

theorem e0_stable_m04_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m04_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m04_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m04_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m04_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m04_num t k ∧ 0 < poly e0_stable_m04_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m04_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m04_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m08_num : List (List ℤ) := [[65830560, 548534334, 1873289241, 3272144769, 3160605015, 1701113481, 476879724, 54211356], [-2776706, -69659058, -419613912, -1017146592, -1200424698, -732686310, -222616188, -26663904], [-12505723, -77525181, -161439318, -119182482, 8145360, 52015608, 23654592, 3359232], [2818716, 18639864, 45824832, 51388452, 28398600, 7496064, 746496], [-121433, -749703, -1803132, -1797012, -782784, -124416], [-118, -2046, 756, 864]]
def e0_stable_m08_den : List (List ℤ) := [[2121600, 17971968, 59970528, 102963744, 98586720, 52853472, 14789952, 1679616], [936000, 6403680, 15890112, 18675360, 11145600, 3265920, 373248], [-62400, -401952, -898560, -885600, -388800, -62208]]

theorem e0_stable_m08_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m08_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m08_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m08_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m08_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m08_num t k ∧ 0 < poly e0_stable_m08_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m08_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m08_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m03_num : List (List ℤ) := [[3279649440, 23207945010, 72108732015, 112770178803, 98670140199, 50730972705, 15244301250, 2477840382, 168197796], [-2460833134, -17065462182, -52327966968, -79098034356, -65918485098, -31905659430, -8918306064, -1329258600, -81251424], [691955355, 4633288929, 14029013106, 20220582042, 15655541814, 6873080526, 1691043804, 211981536, 10077696], [-89319188, -561492852, -1697869116, -2283146460, -1566620352, -575435664, -107168832, -7838208], [5233775, 28986645, 93435606, 114663978, 65235132, 17713728, 1866240], [-102954, -340734, -1920816, -2105352, -857952, -124416], [-590, -10230, 3780, 4320]]
def e0_stable_m03_den : List (List ℤ) := [[100776000, 764561280, 2236985424, 3370311504, 2908958832, 1494100080, 450976896, 73763136, 5038848], [-26613600, -192398928, -522222912, -704947536, -519994080, -212961312, -45396288, -3919104], [2277600, 15607248, 38826720, 45802800, 27475200, 8102592, 933120], [-62400, -401952, -898560, -885600, -388800, -62208]]

theorem e0_stable_m03_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m03_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m03_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m03_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m03_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m03_num t k ∧ 0 < poly e0_stable_m03_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m03_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m03_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m05_num : List (List ℤ) := [[881438160, 8144261790, 26002824075, 43819589358, 44181558864, 27303693840, 10046862945, 2006957412, 166623156], [-223540186, -2472694758, -9262231209, -17537465871, -19448050995, -12879619407, -4931310294, -995732352, -81251424], [-96721289, -597203478, -841386051, -47447424, 1158095880, 1299294270, 609516900, 130100256, 10077696], [39270137, 291006183, 616897746, 683938674, 394139844, 102759840, 6018624, -1119744], [-4227565, -32807664, -63000207, -67590288, -39201732, -10901952, -1119744], [146593, 1273149, 1632114, 1435104, 707616, 124416], [-826, -14322, 5292, 6048]]
def e0_stable_m05_den : List (List ℤ) := [[25194000, 213814920, 724470264, 1296332424, 1349433432, 841382640, 308559456, 61166016, 5038848], [5943600, 39970728, 95878944, 104996952, 52857360, 8452512, -1819584, -559872], [-1497600, -10208448, -25183008, -29341440, -17301600, -4992192, -559872], [62400, 401952, 898560, 885600, 388800, 62208]]

theorem e0_stable_m05_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m05_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m05_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m05_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m05_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m05_num t k ∧ 0 < poly e0_stable_m05_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m05_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m05_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m09_num : List (List ℤ) := [[407507360, 3575518862, 12768277509, 23902862535, 25851779289, 16647692103, 6272238726, 1271376000, 106655616], [-61755186, -816800250, -4049894454, -9332510850, -11513797272, -8020337796, -3143605464, -642756384, -52907904], [-75751087, -467290779, -863029380, -370216638, 609154020, 823368240, 398831040, 86033664, 6718464], [25894114, 176677450, 427369404, 486373032, 273514752, 69299712, 3981312, -746496], [-2639357, -17851289, -42796074, -48240432, -27141696, -7319808, -746496], [81580, 529052, 1175640, 1163808, 514944, 82944]]
def e0_stable_m09_den : List (List ℤ) := [[13436800, 118065664, 415757280, 772044768, 830310048, 531912096, 199376640, 40217472, 3359232], [4513600, 30447328, 73464384, 81415008, 42215040, 7739712, -964224, -373248], [-1019200, -6939616, -17088192, -19856160, -11664000, -3348864, -373248], [41600, 267968, 599040, 590400, 259200, 41472]]

theorem e0_stable_m09_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m09_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m09_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m09_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m09_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m09_num t k ∧ 0 < poly e0_stable_m09_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m09_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m09_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m06_num : List (List ℤ) := [[320631200, 2732150450, 9100981515, 16108254009, 16613930439, 10246806585, 3707040330, 722748096, 58366656], [-76743790, -799422070, -3099094794, -6299737182, -7207954344, -4752746604, -1780600968, -349756704, -27713664], [-35742993, -202811365, -364590732, -70843266, 424163628, 476488656, 216312768, 44696448, 3359232], [13779006, 91932966, 226851012, 257191272, 142324128, 35318592, 1959552, -373248], [-1404163, -9326695, -22714134, -25410384, -14055552, -3722112, -373248], [42836, 272740, 618024, 605664, 262656, 41472]]
def e0_stable_m06_den : List (List ℤ) := [[8840000, 74883200, 253059600, 451199952, 467457264, 289649520, 105364800, 20668608, 1679616], [2132000, 14357360, 34533120, 38037744, 19444320, 3356640, -544320, -186624], [-509600, -3469808, -8544096, -9928080, -5832000, -1674432, -186624], [20800, 133984, 299520, 295200, 129600, 20736]]

theorem e0_stable_m06_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m06_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m06_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m06_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m06_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m06_num t k ∧ 0 < poly e0_stable_m06_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m06_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m06_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m10_num : List (List ℤ) := [[670683840, 5354127300, 20027691180, 39652915743, 43930876419, 28223083125, 10448396145, 2065831452, 168460236], [-91243964, -1168954416, -5925667113, -15019956063, -19223150445, -13339132893, -5115126186, -1017042480, -81251424], [-124592636, -690769707, -1573084089, -780058890, 996108516, 1358388954, 637108092, 133039584, 10077696], [40783645, 245084247, 706882986, 823022262, 445330548, 107363232, 5832000, -1119744], [-3925490, -21528651, -69495759, -81328104, -43750044, -11244096, -1119744], [103459, 324327, 1990710, 2133648, 852768, 124416], [826, 14322, -5292, -6048]]
def e0_stable_m10_den : List (List ℤ) := [[21216000, 186084480, 653621184, 1209549024, 1294758432, 824294880, 306459936, 61166016, 5038848], [7238400, 48872832, 118141632, 131460192, 68895360, 13242528, -1259712, -559872], [-1560000, -10610400, -26081568, -30227040, -17690400, -5054400, -559872], [62400, 401952, 898560, 885600, 388800, 62208]]

theorem e0_stable_m10_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m10_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m10_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m10_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m10_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m10_num t k ∧ 0 < poly e0_stable_m10_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m10_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m10_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m12_num : List (List ℤ) := [[361247520, 3685066710, 14375656305, 29757295971, 36767499993, 27993299895, 12793344930, 3196457964, 333771192], [130028438, 878503446, 1340534502, -1124209206, -5704503084, -7314377760, -4517531352, -1368782064, -162502848], [-72656331, -688375359, -2280793860, -3662369262, -3113951688, -1216692252, -41471352, 102316608, 20155392], [-11724290, -50469426, 29858724, 276021216, 440217504, 304484832, 95831424, 11197440], [5242259, 36800007, 76056714, 81786564, 43375176, 10108800, 746496], [-267528, -2036928, -3329352, -3212784, -1508544, -248832], [1180, 20460, -7560, -8640]]
def e0_stable_m12_den : List (List ℤ) := [[10608000, 102589440, 407684448, 874641888, 1110716064, 855787680, 391070592, 97137792, 10077696], [8923200, 73578336, 237813696, 394644960, 364953600, 188910144, 51041664, 5598720], [1560000, 10423200, 24875712, 27531360, 15033600, 3888000, 373248], [-124800, -803904, -1797120, -1771200, -777600, -124416]]

theorem e0_stable_m12_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m12_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m12_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m12_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m12_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m12_num t k ∧ 0 < poly e0_stable_m12_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m12_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m12_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m07_num : List (List ℤ) := [[17922746400, 160371698250, 560571627735, 1060497554373, 1208050162173, 862108235631, 386888377320, 105754016502, 16049203272, 1034695944], [-6238124630, -63385242510, -244473741666, -504325763946, -612363471336, -453491991684, -205823048976, -55560638772, -8139576600, -495066816], [-1535938421, -7275270849, -4926092940, 27634470246, 65323895202, 62391310938, 31226650848, 8475884712, 1158095232, 60466176], [986758982, 6723287394, 16464993624, 18746057448, 10032502860, 1712441412, -541390392, -252922176, -26873856], [-161546505, -1123856997, -2785156668, -3336099318, -2083200120, -672311016, -99843840, -4478976], [10877728, 74775324, 174007512, 193688820, 108567864, 29253312, 2985984], [-263374, -1803354, -3624624, -3489480, -1544832, -248832], [236, 4092, -1512, -1728]]
def e0_stable_m07_den : List (List ℤ) := [[503880000, 4427462400, 15772294800, 30273470064, 34766663184, 24924253392, 11219484960, 3074677056, 467773056, 30233088], [68484000, 407446320, 708462720, 82547856, -1011737952, -1196570880, -602795520, -144446976, -13436928], [-41839200, -293096016, -756668736, -947920752, -627795360, -220558464, -37511424, -2239488], [4243200, 28830336, 70748928, 81786240, 47692800, 13561344, 1492992], [-124800, -803904, -1797120, -1771200, -777600, -124416]]

theorem e0_stable_m07_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m07_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m07_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m07_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m07_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m07_num t k ∧ 0 < poly e0_stable_m07_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m07_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m07_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m11_num : List (List ℤ) := [[4153469120, 34920651620, 135530156100, 284938651503, 348736063581, 260006553531, 119775367035, 33272491662, 5103740664, 331619184], [-1018404892, -11169770560, -53080742073, -131557434147, -177671324745, -139055522121, -64928739294, -17799368976, -2632553136, -161243136], [-711968164, -3812830747, -7035702297, 2194736382, 17378393130, 19211992128, 10045620000, 2773804176, 382672512, 20155392], [336808461, 2104162763, 5907396966, 6991693326, 3739277844, 661823784, -170228304, -83700864, -8957952], [-51667004, -313203385, -941262585, -1180481274, -726495912, -228654576, -33405696, -1492992], [3277091, 17475707, 58769826, 70214112, 38282544, 9932544, 995328], [-65900, -180180, -1303920, -1422864, -570240, -82944], [-472, -8184, 3024, 3456]]
def e0_stable_m11_den : List (List ℤ) := [[134368000, 1220967040, 4511769792, 8967719520, 10619234784, 7810051104, 3589502688, 1000304640, 154244736, 10077696], [31699200, 199948416, 410228544, 262498464, -163914624, -327869856, -185799744, -46842624, -4478976], [-14705600, -102901088, -265165152, -331241184, -218423520, -76220352, -12814848, -746496], [1435200, 9744096, 23882496, 27557280, 16027200, 4541184, 497664], [-41600, -267968, -599040, -590400, -259200, -41472]]

theorem e0_stable_m11_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m11_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m11_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m11_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m11_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m11_num t k ∧ 0 < poly e0_stable_m11_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m11_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m11_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m13_num : List (List ℤ) := [[2240803360, 23853768550, 97270016685, 213219951561, 285423251607, 244331664057, 133576565400, 44800954524, 8343632448, 656939808], [562431014, 3283204526, 230265336, -24786315144, -62376225498, -75133868382, -50891586228, -19551453408, -3945767904, -322486272], [-539403631, -5078484061, -16536510714, -26391672162, -22628356344, -8827670952, 332840016, 1470387168, 439499520, 40310784], [-24089420, 125127888, 1647172608, 4210682724, 5327752104, 3574726992, 1235085408, 193902336, 8957952], [40471675, 277690233, 520628688, 474764940, 145171872, -50598432, -38693376, -5971968], [-5164598, -38615942, -74399172, -79887744, -44502048, -11321856, -995328], [188176, 1567488, 2152656, 1995552, 974592, 165888], [-944, -16368, 6048, 6912]]
def e0_stable_m13_den : List (List ℤ) := [[67184000, 670949120, 2787180384, 6354767520, 8783818848, 7641420768, 4188355776, 1397347200, 258100992, 20155392], [49441600, 415449568, 1381520448, 2391950880, 2360185344, 1355812992, 440370432, 72783360, 4478976], [3931200, 20081376, 19850112, -38979936, -93026880, -71248896, -23887872, -2985984], [-1830400, -12289792, -29573376, -33166080, -18489600, -4935168, -497664], [83200, 535936, 1198080, 1180800, 518400, 82944]]

theorem e0_stable_m13_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m13_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m13_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m13_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m13_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m13_num t k ∧ 0 < poly e0_stable_m13_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m13_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m13_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m14_num : List (List ℤ) := [[3674366400, 36365140500, 151085495700, 345153104883, 477358449633, 413936517051, 225175440915, 74267558802, 13514688972, 1036270584], [975561620, 5269262640, 3234286395, -33825671523, -99107689725, -124380883341, -84088696374, -31676586732, -6229853208, -495066816], [-863444996, -7563396399, -25922727441, -44456561478, -38803326858, -14777945856, 620848476, 2351339928, 679404672, 60466176], [-48756983, 117254619, 2129118714, 6720090534, 8879253048, 5832473364, 1950040008, 297991872, 13436928], [64866184, 405112875, 916542711, 821832426, 219519396, -88399512, -59906304, -8957952], [-7786397, -50150361, -123738606, -134277156, -70072776, -17029440, -1492992], [249280, 1501572, 3738420, 3702024, 1586304, 248832], [236, 4092, -1512, -1728]]
def e0_stable_m14_den : List (List ℤ) := [[106080000, 1057718400, 4384612800, 9969472224, 13731086304, 11890024992, 6478068960, 2144589696, 392190336, 30233088], [78624000, 659963520, 2191187520, 3785248800, 3722754816, 2128174560, 686076480, 111974400, 6718464], [6676800, 35333664, 42213024, -44704224, -132023520, -104929344, -35645184, -4478976], [-2808000, -18836640, -45258624, -50634720, -28123200, -7464960, -746496], [124800, 803904, 1797120, 1771200, 777600, 124416]]

theorem e0_stable_m14_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m14_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m14_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m14_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m14_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m14_num t k ∧ 0 < poly e0_stable_m14_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m14_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m14_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

def e0_stable_m15_num : List (List ℤ) := [[22800011200, 235445173300, 1017523240140, 2444760480339, 3632071947939, 3490515967077, 2200155931305, 900108739656, 229406563476, 32996896128, 2040733440], [3573569460, 10386459360, -73137599109, -440259534135, -1003023965277, -1241269977429, -915449750046, -411810875280, -110369981808, -16119694656, -982575360], [-6024221068, -52912847919, -179201035953, -303652681542, -261111026628, -85399247862, 30419164764, 36947306304, 13082529024, 2065927680, 120932352], [276665641, 5773327903, 31234456062, 75569015286, 93929991876, 63602461656, 23363750160, 4196940480, 227867904, -13436928], [436142038, 2611268961, 5011004649, 2439279108, -2827516788, -3946610304, -1840423680, -373994496, -26873856], [-91766625, -610156001, -1467539454, -1613646720, -850189392, -189397440, -3794688, 2985984], [6768626, 44872106, 107340420, 117853632, 63403776, 16049664, 1492992], [-168616, -1080008, -2431824, -2390976, -1043712, -165888]]
def e0_stable_m15_den : List (List ℤ) := [[671840000, 6911043200, 29884651200, 71909216352, 106902491040, 102765664224, 64807820064, 26538539328, 6773051520, 975856896, 60466176], [427232000, 3631871360, 12274372800, 21709302624, 21993887232, 12997265184, 4282787520, 651597696, 5038848, -6718464], [-10129600, -202842208, -1122775200, -2722199904, -3407393952, -2347382592, -892995840, -174306816, -13436928], [-22235200, -148470496, -352453248, -381400992, -191367360, -33571584, 4105728, 1492992], [2662400, 17898752, 43161984, 48568320, 27216000, 7319808, 746496], [-83200, -535936, -1198080, -1180800, -518400, -82944]]

theorem e0_stable_m15_early (t k : ℚ) (hl : 0 ≤ t) (hh : t ≤ 3) (hk : (⟨28, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨28, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_0_3_1_lower] at hl
  rw [← span_0_3_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨0, 3, 1⟩ ⟨28, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midFixed (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_midScaled (t k : ℚ) (hl : 3 ≤ t) (hh : t ≤ 24) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  rw [← span_3_24_1_lower] at hl
  rw [← span_3_24_1_upper] at hh
  constructor
  · exact box_pos e0_stable_m15_num ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu
  · exact box_pos e0_stable_m15_den ⟨3, 24, 1⟩ ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hh hk hu

theorem e0_stable_m15_rayFixed (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨7, 0, 11, 0, 1⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨7, 0, 11, 0, 1⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨7, 0, 11, 0, 1⟩ .leaf (by decide +kernel) t k hl hk hu

theorem e0_stable_m15_rayScaled (t k : ℚ) (hl : 24 ≤ t) (hk : (⟨44, 0, 29, 6, 4⟩ : Band).lower t ≤ k) (hu : k ≤ (⟨44, 0, 29, 6, 4⟩ : Band).upper t) :
    0 < poly e0_stable_m15_num t k ∧ 0 < poly e0_stable_m15_den t k := by
  constructor
  · exact band_ray_pos e0_stable_m15_num (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu
  · exact band_ray_pos e0_stable_m15_den (24) ⟨44, 0, 29, 6, 4⟩ .leaf (by decide +kernel) t k hl hk hu

end Tuza32.Cert.CertR04E0Stable
