module
public import SignBounds.LinearAverage
public import SignBounds.Certificate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Generated certificate. All mathematical claims are checked by Lean. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Certificate
open Finset
set_option maxHeartbeats 4000000

def theta : ℝ := Real.arccos (14 / 15)

def spectrum : LinSpectrum where
  J := {2,3,4,8,13}
  θ := theta
  c := fun j =>
    if j = 0 then 1524564643935798381432324574323120248258312515735031/1124899274783630568607259192503988742828369140625000 else
    if j = 2 then 198589517818282714481945621662918042940761051/98756589281416126736439764499664306640625000 else
    if j = 3 then 1/50 else
    if j = 4 then 39/50 else
    if j = 8 then -14/125 else
    if j = 13 then 1/50 else
    0

theorem cosine_2 (x : ℝ) :
    Real.cos (2 * x) =
    (-1) * (Real.cos x)^0 +
    (2) * (Real.cos x)^2 := by
  have hh : Real.cos (2 * x) + Real.cos (0 * x) =
      2 * Real.cos (1 * x) * Real.cos x := by
    rw [show (2:ℝ)*x = 1*x+x by ring, show (0:ℝ)*x = 1*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [zero_mul, Real.cos_zero, one_mul] at hh
  linarith only [hh]

theorem cosine_3 (x : ℝ) :
    Real.cos (3 * x) =
    (-3) * (Real.cos x)^1 +
    (4) * (Real.cos x)^3 := by
  have hh : Real.cos (3 * x) + Real.cos (1 * x) =
      2 * Real.cos (2 * x) * Real.cos x := by
    rw [show (3:ℝ)*x = 2*x+x by ring, show (1:ℝ)*x = 2*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_2, one_mul] at hh
  linarith only [hh]

theorem cosine_4 (x : ℝ) :
    Real.cos (4 * x) =
    (1) * (Real.cos x)^0 +
    (-8) * (Real.cos x)^2 +
    (8) * (Real.cos x)^4 := by
  have hh : Real.cos (4 * x) + Real.cos (2 * x) =
      2 * Real.cos (3 * x) * Real.cos x := by
    rw [show (4:ℝ)*x = 3*x+x by ring, show (2:ℝ)*x = 3*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_3, cosine_2] at hh
  linarith only [hh]

theorem cosine_5 (x : ℝ) :
    Real.cos (5 * x) =
    (5) * (Real.cos x)^1 +
    (-20) * (Real.cos x)^3 +
    (16) * (Real.cos x)^5 := by
  have hh : Real.cos (5 * x) + Real.cos (3 * x) =
      2 * Real.cos (4 * x) * Real.cos x := by
    rw [show (5:ℝ)*x = 4*x+x by ring, show (3:ℝ)*x = 4*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_4, cosine_3] at hh
  linarith only [hh]

theorem cosine_6 (x : ℝ) :
    Real.cos (6 * x) =
    (-1) * (Real.cos x)^0 +
    (18) * (Real.cos x)^2 +
    (-48) * (Real.cos x)^4 +
    (32) * (Real.cos x)^6 := by
  have hh : Real.cos (6 * x) + Real.cos (4 * x) =
      2 * Real.cos (5 * x) * Real.cos x := by
    rw [show (6:ℝ)*x = 5*x+x by ring, show (4:ℝ)*x = 5*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_5, cosine_4] at hh
  linarith only [hh]

theorem cosine_7 (x : ℝ) :
    Real.cos (7 * x) =
    (-7) * (Real.cos x)^1 +
    (56) * (Real.cos x)^3 +
    (-112) * (Real.cos x)^5 +
    (64) * (Real.cos x)^7 := by
  have hh : Real.cos (7 * x) + Real.cos (5 * x) =
      2 * Real.cos (6 * x) * Real.cos x := by
    rw [show (7:ℝ)*x = 6*x+x by ring, show (5:ℝ)*x = 6*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_6, cosine_5] at hh
  linarith only [hh]

theorem cosine_8 (x : ℝ) :
    Real.cos (8 * x) =
    (1) * (Real.cos x)^0 +
    (-32) * (Real.cos x)^2 +
    (160) * (Real.cos x)^4 +
    (-256) * (Real.cos x)^6 +
    (128) * (Real.cos x)^8 := by
  have hh : Real.cos (8 * x) + Real.cos (6 * x) =
      2 * Real.cos (7 * x) * Real.cos x := by
    rw [show (8:ℝ)*x = 7*x+x by ring, show (6:ℝ)*x = 7*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_7, cosine_6] at hh
  linarith only [hh]

theorem cosine_9 (x : ℝ) :
    Real.cos (9 * x) =
    (9) * (Real.cos x)^1 +
    (-120) * (Real.cos x)^3 +
    (432) * (Real.cos x)^5 +
    (-576) * (Real.cos x)^7 +
    (256) * (Real.cos x)^9 := by
  have hh : Real.cos (9 * x) + Real.cos (7 * x) =
      2 * Real.cos (8 * x) * Real.cos x := by
    rw [show (9:ℝ)*x = 8*x+x by ring, show (7:ℝ)*x = 8*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_8, cosine_7] at hh
  linarith only [hh]

theorem cosine_10 (x : ℝ) :
    Real.cos (10 * x) =
    (-1) * (Real.cos x)^0 +
    (50) * (Real.cos x)^2 +
    (-400) * (Real.cos x)^4 +
    (1120) * (Real.cos x)^6 +
    (-1280) * (Real.cos x)^8 +
    (512) * (Real.cos x)^10 := by
  have hh : Real.cos (10 * x) + Real.cos (8 * x) =
      2 * Real.cos (9 * x) * Real.cos x := by
    rw [show (10:ℝ)*x = 9*x+x by ring, show (8:ℝ)*x = 9*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_9, cosine_8] at hh
  linarith only [hh]

theorem cosine_11 (x : ℝ) :
    Real.cos (11 * x) =
    (-11) * (Real.cos x)^1 +
    (220) * (Real.cos x)^3 +
    (-1232) * (Real.cos x)^5 +
    (2816) * (Real.cos x)^7 +
    (-2816) * (Real.cos x)^9 +
    (1024) * (Real.cos x)^11 := by
  have hh : Real.cos (11 * x) + Real.cos (9 * x) =
      2 * Real.cos (10 * x) * Real.cos x := by
    rw [show (11:ℝ)*x = 10*x+x by ring, show (9:ℝ)*x = 10*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_10, cosine_9] at hh
  linarith only [hh]

theorem cosine_12 (x : ℝ) :
    Real.cos (12 * x) =
    (1) * (Real.cos x)^0 +
    (-72) * (Real.cos x)^2 +
    (840) * (Real.cos x)^4 +
    (-3584) * (Real.cos x)^6 +
    (6912) * (Real.cos x)^8 +
    (-6144) * (Real.cos x)^10 +
    (2048) * (Real.cos x)^12 := by
  have hh : Real.cos (12 * x) + Real.cos (10 * x) =
      2 * Real.cos (11 * x) * Real.cos x := by
    rw [show (12:ℝ)*x = 11*x+x by ring, show (10:ℝ)*x = 11*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_11, cosine_10] at hh
  linarith only [hh]

theorem cosine_13 (x : ℝ) :
    Real.cos (13 * x) =
    (13) * (Real.cos x)^1 +
    (-364) * (Real.cos x)^3 +
    (2912) * (Real.cos x)^5 +
    (-9984) * (Real.cos x)^7 +
    (16640) * (Real.cos x)^9 +
    (-13312) * (Real.cos x)^11 +
    (4096) * (Real.cos x)^13 := by
  have hh : Real.cos (13 * x) + Real.cos (11 * x) =
      2 * Real.cos (12 * x) * Real.cos x := by
    rw [show (13:ℝ)*x = 12*x+x by ring, show (11:ℝ)*x = 12*x-x by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [cosine_12, cosine_11] at hh
  linarith only [hh]

theorem spectrum_eval (u : ℝ) : spectrum.P u = P (Real.cos (theta * u)) := by
  norm_num [LinSpectrum.P, spectrum, mul_assoc]
  rw [cosine_2, cosine_3, cosine_4, cosine_8, cosine_13]
  unfold P
  ring

def remainder (z : ℝ) :=
    (724203147404367477124456972657028150362636051/49378294640708063368219882249832153320312500) * z^0 +
    (145144678706428/14416259765625) * z^1 +
    (1653427495124/192216796875) * z^2 +
    (-3299678704/2373046875) * z^3 +
    (-112179364864/4271484375) * z^4 +
    (3467540096/284765625) * z^5 +
    (564187904/6328125) * z^6 +
    (-13201792/253125) * z^7 +
    (-19453952/84375) * z^8 +
    (-97792/1875) * z^9 +
    (57344/375) * z^10 +
    (2048/25) * z^11

theorem tangent_id (z : ℝ) :
    P z - P (14/15) - slope (14/15) * (z-14/15) + 2 * (z-14/15)^2 =
      (z-14/15)^2 * remainder z := by
  unfold P slope remainder
  ring

theorem rem_0 (z : ℝ) (hl : 13/20 ≤ z) (hu : z ≤ 33/40) :
    0 ≤ remainder z := by
  have id (x : ℝ) : remainder ((13/20) + (7/40) * x) =
        (498143264917444140568771159368534342093335673737/25281686856042528444528579711914062500000000000) * x^0 * (1-x)^11 +
        (10733196331443613101276068495866764410483316462839/50563373712085056889057159423828125000000000000) * x^1 * (1-x)^10 +
        (20901780603372430277118234383803805558179767691303/20225349484834022755622863769531250000000000000) * x^2 * (1-x)^9 +
        (40423450143583423689439302959553290304134193585731/13483566323222681837081909179687500000000000000) * x^3 * (1-x)^8 +
        (77536219303135714143875112167727197997947342249587/13483566323222681837081909179687500000000000000) * x^4 * (1-x)^7 +
        (147265274054551507529463656726541987643996491139799/19262237604603831195831298828125000000000000000) * x^5 * (1-x)^6 +
        (276422334513427758813623220404810776683409242045223/38524475209207662391662597656250000000000000000) * x^6 * (1-x)^5 +
        (511553553444934727525385486239636057322659548543571/107868530585781454696655273437500000000000000000) * x^7 * (1-x)^4 +
        (930688281012834373971835479679484078775720708415267/431474122343125818786621093750000000000000000000) * x^8 * (1-x)^3 +
        (1658926594209429229244980958049024392388019785971159/2588844734058754912719726562500000000000000000000) * x^9 * (1-x)^2 +
        (2885952836346674365317357598725654141469307394207943/25888447340587549127197265625000000000000000000000) * x^10 * (1-x)^1 +
        (443819084351620266557748778130983875152470063329001/51776894681175098254394531250000000000000000000000) * x^11 * (1-x)^0 := by
    unfold remainder
    ring
  let x := (z - (13/20)) / (7/40)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have he : z = (13/20) + (7/40) * x := by unfold x; ring
  have hy : 0 ≤ 1-x := by unfold x; linarith
  rw [he, id]
  positivity

theorem rem_1 (z : ℝ) (hl : 33/40 ≤ z) (hu : z ≤ 73/80) :
    0 ≤ remainder z := by
  have id (x : ℝ) : remainder ((33/40) + (7/80) * x) =
        (443819084351620266557748778130983875152470063329001/51776894681175098254394531250000000000000000000000) * x^0 * (1-x)^11 +
        (8874124110910120065770994480871159597092897301441147/103553789362350196508789062500000000000000000000000) * x^1 * (1-x)^10 +
        (15942361691488030922388761682455651512014926682960419/41421515744940078603515625000000000000000000000000) * x^2 * (1-x)^9 +
        (28248666033147580701558707426045892776703956149123963/27614343829960052402343750000000000000000000000000) * x^3 * (1-x)^8 +
        (49243917733535563850430768659158312313986067815826051/27614343829960052402343750000000000000000000000000) * x^4 * (1-x)^7 +
        (84179112570372201250717291944616559656525144664855227/39449062614228646289062500000000000000000000000000) * x^5 * (1-x)^6 +
        (140518028811937945693522227206181108674336452659788579/78898125228457292578125000000000000000000000000000) * x^6 * (1-x)^5 +
        (227807833333273855406351794687044866885282554977780283/220914750639680419218750000000000000000000000000000) * x^7 * (1-x)^4 +
        (356166640044354242592944963100011741244033890473138691/883659002558721676875000000000000000000000000000000) * x^8 * (1-x)^3 +
        (532353460697455304996037452329299124700458680604480507/5301954015352330061250000000000000000000000000000000) * x^9 * (1-x)^2 +
        (753967492738316218247059733706789107109371493289039139/53019540153523300612500000000000000000000000000000000) * x^10 * (1-x)^1 +
        (91929565862072776599855145519394530014136283691934673/106039080307046601225000000000000000000000000000000000) * x^11 * (1-x)^0 := by
    unfold remainder
    ring
  let x := (z - (33/40)) / (7/80)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have he : z = (33/40) + (7/80) * x := by unfold x; ring
  have hy : 0 ≤ 1-x := by unfold x; linarith
  rw [he, id]
  positivity

theorem rem_2 (z : ℝ) (hl : 73/80 ≤ z) (hu : z ≤ 153/160) :
    0 ≤ remainder z := by
  have id (x : ℝ) : remainder ((73/80) + (7/160) * x) =
        (91929565862072776599855145519394530014136283691934673/106039080307046601225000000000000000000000000000000000) * x^0 * (1-x)^11 +
        (1525740687971769191301100334726441276247754375255765931/212078160614093202450000000000000000000000000000000000) * x^1 * (1-x)^10 +
        (2182830950275231484405092411255785684888868888450984987/84831264245637280980000000000000000000000000000000000) * x^2 * (1-x)^9 +
        (2904227917920095903929541178148238189556656996872673099/56554176163758187320000000000000000000000000000000000) * x^3 * (1-x)^8 +
        (3493540151355261085829034137634280753007528623872299323/56554176163758187320000000000000000000000000000000000) * x^4 * (1-x)^7 +
        (3693120230604780835426214208769975524875397366152801771/80791680233940267600000000000000000000000000000000000) * x^5 * (1-x)^6 +
        (3725912429753049263328986497082777416244496667120056667/161583360467880535200000000000000000000000000000000000) * x^6 * (1-x)^5 +
        (6531686176320611302073914896299457608170012163585816459/452433409310065498560000000000000000000000000000000000) * x^7 * (1-x)^4 +
        (25185853889569716076636515402947773428094346379173586043/1809733637240261994240000000000000000000000000000000000) * x^8 * (1-x)^3 +
        (105015720791865409126656424744967115462054648111130375211/10858401823441571965440000000000000000000000000000000000) * x^9 * (1-x)^2 +
        (385381551024341581785039959634575561638472871203950203547/108584018234415719654400000000000000000000000000000000000) * x^10 * (1-x)^1 +
        (114980409546375098743825755703475019432282808372420100929/217168036468831439308800000000000000000000000000000000000) * x^11 * (1-x)^0 := by
    unfold remainder
    ring
  let x := (z - (73/80)) / (7/160)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have he : z = (73/80) + (7/160) * x := by unfold x; ring
  have hy : 0 ≤ 1-x := by unfold x; linarith
  rw [he, id]
  positivity

theorem rem_3 (z : ℝ) (hl : 153/160 ≤ z) (hu : z ≤ 1) :
    0 ≤ remainder z := by
  have id (x : ℝ) : remainder ((153/160) + (7/160) * x) =
        (114980409546375098743825755703475019432282808372420100929/217168036468831439308800000000000000000000000000000000000) * x^0 * (1-x)^11 +
        (54962684624111531524815209568978103257289876305791931667/6786501139650982478400000000000000000000000000000000000) * x^1 * (1-x)^10 +
        (9359955058645442683416559659594393842815934340622673099/169662528491274561960000000000000000000000000000000000) * x^2 * (1-x)^9 +
        (389161289475710793095992375650832130661876832459949257/1767318005117443353750000000000000000000000000000000) * x^3 * (1-x)^8 +
        (126533640762692363670600525368278331967451134079342783/220914750639680419218750000000000000000000000000000) * x^4 * (1-x)^7 +
        (5038694377539828949100439330137797135222018968116669/4931132826778580786132812500000000000000000000000) * x^5 * (1-x)^6 +
        (98540183303412500024338375775421411936917361043571/77048950418415324783325195312500000000000000000) * x^6 * (1-x)^5 +
        (3794554170564061908074810868074409691785724722553/3370891580805670459270477294921875000000000000) * x^7 * (1-x)^4 +
        (1153191048264643256797812306361926964992024442357/1685445790402835229635238647460937500000000000) * x^8 * (1-x)^3 +
        (173167391679294912946717396925928047805246951779/632042171401063211113214492797851562500000000) * x^9 * (1-x)^2 +
        (6433690962309075554627426473751498122675258747/98756589281416126736439764499664306640625000) * x^10 * (1-x)^1 +
        (344513758124332646638656130753341626925136051/49378294640708063368219882249832153320312500) * x^11 * (1-x)^0 := by
    unfold remainder
    ring
  let x := (z - (153/160)) / (7/160)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have he : z = (153/160) + (7/160) * x := by unfold x; ring
  have hy : 0 ≤ 1-x := by unfold x; linarith
  rw [he, id]
  positivity

theorem rem_nonneg (z : ℝ) (hl : 13/20 ≤ z) (hu : z ≤ 1) : 0 ≤ remainder z := by
  rcases le_total z (33/40) with h | h0
  · exact rem_0 z hl h
  rcases le_total z (73/80) with h | h1
  · exact rem_1 z h0 h
  rcases le_total z (153/160) with h | h2
  · exact rem_2 z h1 h
  exact rem_3 z h2 hu

theorem tangent (z : ℝ) (hl : 13/20 ≤ z) (hu : z ≤ 1) :
    P (14/15) + slope (14/15) * (z-14/15) - 2 * (z-14/15)^2 ≤ P z := by
  have h := mul_nonneg (sq_nonneg (z-14/15)) (rem_nonneg z hl hu)
  rw [← tangent_id] at h
  linarith

end QuadraticSigns.Certificate
