module
public import SignBounds.Far
public import SignBounds.LinearTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Generated certificate. All mathematical claims are checked by Lean. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Certificate.Far
set_option maxHeartbeats 4000000


def q2 (z : ℕ) : ℕ :=
  7784628224*z^0 +
  1*z^1

def f2 (z : ℝ) : ℝ :=
  7784628224*z^0 +
  1*z^1

theorem cast2 (z : ℕ) : (q2 z : ℝ) = f2 z := by
  unfold q2 f2
  push_cast
  rfl

theorem mono2 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f2 x ≤ f2 y := by
  unfold f2
  gcongr

theorem step2 {l u : ℕ} (a : W)
    (h : a.M = 539796567 ∨ test l u 30198988800 (q2 l) (q2 u) 539796567 a)
    {s v : ℝ} (hs : s = 15*(1-Real.cos (theta*v))) (hp : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) :
    |spectrum.c 2| * |Real.cos ((2:ℕ)*spectrum.θ*v)| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  rcases h with h|h
  · rw [h]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (abs_nonneg _)
      (Real.abs_cos_le_one _) (by positivity)))
    norm_num [spectrum,unit,D]
  let t := f2 ((1-s)*D) / 30198988800
  have hD := dpos
  have lo : (l:ℝ) ≤ (1-s)*D := (div_le_iff₀ dpos).mp hl
  have up : (1-s)*D ≤ (u:ℝ) := (le_div_iff₀ dpos).mp hu
  have h0 : 0 ≤ (1-s)*D := le_trans (by positivity) lo
  have eq : Real.cos ((2:ℕ)*spectrum.θ*v) = 1-s*t := by
    change Real.cos ((2:ℕ)*theta*v) = _
    rw [mul_assoc]
    push_cast
    rw [cosine_2]
    unfold t f2 D
    rw [hs]
    push_cast
    ring
  rw [eq]
  apply term h (by norm_num) hl hu hp he
  · norm_num [spectrum,unit,D]
  · rw [cast2]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono2 (by positivity) lo
  · rw [cast2]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono2 h0 up


def q3 (z : ℕ) : ℕ :=
  33308622844032188416*z^0 +
  11542724608*z^1 +
  1*z^2

def f3 (z : ℝ) : ℝ :=
  33308622844032188416*z^0 +
  11542724608*z^1 +
  1*z^2

theorem cast3 (z : ℕ) : (q3 z : ℝ) = f3 z := by
  unfold q3 f3
  push_cast
  rfl

theorem mono3 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f3 x ≤ f3 y := by
  unfold f3
  gcongr

theorem step3 {l u : ℕ} (a : W)
    (h : a.M = 5368710 ∨ test l u 60798594969501696000 (q3 l) (q3 u) 5368710 a)
    {s v : ℝ} (hs : s = 15*(1-Real.cos (theta*v))) (hp : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) :
    |spectrum.c 3| * |Real.cos ((3:ℕ)*spectrum.θ*v)| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  rcases h with h|h
  · rw [h]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (abs_nonneg _)
      (Real.abs_cos_le_one _) (by positivity)))
    norm_num [spectrum,unit,D]
  let t := f3 ((1-s)*D) / 60798594969501696000
  have hD := dpos
  have lo : (l:ℝ) ≤ (1-s)*D := (div_le_iff₀ dpos).mp hl
  have up : (1-s)*D ≤ (u:ℝ) := (le_div_iff₀ dpos).mp hu
  have h0 : 0 ≤ (1-s)*D := le_trans (by positivity) lo
  have eq : Real.cos ((3:ℕ)*spectrum.θ*v) = 1-s*t := by
    change Real.cos ((3:ℕ)*theta*v) = _
    rw [mul_assoc]
    push_cast
    rw [cosine_3]
    unfold t f3 D
    rw [hs]
    push_cast
    ring
  rw [eq]
  apply term h (by norm_num) hl hu hp he
  · norm_num [spectrum,unit,D]
  · rw [cast3]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono3 (by positivity) lo
  · rw [cast3]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono3 h0 up


def q4 (z : ℕ) : ℕ :=
  109944549739032835664478470144*z^0 +
  72634054790231359488*z^1 +
  15300820992*z^2 +
  1*z^3

def f4 (z : ℝ) : ℝ :=
  109944549739032835664478470144*z^0 +
  72634054790231359488*z^1 +
  15300820992*z^2 +
  1*z^3

theorem cast4 (z : ℕ) : (q4 z : ℝ) = f4 z := by
  unfold q4 f4
  push_cast
  rfl

theorem mono4 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f4 x ≤ f4 y := by
  unfold f4
  gcongr

theorem step4 {l u : ℕ} (a : W)
    (h : a.M = 209379656 ∨ test l u 122403739235981203939000320000 (q4 l) (q4 u) 209379656 a)
    {s v : ℝ} (hs : s = 15*(1-Real.cos (theta*v))) (hp : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) :
    |spectrum.c 4| * |Real.cos ((4:ℕ)*spectrum.θ*v)| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  rcases h with h|h
  · rw [h]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (abs_nonneg _)
      (Real.abs_cos_le_one _) (by positivity)))
    norm_num [spectrum,unit,D]
  let t := f4 ((1-s)*D) / 122403739235981203939000320000
  have hD := dpos
  have lo : (l:ℝ) ≤ (1-s)*D := (div_le_iff₀ dpos).mp hl
  have up : (1-s)*D ≤ (u:ℝ) := (le_div_iff₀ dpos).mp hu
  have h0 : 0 ≤ (1-s)*D := le_trans (by positivity) lo
  have eq : Real.cos ((4:ℕ)*spectrum.θ*v) = 1-s*t := by
    change Real.cos ((4:ℕ)*theta*v) = _
    rw [mul_assoc]
    push_cast
    rw [cosine_4]
    unfold t f4 D
    rw [hs]
    push_cast
    ring
  rw [eq]
  apply term h (by norm_num) hl hu hp he
  · norm_num [spectrum,unit,D]
  · rw [cast4]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono4 (by positivity) lo
  · rw [cast4]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono4 h0 up


def q8 (z : ℕ) : ℕ :=
  3980211685019855643007004906705194606918436444763587977141639184384*z^0 +
  12573651497681127373095765096042108484393310024565545500672*z^1 +
  14657597207121617317638704675735266171940455317504*z^2 +
  8050221424296347946222645129388186664960*z^3 +
  2340770528970629593233086218240*z^4 +
  371168666889366798336*z^5 +
  30333206528*z^6 +
  1*z^7

def f8 (z : ℝ) : ℝ :=
  3980211685019855643007004906705194606918436444763587977141639184384*z^0 +
  12573651497681127373095765096042108484393310024565545500672*z^1 +
  14657597207121617317638704675735266171940455317504*z^2 +
  8050221424296347946222645129388186664960*z^3 +
  2340770528970629593233086218240*z^4 +
  371168666889366798336*z^5 +
  30333206528*z^6 +
  1*z^7

theorem cast8 (z : ℕ) : (q8 z : ℝ) = f8 z := by
  unfold q8 f8
  push_cast
  rfl

theorem mono8 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f8 x ≤ f8 y := by
  unfold f8
  gcongr

theorem step8 {l u : ℕ} (a : W)
    (h : a.M = 30064772 ∨ test l u 2010940648724219359937822969026635710744509476129322775347200000000 (q8 l) (q8 u) 30064772 a)
    {s v : ℝ} (hs : s = 15*(1-Real.cos (theta*v))) (hp : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) :
    |spectrum.c 8| * |Real.cos ((8:ℕ)*spectrum.θ*v)| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  rcases h with h|h
  · rw [h]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (abs_nonneg _)
      (Real.abs_cos_le_one _) (by positivity)))
    norm_num [spectrum,unit,D]
  let t := f8 ((1-s)*D) / 2010940648724219359937822969026635710744509476129322775347200000000
  have hD := dpos
  have lo : (l:ℝ) ≤ (1-s)*D := (div_le_iff₀ dpos).mp hl
  have up : (1-s)*D ≤ (u:ℝ) := (le_div_iff₀ dpos).mp hu
  have h0 : 0 ≤ (1-s)*D := le_trans (by positivity) lo
  have eq : Real.cos ((8:ℕ)*spectrum.θ*v) = 1-s*t := by
    change Real.cos ((8:ℕ)*theta*v) = _
    rw [mul_assoc]
    push_cast
    rw [cosine_8]
    unfold t f8 D
    rw [hs]
    push_cast
    ring
  rw [eq]
  apply term h (by norm_num) hl hu hp he
  · norm_num [spectrum,unit,D]
  · rw [cast8]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono8 (by positivity) lo
  · rw [cast8]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono8 h0 up


def q13 (z : ℕ) : ℕ :=
  62437064996124533058049479332047790667228542794944043946769944791613756251476012339579741338427858580701567778816*z^0 +
  829621232698798744507815419074175759209880174677667893800727597664819628556345553424235166523768384258048*z^1 +
  3792238470632933832804906464009902080999314067197024381658186400893931541378755865467316670038016*z^2 +
  7389379305224313155607513353312954880384316207056245142423231341757169018359519043911680*z^3 +
  7763948526383870439566519061006278352139605022638955168875177018852615986872320*z^4 +
  4957160693613874471887126539290012600364074350890546391547278344060928*z^5 +
  2050802781873352747319975118754859656236544710597372127739904*z^6 +
  567957539362205875618029249180387832151928112939008*z^7 +
  106323391316370628517420601518706099486720*z^8 +
  13286795934540151114942203822080*z^9 +
  1062110921720548294656*z^10 +
  49123688448*z^11 +
  1*z^12

def f13 (z : ℝ) : ℝ :=
  62437064996124533058049479332047790667228542794944043946769944791613756251476012339579741338427858580701567778816*z^0 +
  829621232698798744507815419074175759209880174677667893800727597664819628556345553424235166523768384258048*z^1 +
  3792238470632933832804906464009902080999314067197024381658186400893931541378755865467316670038016*z^2 +
  7389379305224313155607513353312954880384316207056245142423231341757169018359519043911680*z^3 +
  7763948526383870439566519061006278352139605022638955168875177018852615986872320*z^4 +
  4957160693613874471887126539290012600364074350890546391547278344060928*z^5 +
  2050802781873352747319975118754859656236544710597372127739904*z^6 +
  567957539362205875618029249180387832151928112939008*z^7 +
  106323391316370628517420601518706099486720*z^8 +
  13286795934540151114942203822080*z^9 +
  1062110921720548294656*z^10 +
  49123688448*z^11 +
  1*z^12

theorem cast13 (z : ℕ) : (q13 z : ℝ) = f13 z := by
  unfold q13 f13
  push_cast
  rfl

theorem mono13 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f13 x ≤ f13 y := by
  unfold f13
  gcongr

theorem step13 {l u : ℕ} (a : W)
    (h : a.M = 5368710 ∨ test l u 66512758966221350103403870930573414765814993792914564729302289400545797263003284836606620768183255040000000000000 (q13 l) (q13 u) 5368710 a)
    {s v : ℝ} (hs : s = 15*(1-Real.cos (theta*v))) (hp : 0 < s)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hl : unit l ≤ 1-s) (hu : 1-s ≤ unit u) :
    |spectrum.c 13| * |Real.cos ((13:ℕ)*spectrum.θ*v)| ^ ((3:ℝ)/v^2) ≤ unit a.M := by
  rcases h with h|h
  · rw [h]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (abs_nonneg _)
      (Real.abs_cos_le_one _) (by positivity)))
    norm_num [spectrum,unit,D]
  let t := f13 ((1-s)*D) / 66512758966221350103403870930573414765814993792914564729302289400545797263003284836606620768183255040000000000000
  have hD := dpos
  have lo : (l:ℝ) ≤ (1-s)*D := (div_le_iff₀ dpos).mp hl
  have up : (1-s)*D ≤ (u:ℝ) := (le_div_iff₀ dpos).mp hu
  have h0 : 0 ≤ (1-s)*D := le_trans (by positivity) lo
  have eq : Real.cos ((13:ℕ)*spectrum.θ*v) = 1-s*t := by
    change Real.cos ((13:ℕ)*theta*v) = _
    rw [mul_assoc]
    push_cast
    rw [cosine_13]
    unfold t f13 D
    rw [hs]
    push_cast
    ring
  rw [eq]
  apply term h (by norm_num) hl hu hp he
  · norm_num [spectrum,unit,D]
  · rw [cast13]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono13 (by positivity) lo
  · rw [cast13]
    unfold t
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact mono13 h0 up

end QuadraticSigns.Certificate.Far