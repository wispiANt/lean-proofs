module

public import OddHulls.D.Cover
public import OddHulls.Fit

/-! The five kinds of stars against `T(n)`, `n ≥ 15`: data and kernel runs. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.C (ang_pos)

/-! ### Data: chords for the five lines -/

def look (L : List (List (ℕ × ℕ))) (z : ZMod 5) : List (ℕ × ℕ) := L.getD z.val []

/-- Chords for `f` of length 1.44 on a line. -/
def twoP : List (List (ℕ × ℕ)) :=
   [[(4, 2224925), (3, 2224926), (3, 2224926), (4, 2224922), (1, 2224943)],
    [(668047, 2224925), (771709, 2121263), (813712, 2037257), (834868, 1952633), (846412, 1860280)],
    [(675583, 2224925), (1078346, 1822162), (1252689, 1473476), (1332494, 1154255), (1369523, 858022)],
    [(675583, 2224925), (1078346, 1822162), (1252689, 1473476), (1332494, 1154255), (1369523, 858022)],
    [(668047, 2224925), (771709, 2121263), (813712, 2037257), (834868, 1952633), (846412, 1860280)]]

/-- Chords for `f` of length .72 on a line. -/
def consP : List (List (ℕ × ℕ)) :=
   [[(4, 1112463), (4, 1112463), (3, 1112465), (3, 1112465), (1, 1112481)],
    [(296673, 1112463), (390506, 1018630), (411662, 976318), (419704, 944149), (423206, 916131)],
    [(192205, 1112463), (567927, 736741), (647733, 577129), (674451, 470256), (684762, 387767)],
    [(192205, 1112463), (567927, 736741), (647733, 577129), (674451, 470256), (684762, 387767)],
    [(296673, 1112463), (390506, 1018630), (411662, 976318), (419704, 944149), (423206, 916131)]]

/-- Chords for `f` of length .8388 on a line. -/
def oneP : List (List (ℕ × ℕ)) :=
   [[(3, 1296020), (4, 1296019), (3, 1296021), (3, 1296021), (1, 1296037)],
    [(355080, 1296020), (453001, 1198099), (478289, 1147523), (488436, 1106935), (493035, 1070140)],
    [(259804, 1296020), (651396, 904428), (749353, 708514), (783988, 569974), (797747, 459899)],
    [(259804, 1296020), (651396, 904428), (749353, 708514), (783988, 569974), (797747, 459899)],
    [(355080, 1296020), (453001, 1198099), (478289, 1147523), (488436, 1106935), (493035, 1070140)]]

/-- Chords for `f` of length 1 between two lines. -/
def oppP : List (List (ℕ × ℕ)) :=
   [[(270974, 1545088), (296372, 1519690), (303997, 1504440), (307358, 1490996), (309017, 1477721)],
    [(472211, 1545088), (699759, 1317540), (768285, 1180488), (796364, 1068171), (809017, 966946)],
    [(94911, 1545088), (724752, 915247), (912734, 539283), (976499, 284222), (1000000, 96211)],
    [(472211, 1545088), (699759, 1317540), (768285, 1180488), (796364, 1068171), (809017, 966946)],
    [(270974, 1545088), (296372, 1519690), (303997, 1504440), (307358, 1490996), (309017, 1477721)]]

/-- Chords for `f` of the special case. -/
def specP : List (List (ℕ × ℕ)) :=
   [[(337514, 1202652), (456682, 1083484), (485405, 1026038), (496520, 981577), (501408, 942470)],
    [(53973, 1202652), (55223, 1201402), (55529, 1200790), (55653, 1200294), (55708, 1199853)],
    [(307192, 1202652), (382587, 1127257), (400857, 1090717), (408051, 1061940), (411274, 1036153)],
    [(260803, 1202652), (602511, 860944), (682083, 701800), (710016, 590067), (721159, 500920)],
    [(181833, 1202652), (611518, 772967), (709841, 576321), (742905, 444064), (755587, 342606)]]

/-! ### Runs -/

theorem two_run : rowsOK 1726000 638191 2224924 false (look twoP) = true := by decide +kernel
theorem path_two_run : rowsOK 1664000 638191 2224924 true (look twoP) = true := by decide +kernel
theorem cons_run : rowsOK 1168000 159548 1112462 false (look consP) = true := by decide +kernel
theorem one_run : rowsOK 1062798 0 1296019 true (look oneP) = true := by decide +kernel
theorem opp_run : rowsOK 1337462 0 1545087 false (look oppP) = true := by decide +kernel
theorem spec_run : rowsOK 1140200 0 1202652 false (look specP) = true := by decide +kernel

/-- False inputs are rejected: two groups instead of one with one missed edge, a mass that is `.1` too large, and
chords that are too low. -/
example : rowsOK 1062798 0 1296019 false (look oneP) = false := by decide +kernel
example : rowsOK 1040200 0 1202652 false (look specP) = false := by decide +kernel
example : chords 951058 309018 (10 ^ 12) [(1, 1), (1, 1), (1, 1), (1, 1), (951058, 1)] = false := by decide +kernel

/-! ### `f` on a line -/

def rayOK (h₀ : ℕ) (P : List (List (ℕ × ℕ))) : Bool :=
  [0, 1, 2, 3, 4].all fun z : ℕ => chords (h₀ * sn (2 * z) / 10 ^ 6 + 1) (h₀ * sn (2 * z + 5) / 10 ^ 6 + 1) (h₀ ^ 2) (P.getD z [])

theorem two_ray : rayOK 1440000 twoP = true := by decide +kernel
theorem cons_ray : rayOK 720000 consP = true := by decide +kernel
theorem one_ray : rayOK 838800 oneP = true := by decide +kernel

theorem dot_unit (a b : ℝ) : dot (unit a) (unit b) = cos (a - b) := by rw [cos_sub]; rfl
theorem det_unit (a b : ℝ) : det (unit a) (unit b) = sin (b - a) := by rw [sin_sub]; simp only [det, unit]; ring

theorem sn_mod (n q : ℤ) : sn (n + 10 * q) = sn n := by simp only [sn, Int.add_mul_emod_self_left]

theorem up_div (a b : ℕ) : (a : ℝ) / 10 ^ 6 * b ≤ ((a * b / 10 ^ 6 + 1 : ℕ) : ℝ) := by
  have : a * b ≤ (a * b / 10 ^ 6 + 1) * 10 ^ 6 := by omega
  have : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 this
  push_cast at this ⊢; linarith

theorem ray_covers {h₀ : ℕ} {P : List (List (ℕ × ℕ))} (hP : rayOK h₀ P = true) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ h₀ / 10 ^ 6)
    (i l : ℤ) : Covers (fun z => 2 * (rad 5 + si 5 / 2) * len z) (ray 5 (1 / 2) i) (h • ray 5 (1 / 2) l)
      (real (look P) ((i : ZMod 5) - (l : ZMod 5))) := by
  set z := ((i - l) % 5).toNat with hz
  have hz5 : z < 5 := by omega
  have e1 : i - l = z + 5 * ((i - l) / 5) := by omega
  have e2 : ((i : ZMod 5) - (l : ZMod 5)).val = z := by
    have := ZMod.val_intCast (n := 5) (i - l)
    rw [Int.cast_sub] at this; push_cast at this; omega
  have hc : chords (h₀ * sn (2 * z) / 10 ^ 6 + 1) (h₀ * sn (2 * z + 5) / 10 ^ 6 + 1) (h₀ ^ 2) (P.getD z []) = true := by
    exact List.all_eq_true.1 hP z (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have hang : ((l : ℝ) + 1 / 2) * ang 5 - (i + 1 / 2) * ang 5 = -((2 * (i - l) : ℤ) * (ang 5 / 2)) := by push_cast; ring
  have s1 : sn (2 * (i - l)) = sn (2 * z) := by
    rw [e1, show 2 * ((z : ℤ) + 5 * ((i - l) / 5)) = 2 * z + 10 * ((i - l) / 5) by ring, sn_mod]
  have s2 : sn (2 * (i - l) + 5) = sn (2 * z + 5) := by
    rw [e1, show 2 * ((z : ℤ) + 5 * ((i - l) / 5)) + 5 = 2 * z + 5 + 10 * ((i - l) / 5) by ring, sn_mod]
  have hm : Meets (ray 5 (1 / 2) i) (h • ray 5 (1 / 2) l) (h₀ * sn (2 * z) / 10 ^ 6 + 1) (h₀ * sn (2 * z + 5) / 10 ^ 6 + 1)
      (h₀ ^ 2) := by
    refine ⟨OddHulls.C.len_unit _, ?_, ?_, ?_⟩
    · have a1 := abs_sin_le (2 * (i - l))
      rw [show det (ray 5 (1 / 2) i) (h • ray 5 (1 / 2) l) = h * det (ray 5 (1 / 2) i) (ray 5 (1 / 2) l) by simp [det]; ring,
        ray, ray, det_unit, hang, sin_neg, abs_mul, abs_neg, abs_of_nonneg h0]
      rw [s1] at a1
      have := up_div h₀ (sn (2 * z))
      calc _ ≤ h₀ / 10 ^ 6 * ((sn (2 * z) : ℝ) / 10 ^ 6) := mul_le_mul h1 a1 (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this (by norm_num)
    · have a1 := abs_cos_le (2 * (i - l))
      rw [show dot (ray 5 (1 / 2) i) (h • ray 5 (1 / 2) l) = h * dot (ray 5 (1 / 2) i) (ray 5 (1 / 2) l) by simp [dot]; ring,
        ray, ray, dot_unit, ← neg_sub, hang, neg_neg, abs_mul, abs_of_nonneg h0]
      rw [s2] at a1
      have := up_div h₀ (sn (2 * z + 5))
      calc _ ≤ h₀ / 10 ^ 6 * ((sn (2 * z + 5) : ℝ) / 10 ^ 6) := mul_le_mul h1 a1 (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this (by norm_num)
    · have h2 := pow_le_pow_left₀ h0 h1 2
      have h3 := cos_sq_add_sin_sq (((l : ℝ) + 1 / 2) * ang 5)
      simp only [ray, unit, Prod.smul_mk, smul_eq_mul]
      push_cast
      calc _ = h ^ 2 := by linear_combination h ^ 2 * h3
        _ ≤ _ := h2.trans_eq (by ring)
  have := chords_sound hm hc
  rwa [real, look, e2]

theorem shift_inj (l : ZMod 5) : Function.Injective fun i => i - l := sub_left_injective
theorem shift_adj (l i j : ZMod 5) : Adj i j ↔ Adj (i - l) (j - l) := by
  unfold Adj; constructor <;> rintro (h | h)
  · exact .inl (by rw [h]; ring)
  · exact .inr (by rw [h]; ring)
  · exact .inl (by linear_combination h)
  · exact .inr (by linear_combination h)

abbrev N5 : Point → ℝ := fun z => 2 * (rad 5 + si 5 / 2) * len z

/-- A star with `f` on a line. -/
theorem ray_star {h₀ D EX F₀ m : ℕ} {b : Bool} {P : List (List (ℕ × ℕ))} (hP : rayOK h₀ P = true)
    (hr : rowsOK D EX F₀ b (look P) = true) (hF : 1545086 * h₀ ≤ F₀ * 10 ^ 6) {h q extra X : ℝ} {one : Prop}
    {l : ℤ} (hb : b = true → one) (hm : 14 ≤ m) (h0 : 0 ≤ h) (h1 : h ≤ h₀ / 10 ^ 6)
    (hS : Star 5 (1 / 2) N5 ⊤ q extra (h • ray 5 (1 / 2) l) one (X - discConst 5 (si 5 / 2)))
    (hq0 : 0 ≤ q) (hq : q ≤ co 5 * m - D / 10 ^ 6) (hx : extra ≤ EX / 10 ^ 6) : X ≤ five (m + 1) := by
  refine star_lt hr hb hm (shift_inj (l : ZMod 5)) (shift_adj (l : ZMod 5)) hS hq0 hq hx ?_ fun i => ray_covers hP h0 h1 i l
  rw [len_smul, ray, OddHulls.C.len_unit, mul_one, abs_of_nonneg h0]
  have h2 := β5_bd
  have h3 : β5 * h ≤ 1.545086 * (h₀ / 10 ^ 6) := mul_le_mul h2.2 h1 h0 (by norm_num)
  have h4 : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 hF
  push_cast at h4; linarith

end OddHulls.D
