module

public import EH26.MarkerDesign

/-! Explicit polynomial size and exponential accuracy for the cutting
at inverse error t = 2^a. We sample t²+d tests, of which at most d
are needed to specify a single piece. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Geo

private theorem square (a : Nat) (ha : 4 ≤ a) : a*a ≤ 2^a := by
  induction ha with
  | refl => decide
  | @step a ha ih =>
    have ha0 : 4 ≤ a := ha
    have h := Nat.mul_le_mul_right a ha
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

def digits (a c d : Nat) := c+(a+a+1)*d
def draws (a d : Nat) := 2^a*2^a+d
def precision (a : Nat) := ((2^a:Nat):Rat)⁻¹

theorem descriptions {a c d : Nat} (ha : 4+c+3*d ≤ a) :
    c*(draws a d+1)^d ≤ 2^(digits a c d) ∧ digits a c d < 2^a := by
  have ha2 := power_growth a
  have p : 1 ≤ 2^a := by omega
  have b : draws a d + 1 ≤ 2^(a+a+1) := by
    have := Nat.mul_le_mul_right (2^a) p
    unfold draws
    rw [Nat.pow_succ,Nat.pow_add]
    omega
  constructor
  · rw [digits,Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_of_lt (power_growth c)) (Nat.pow_le_pow_left b d)
  · apply Nat.lt_of_lt_of_le _ (square a (by omega))
    have u := Nat.mul_le_mul_left a ha
    have v := Nat.mul_le_mul_left c (show 1 ≤ a by omega)
    have w := Nat.mul_le_mul_left d (show 1 ≤ a by omega)
    unfold digits
    grind

theorem precision_range (a : Nat) : 0 ≤ precision a ∧ precision a ≤ 1 := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 2^a from Nat.pow_pos (by decide))
  rw [Rat.natCast_ofNat] at h
  have p : 0 < ((2^a:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have v := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have q := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  have r := Rat.mul_le_mul_of_nonneg_right h v
  exact ⟨v,by unfold precision; grind⟩

theorem room {a c d : Nat} (ha : 4+c+3*d ≤ a) :
    (c:Rat)*decay (precision a) (draws a d) d < 1 := by
  let t := 2^a
  have p := Rat.natCast_pos.mpr (show 0 < t from Nat.pow_pos (by decide))
  obtain ⟨h,u⟩ := precision_range a
  have e := Cutting.decay (precision a) t h u (by
    unfold precision
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]
    exact Rat.le_refl)
  have z := Rat.pow_nonneg (n:=t*t) (show 0 ≤ 1-precision a by grind)
  have w := pow_mono (Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (by decide)) e t
  rw [EH25.Geo.pow_mul,← pow_exp,one_pow] at w
  obtain ⟨small,lt⟩ := descriptions ha
  have le : c*(draws a d+1)^d*2 ≤ 2^t := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show digits a c d+1 ≤ t from lt)
    rw [Nat.pow_succ] at this
    exact Nat.le_trans (Nat.mul_le_mul_right _ small) this
  have r := Rat.natCast_le_natCast.mpr le
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_add,Rat.natCast_ofNat] at r
  have fin := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r z) w
  unfold decay
  rw [show draws a d - d = t*t by unfold draws t; omega]
  grind

variable {A D : Type} {S : System D} {s : Nat}

theorem design (L : Dist A) (test : A → D → Prop) (rs : List (List A → D))
    (d a : Nat) (large : 4+rs.length+3*d ≤ a)
    (desc : Described L (fun x z => Varies S s z (test x)) (S.member s) (draws a d) d rs) :
    ∃ J : Design A S s, J.law = L ∧ J.test = test ∧ J.error = precision a ∧
      J.size ≤ 2^(digits a rs.length d) :=
  ⟨⟨L,test,rs,draws a d,d,precision a,(precision_range a).1,(precision_range a).2,
    room large,desc⟩,rfl,rfl,rfl,(descriptions large).1⟩

end EH26.Geo.Words.Game.Marker
