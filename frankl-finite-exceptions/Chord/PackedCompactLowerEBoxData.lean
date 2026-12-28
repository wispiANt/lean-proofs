module

public import Chord.PackedCompactLowerE
public import Chord.PackedRectangleClosedEnclosure
public import Chord.CertificatePolynomialContinuity
public import Chord.PackedBoxCoordinates
public import Chord.PackedCompactExpEnclosure

@[expose] public section

/-! Rational box data and input enclosures for compact lower E on
the negative half-line in the first mean band. -/

open Set Chord.Packing Chord.Packing.PackedRationalRectangle

namespace Chord.AnalyticKernel

structure CompactLowerEBox where
  a₀ : ℚ
  a₁ : ℚ
  m₀ : ℚ
  m₁ : ℚ
  highDeficit : Bool
  degree : ℕ
  valueExp : ℚ
  valueMoment : ℕ → ℚ
  errorExp : ℚ
  errorMoment : ℚ

namespace CompactLowerEBox

def argument (b : CompactLowerEBox) : Enclosure := boxCoordinate b.a₀ b.a₁ 0
def mean (b : CompactLowerEBox) : Enclosure := boxCoordinate b.m₀ b.m₁ 1

def deficit (b : CompactLowerEBox) : Enclosure :=
  if b.highDeficit then Enclosure.constant (28/25) else
    ((Enclosure.constant 2).add b.mean.neg).mul (Enclosure.constant (1/3))

def centerExp (b : CompactLowerEBox) : ℚ := (b.a₀+b.a₁)/2
def centerMoment (b : CompactLowerEBox) : ℚ := (b.a₀*b.m₀+b.a₁*b.m₁)/2
def radiusExp (b : CompactLowerEBox) : ℚ := (b.a₁-b.a₀)/2
def radiusMoment (b : CompactLowerEBox) : ℚ := (b.a₁*b.m₁-b.a₀*b.m₀)/2

def shiftExp (b : CompactLowerEBox) : PackedRationalRectangle :=
  (scalar b.centerExp).subtract b.argument.approx

def shiftMoment (b : CompactLowerEBox) : PackedRationalRectangle :=
  (scalar b.centerMoment).subtract (b.argument.approx.mul b.mean.approx)

def exp (b : CompactLowerEBox) : Enclosure :=
  ⟨centeredSeries b.degree (fun _ => b.valueExp) b.shiftExp,1+b.errorExp,b.errorExp⟩

def moment (b : CompactLowerEBox) : Enclosure :=
  ⟨centeredSeries b.degree b.valueMoment b.shiftMoment,1+b.errorMoment,b.errorMoment⟩

def inputs (b : CompactLowerEBox) : CompactLowerEInput → Enclosure
  | .argument => b.argument
  | .mean => b.mean
  | .deficit => b.deficit
  | .expNeg => b.exp
  | .moment => b.moment

theorem argument_valid (b : CompactLowerEBox) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    b.argument.ValidAt 1 X Y (((b.a₀ : ℝ)+(b.a₁ : ℝ)*X)/(1+X)) := by
  simpa only [argument,ite_true] using boxCoordinate_valid b.a₀ b.a₁ 0 (s := 1) hx hy

theorem mean_valid (b : CompactLowerEBox) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    b.mean.ValidAt 1 X Y (((b.m₀ : ℝ)+(b.m₁ : ℝ)*Y)/(1+Y)) := by
  have he : (1 : Fin 2) ≠ 0 := by decide
  simpa only [mean,he,ite_false] using boxCoordinate_valid b.m₀ b.m₁ 1 (s := 1) hx hy

theorem deficit_valid (b : CompactLowerEBox) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let m := ((b.m₀ : ℝ)+(b.m₁ : ℝ)*Y)/(1+Y)
    b.deficit.ValidAt 1 X Y (if b.highDeficit then 28/25 else (2-m)/3) := by
  intro m
  unfold deficit
  split
  · convert Enclosure.constant_validAt (28/25) 1 X Y using 1
    norm_num
  · have h := ((Enclosure.constant_validAt 2 1 X Y).add (b.mean_valid hx hy).neg hx hy).mul
      (Enclosure.constant_validAt (1/3) 1 X Y) (by norm_num) le_rfl
    change (((Enclosure.constant 2).add b.mean.neg).mul (Enclosure.constant (1/3))).ValidAt 1 X Y ((2-m)/3)
    have he : (2-m)/3 = (((2 : ℚ) : ℝ)+(-m))*((1/3 : ℚ) : ℝ) := by norm_num; ring
    rw [he]
    exact h

theorem argument_value (b : CompactLowerEBox) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    b.argument.approx.value X Y = ((b.a₀ : ℝ)+(b.a₁ : ℝ)*X)/(1+X) := by
  simpa only [argument,boxCoordinate,ite_true] using value_coordinate b.a₀ b.a₁ 0 hx hy

theorem mean_value (b : CompactLowerEBox) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    b.mean.approx.value X Y = ((b.m₀ : ℝ)+(b.m₁ : ℝ)*Y)/(1+Y) := by
  have he : (1 : Fin 2) ≠ 0 := by decide
  simpa only [mean,boxCoordinate,he,ite_false] using value_coordinate b.m₀ b.m₁ 1 hx hy

structure Valid (b : CompactLowerEBox) where
  argumentNonneg : 0 ≤ b.a₀
  argumentOrder : b.a₀ < b.a₁
  meanNonneg : 0 ≤ b.m₀
  meanOrder : b.m₀ < b.m₁
  expTolerance : ℚ
  momentTolerance : ℕ → ℚ
  expCenter : |Real.exp (-(b.centerExp : ℝ))-(b.valueExp : ℝ)| ≤ (expTolerance : ℝ)
  momentCenter : ∀ j ∈ Finset.range (b.degree+1),
    |dampedMoment j (b.centerMoment : ℝ)-(b.valueMoment j : ℝ)| ≤ (momentTolerance j : ℝ)
  expError : (b.radiusExp : ℝ)^(b.degree+1)/(b.degree+1).factorial+
    (expTolerance : ℝ)*(∑ j ∈ Finset.range (b.degree+1), (b.radiusExp : ℝ)^j/j.factorial) ≤
      (b.errorExp : ℝ)
  momentError : (b.radiusMoment : ℝ)^(b.degree+1)/((b.degree+1).factorial*(0+b.degree+2 : ℕ))+
    (∑ j ∈ Finset.range (b.degree+1), ((b.radiusMoment : ℝ)^j/j.factorial)*(momentTolerance j : ℝ)) ≤
      (b.errorMoment : ℝ)

set_option maxHeartbeats 60000 in
theorem exp_valid {b : CompactLowerEBox} (hb : b.Valid) {X Y : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let a := ((b.a₀ : ℝ)+(b.a₁ : ℝ)*X)/(1+X)
    b.exp.ValidAt 1 X Y (Real.exp (-a)) := by
  intro a
  have h₀ : (0 : ℝ) ≤ b.a₀ := by exact_mod_cast hb.argumentNonneg
  have h₁ : (b.a₀ : ℝ) ≤ b.a₁ := by exact_mod_cast hb.argumentOrder.le
  have ha : (b.a₀ : ℝ) ≤ a ∧ a ≤ b.a₁ := normalized_coordinate_between h₁ hx
  have hc : (b.centerExp : ℝ) = ((b.a₀ : ℝ)+b.a₁)/2 := by push_cast [centerExp]; rfl
  have hr : (b.radiusExp : ℝ) = ((b.a₁ : ℝ)-b.a₀)/2 := by push_cast [radiusExp]; rfl
  have hp := (b.argument_valid hx hy).1
  have hs : 0 < b.shiftExp.denominator := denominator_add_pos b.centerExp.den_pos hp
  have hv : b.shiftExp.value X Y = (b.centerExp : ℝ)-a := by
    unfold shiftExp
    rw [value_subtract _ _ hx hy b.centerExp.den_pos hp,value_scalar,b.argument_value hx hy]
  have hρ : |a-(b.centerExp : ℝ)| ≤ b.radiusExp := by
    apply centered_coordinate_radius ha <;> rw [hc,hr] <;> linarith
  exact exp_neg_centeredSeries_enclosure b.degree hs hx hy hv
    (by rw [hc]; linarith only [h₀,h₁]) (h₀.trans ha.1) hρ hb.expCenter hb.expError

set_option maxHeartbeats 70000 in
theorem dampedMoment_valid {b : CompactLowerEBox} (hb : b.Valid) (k : ℕ)
    (c tolerance : ℕ → ℚ) (error : ℚ)
    (hCoeff : ∀ j ∈ Finset.range (b.degree+1),
      |dampedMoment (k+j) (b.centerMoment : ℝ)-(c j : ℝ)| ≤ (tolerance j : ℝ))
    (hError : (b.radiusMoment : ℝ)^(b.degree+1)/((b.degree+1).factorial*(k+b.degree+2 : ℕ))+
      (∑ j ∈ Finset.range (b.degree+1), ((b.radiusMoment : ℝ)^j/j.factorial)*(tolerance j : ℝ))
        ≤ (error : ℝ))
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let a := ((b.a₀ : ℝ)+(b.a₁ : ℝ)*X)/(1+X)
    let m := ((b.m₀ : ℝ)+(b.m₁ : ℝ)*Y)/(1+Y)
    (⟨centeredSeries b.degree c b.shiftMoment,1/(k+1 : ℕ)+error,error⟩ : Enclosure).ValidAt
      1 X Y (dampedMoment k (m*a)) := by
  intro a m
  have ha₀ : (0 : ℝ) ≤ b.a₀ := by exact_mod_cast hb.argumentNonneg
  have hm₀ : (0 : ℝ) ≤ b.m₀ := by exact_mod_cast hb.meanNonneg
  have ha₁ : (b.a₀ : ℝ) ≤ b.a₁ := by exact_mod_cast hb.argumentOrder.le
  have hm₁ : (b.m₀ : ℝ) ≤ b.m₁ := by exact_mod_cast hb.meanOrder.le
  have ha : (b.a₀ : ℝ) ≤ a ∧ a ≤ b.a₁ := normalized_coordinate_between ha₁ hx
  have hm : (b.m₀ : ℝ) ≤ m ∧ m ≤ b.m₁ := normalized_coordinate_between hm₁ hy
  have hA := ha₀.trans ha.1
  have hM := hm₀.trans hm.1
  have hp : (b.a₀ : ℝ)*b.m₀ ≤ m*a ∧ m*a ≤ (b.a₁ : ℝ)*b.m₁ := by
    rw [mul_comm m a]
    exact ⟨mul_le_mul ha.1 hm.1 hm₀ hA, mul_le_mul ha.2 hm.2 hM (ha₀.trans ha₁)⟩
  have hc : (b.centerMoment : ℝ) = ((b.a₀ : ℝ)*b.m₀+b.a₁*b.m₁)/2 := by
    push_cast [centerMoment]
    rfl
  have hr : (b.radiusMoment : ℝ) = ((b.a₁ : ℝ)*b.m₁-b.a₀*b.m₀)/2 := by
    push_cast [radiusMoment]
    rfl
  have hArg := (b.argument_valid hx hy).1
  have hMean := (b.mean_valid hx hy).1
  have hProduct := Nat.mul_pos hArg hMean
  have hs : 0 < b.shiftMoment.denominator := denominator_add_pos b.centerMoment.den_pos hProduct
  have hv : b.shiftMoment.value X Y = (b.centerMoment : ℝ)-m*a := by
    unfold shiftMoment
    rw [value_subtract _ _ hx hy b.centerMoment.den_pos hProduct,value_scalar,
      value_mul _ _ X Y,b.argument_value hx hy,b.mean_value hx hy,mul_comm a m]
  have hρ : |m*a-(b.centerMoment : ℝ)| ≤ b.radiusMoment := by
    apply centered_coordinate_radius hp <;> rw [hc,hr] <;> linarith
  have hNonneg : (0 : ℝ) ≤ b.centerMoment := by
    rw [hc]
    exact div_nonneg (add_nonneg (mul_nonneg ha₀ hm₀) (mul_nonneg (ha₀.trans ha₁) (hm₀.trans hm₁))) (by norm_num)
  exact dampedMoment_centeredSeries_enclosure k b.degree c tolerance
    hs hx hy hv hNonneg (mul_nonneg hM hA) hρ hCoeff hError

theorem moment_valid {b : CompactLowerEBox} (hb : b.Valid) {X Y : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let a := ((b.a₀ : ℝ)+(b.a₁ : ℝ)*X)/(1+X)
    let m := ((b.m₀ : ℝ)+(b.m₁ : ℝ)*Y)/(1+Y)
    b.moment.ValidAt 1 X Y (dampedMoment 0 (m*a)) := by
  have h := dampedMoment_valid hb 0 b.valueMoment hb.momentTolerance b.errorMoment
    (by simpa only [zero_add] using hb.momentCenter) hb.momentError hx hy
  simpa only [moment,Nat.zero_add,Nat.cast_one,div_one] using h

end CompactLowerEBox
end Chord.AnalyticKernel
