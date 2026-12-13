module

public import SarvateZhang.RestrictedCutOrbits
public import SarvateZhang.SaturatedStar
import all SarvateZhang.SaturatedStar

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

def regularStarMidpoint {A : Type*} [CommRing A] (p : A →+ ZMod 3) (a : A) (b : Bool) : A :=
  if p a = 0 then 0 else if b then 2 else 1

def residueWeight (m a : ZMod 3) : ℕ :=
  if a = 0 then 2*(if m = 0 then 1 else 0) else if m = 0 then 0 else 1

def midpointTag (a : ZMod 3) (b : Bool) : ZMod 3 :=
  if a = 0 then 0 else if b then 2 else 1

theorem regularStarMidpoint_tag {q : ℕ} (h3 : 3 ∣ q) (a : ZMod q) (b : Bool) :
    (ZMod.castHom h3 (ZMod 3)) (regularStarMidpoint (ZMod.castHom h3 (ZMod 3)).toAddMonoidHom a b) =
      midpointTag (ZMod.castHom h3 (ZMod 3) a) b := by
  let p := ZMod.castHom h3 (ZMod 3)
  have hp : p.toAddMonoidHom a = p a := rfl
  change p (regularStarMidpoint p.toAddMonoidHom a b) = midpointTag (p a) b
  by_cases h : p a = 0
  · simp only [regularStarMidpoint, hp, h, ite_true, map_zero, midpointTag]
  · cases b <;> simp only [regularStarMidpoint, hp, h, ite_false,
      Bool.false_eq_true, ite_true, map_one, map_ofNat, midpointTag]

private theorem regularStar_tags (m a : ZMod 3) :
    (∑ b : Bool, ((if m = midpointTag a b + midpointTag a b + a then (1 : ℕ) else 0) +
      (if m = midpointTag a b + midpointTag a b - a then 1 else 0))) =
      residueWeight m a + 2*(if m = 0 then 1 else 0) := by
  revert m a
  decide

private theorem regularStar_removedTags (m a : ZMod 3) :
    (∑ b : Bool, (if m = midpointTag a b + midpointTag a b then (1 : ℕ) else 0)) =
      residueWeight m a := by
  revert m a
  decide

private theorem residue_eq_zero_of_diff {A : Type*} [CommRing A] [DecidableEq A]
    (p : A →+ ZMod 3) {a x y : A} (h : diffCount a x y ≠ 0) :
    p a = 0 ↔ p (y-x) = 0 := by
  unfold diffCount at h
  by_cases h₀ : a = y-x
  · rw [h₀]
  · have h₁ : a = x-y := by by_contra! hn; simp [h₀,hn] at h
    rw [h₁]
    have hh : p (x-y) = -p (y-x) := (congrArg p (neg_sub y x)).symm.trans (p.map_neg _)
    exact (congrArg (· = 0) hh).to_iff.trans neg_eq_zero

private theorem residue_double_eq_zero (a : ZMod 3) : a+a = 0 ↔ a = 0 := by
  revert a
  decide

private theorem residueWeight_factor {q : ℕ} [NeZero q] (p : ZMod q →+ ZMod 3)
    (m : ZMod 3) (mode : Bool) {a x y : ZMod q} :
    let b := if mode then a+a else a
    residueWeight m (p a) * diffCount b x y =
      residueWeight m (p (y-x)) * diffCount b x y := by
  dsimp only
  by_cases h : diffCount (if mode then a + a else a) x y = 0
  · simp [h]
  · have hiff := residue_eq_zero_of_diff p h
    have hp : p a = 0 ↔ p (y-x) = 0 := by
      cases mode
      · exact hiff
      · simpa only [Bool.true_eq, ite_true, map_add, residue_double_eq_zero] using hiff
    by_cases ha : p a = 0
    · simp [residueWeight, ha, hp.mp ha]
    · have hn : p (y-x) ≠ 0 := fun h => ha (hp.mpr h)
      simp [residueWeight, ha, hn]

/-- The regular cuts add two net incidences precisely in the sum-zero class. -/
theorem regularStar_finiteBalance {q : ℕ} [NeZero q] (h3 : 3 ∣ q) (hodd : q % 2 = 1)
    {x y : ZMod q} (hxy : x ≠ y) :
    let p := (ZMod.castHom h3 (ZMod 3)).toAddMonoidHom
    let D := Finset.Icc 1 ((q-1)/2)
    let m := p (x+y)
    let i (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
    (∑ a ∈ D, ∑ b : Bool,
         ((if m = p (i a b + i a b + a) then diffCount (a : ZMod q) x y else 0) +
         (if m = p (i a b + i a b - a) then diffCount (a : ZMod q) x y else 0))) =
    (∑ a ∈ D, ∑ b : Bool, if m = p (i a b + i a b) then diffCount ((a : ZMod q)+a) x y else 0) +
      2*(if m = 0 then 1 else 0) := by
  dsimp only
  let p := (ZMod.castHom h3 (ZMod 3)).toAddMonoidHom
  let D := Finset.Icc 1 ((q-1)/2)
  let m := p (x+y)
  let i (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
  let t := 2*(if m = 0 then 1 else 0)
  have htag (a : ℕ) (b : Bool) : p (i a b) = midpointTag (p (a : ZMod q)) b :=
    regularStarMidpoint_tag h3 (a : ZMod q) b
  have hAdd (a : ℕ) : (∑ b : Bool,
         ((if m = p (i a b + i a b + a) then diffCount (a : ZMod q) x y else 0) +
         (if m = p (i a b + i a b - a) then diffCount (a : ZMod q) x y else 0))) =
      (residueWeight m (p (a : ZMod q)) + t) * diffCount (a : ZMod q) x y := by
    have hminus (b : Bool) : p (i a b + i a b - a) =
        midpointTag (p (a : ZMod q)) b + midpointTag (p (a : ZMod q)) b - p (a : ZMod q) := by
      exact (p.map_sub _ _).trans (congrArg (fun z : ZMod 3 => z - p (a : ZMod q))
        ((p.map_add _ _).trans (congrArg₂ (· + ·) (htag a b) (htag a b))))
    simp only [hminus, p.map_add, htag]
    rw [← regularStar_tags m (p (a : ZMod q)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp [add_mul, two_mul]
  have hDrop (a : ℕ) : (∑ b : Bool,
      if m = p (i a b + i a b) then diffCount ((a : ZMod q)+a) x y else 0) =
      residueWeight m (p (a : ZMod q)) * diffCount ((a : ZMod q)+a) x y := by
    simp only [p.map_add, htag]
    rw [← regularStar_removedTags m (p (a : ZMod q)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  change (∑ a ∈ D, ∑ b : Bool,
      ((if m = p (i a b + i a b + a) then diffCount (a : ZMod q) x y else 0) +
       (if m = p (i a b + i a b - a) then diffCount (a : ZMod q) x y else 0))) =
    (∑ a ∈ D, ∑ b : Bool, if m = p (i a b + i a b) then diffCount ((a : ZMod q)+a) x y else 0) + t
  simp only [hAdd, hDrop, add_mul, Finset.sum_add_distrib]
  have hf (a : ℕ) : residueWeight m (p (a : ZMod q)) * diffCount (a : ZMod q) x y =
      residueWeight m (p (y-x)) * diffCount (a : ZMod q) x y := residueWeight_factor p m false
  have hg (a : ℕ) : residueWeight m (p (a : ZMod q)) * diffCount ((a : ZMod q)+a) x y =
      residueWeight m (p (y-x)) * diffCount ((a : ZMod q)+a) x y := residueWeight_factor p m true
  simp only [hf,hg]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ : (∑ a ∈ D, diffCount (a : ZMod q) x y) = 1 := sum_diffCount_odd hodd hxy
  have h₂ : (∑ a ∈ D, diffCount ((a : ZMod q)+a) x y) = 1 := sum_diffCount_doubled hodd hxy
  rw [h₁,h₂]
  simp only [mul_one]

end SarvateZhang
