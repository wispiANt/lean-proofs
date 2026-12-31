module
public import AsymmetricCovering.Regular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section

variable {I K : Type} [Field K]


/-- It suffices to take the rows in an intermediate field. -/
structure Tower (F I K : Type) [Field F] [Field I] [Field K] where
  inc : F →+* I
  up : I →+* K
  ζ : K
  outside : ∀ i, ζ ≠ up i
  two : ∀ x : I, x+x = 0

namespace Tower
variable {F : Type} [Field F] [Field I] (T : Tower F I K)
abbrev Dir (F I : Type) [Field F] := I × Fˣ

def scale (δ : Fˣ) := T.inc (δ : F)
def slope (a : Dir F I) := T.up a.1 + T.ζ*T.up (T.scale a.2)

theorem scale_ne (δ : Fˣ) : T.scale δ ≠ 0 := by simp [scale]

theorem slope_inj : Function.Injective T.slope := by
  rintro ⟨i,δ⟩ ⟨j,γ⟩ he
  change T.up i + T.ζ*T.up (T.scale δ) = T.up j + T.ζ*T.up (T.scale γ) at he
  by_cases h : T.scale δ = T.scale γ
  · have hδ : δ = γ := Units.ext (T.inc.injective h)
    subst γ
    exact Prod.ext (T.up.injective (add_right_cancel he)) rfl
  · exfalso
    apply T.outside ((j-i) / (T.scale δ - T.scale γ))
    rw [map_div₀,map_sub,map_sub,eq_div_iff (sub_ne_zero.mpr (T.up.injective.ne h))]
    linear_combination he

def frame : Frame I (Dir F I) K := ⟨Prod.fst,T.slope,T.slope_inj⟩

def mate (κ : I) (a : Dir F I) : Dir F I := (a.1 + κ / T.scale a.2, a.2)

theorem mate_mate (κ : I) (a : Dir F I) : T.mate κ (T.mate κ a) = a := by
  simp [mate,add_assoc,T.two]

theorem mate_row {κ : I} (hκ : κ ≠ 0) (a : Dir F I) :
    T.frame.row a ≠ T.frame.row (T.mate κ a) := by
  simp [frame,mate,div_ne_zero hκ (T.scale_ne _)]

theorem slope_diff (κ : I) (a : Dir F I) :
    T.frame.slope (T.mate κ a) - T.frame.slope a = T.up κ / T.up (T.scale a.2) := by
  simp [frame,mate,slope,map_div₀]

variable [Fintype I] {κ : I} {z : Space I K} {w : K}
def testBlock (κ : I) (z : Space I K) (w : K) (a : Dir F I) : I × K :=
  ((T.mate κ a).1, (w - height T.frame a z)/T.up κ)

theorem owner (hκ : κ ≠ 0) (z : Space I K) (w : K) (a : Dir F I) :
    (T.testBlock κ z w a).2 =
       offset T.frame a (T.mate κ a) z w / T.up (T.scale a.2) := by
  have hd : T.up (T.scale a.2) ≠ 0 := by simp [T.scale_ne]
  have hu : T.up κ ≠ 0 := by simp [hκ]
  simp only [testBlock,offset,T.slope_diff]
  field_simp

theorem test_injective (hκ : κ ≠ 0) (hz : first z ≠ 0) (w : K) :
    Function.Injective (T.testBlock κ z w) := by
  intro a b he
  have hu : T.up κ ≠ 0 := by simp [hκ]
  apply height_unique T.frame hz
  have h := congrArg Prod.snd he
  simp only [testBlock,div_left_inj₀ hu,sub_right_inj] at h
  exact h

theorem test_target (hκ : κ ≠ 0) (z : Space I K) (a : Dir F I) :
    Function.Injective (fun w => T.testBlock κ z w a) := by
  intro w u he
  have hu : T.up κ ≠ 0 := by simp [hκ]
  have h := congrArg Prod.snd he
  simp only [testBlock,div_left_inj₀ hu,sub_left_inj] at h
  exact h

variable [DecidableEq I]
theorem test_line (hκ : κ ≠ 0) (z : Space I K) (w : K)
    {a g : Dir F I} (hga : g ≠ a) :
    Function.Injective (fun x => T.testBlock κ (z + ray T.frame a x) w g) := by
  intro x y he
  have hu : T.up κ ≠ 0 := by simp [hκ]
  have h := congrArg Prod.snd he
  simp only [testBlock,div_left_inj₀ hu,sub_right_inj] at h
  exact height_inj T.frame hga z h

def testMark (κ : I) (z : Space I K) (w : K) (a : Dir F I) :=
  mark T.frame a (T.mate κ a) z w

theorem equal_tests (hκ : κ ≠ 0) (hr : regular T.frame z w) (a b : Dir F I) :
    T.testMark κ z w a = T.testMark κ z w b ↔ a = b ∨ a = T.mate κ b := by
  constructor
  · intro he
    exact (mark_unique T.frame (T.mate_row hκ a) (T.mate_row hκ b) hr he).imp And.left And.left
  rintro (rfl|rfl)
  · rfl
  · rw [testMark,testMark,T.mate_mate]
    exact mark_symm T.frame (fun he => T.mate_row hκ b (congrArg T.frame.row he.symm)) _ _

end Tower
end
end AsymmetricCovering.Geometry
