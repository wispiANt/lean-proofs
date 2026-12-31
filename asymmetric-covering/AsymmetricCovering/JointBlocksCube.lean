module
public import AsymmetricCovering.JointBlocksSeed
public import AsymmetricCovering.ShiftAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reindex the frozen-score estimate to obtain an actual directed cube labeling. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Recode Prefix Labeling Thin
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096

variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
  [DecidableEq I] [DecidableEq K] [DecidableEq F] [DecidableEq U]
  [Fintype I] [Fintype K] [Fintype F] [Fintype Fˣ] [Fintype U] [Fintype Ω]
variable {n Q L H : ℕ} (T : Tower F I K) (e : Fin Q ≃ F) (g : Fin L ≃ U)
  (f : Word n → Fin Q × Fin L) (τ β : ℝ)
  (Φ : Ω → State I K U → Exclusions F I K U → Fin H)
  (query : Ω → State I K U → Finset (I × K))

def thinTable (z : I × K → Block n F U) : Exclusions F I K U :=
  fun b => forbid (active e g f) (z b)

def thinPermits (z : I × K → Block n F U) :=
  permits (fun _ => active e g f) z

def thinScore (r : Ω) (z : I × K → Block n F U) : ℝ :=
  ∑ X : State I K U, (((thinPermits e g f z).image
    (T.frozen (Φ r) X (thinTable e g f z))).card : ℝ)

theorem extract_joint (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (hd : ∀ w : Data F U, 0 ≤ dataWeight f τ β w)
    (hΦ : ∀ z X E E', (∀ b ∈ query z X, E b = E' b) → Φ z X E = Φ z X E')
    (d C : ℝ)
    (hc : d * Fintype.card (State I K U) ≤
      ∑ r, p r * ∑ z, blockMass f τ β z * T.thinScore e g f Φ r z)
    (hq : (∑ r, p r * ∑ X, ((query r X).card:ℝ)) ≤ C * Fintype.card (State I K U)) :
    Attains Q (Fintype.card (I × K)*n) H (d - Fintype.card (Move F U) * C) := by
  let W := Ω × (I × K → Data F U)
  let s : W → I × K → Seed F U := fun w b => (w.2 b).1
  let B : W → I × K → Word n → Set (Move F U) :=
    fun w b x => forbid (active e g f) (atWord (w.2 b) x)
  let P : W → Blocks (I × K) n → Finset ((I × K) × Move F U) :=
    fun w x => thinPermits e g f (sampleAt w.2 x)
  let m : (I × K → Data F U) → ℝ := dataMass f τ β
  have hm : ∑ w, m w = 1 := dataMass_total f τ β
  have hn : ∀ w, 0 ≤ m w := dataMass_nonneg f τ β hd
  refine T.extract_cube e g f s B (fun w => Φ w.1) P (fun w => query w.1)
    (independent p m) (independent_nonneg _ _ hp hn) (independent_total _ _ hs hm) ?_
    (fun w => hΦ w.1) d C ?_ ?_
  · intro w x a ha
    exact (mem_filter.mp ha).2.1
  · have he := independent_regroup p f τ β (T.thinScore e g f Φ)
    apply le_trans _ he.symm.le
    rw [mul_comm d,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · exact (independent_first p m hm
      (fun r => ∑ X, ((query r X).card:ℝ))).le.trans hq

end
end AsymmetricCovering.Geometry.Tower
