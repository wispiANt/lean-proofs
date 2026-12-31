module
public import AsymmetricCovering.JointBlocksCube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The remaining frozen-table estimate may be stated without any
reference to the binary input cube or to the construction of the coins. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Recode Prefix Labeling Thin
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096

variable {F I K : Type} [Field F] [Field I] [Field K]
  [DecidableEq I] [DecidableEq K] [DecidableEq F]
  [Fintype I] [Fintype K] [Fintype F] [Fintype Fˣ]
variable (T : Tower F I K)

def FrozenBound (U : Type) [AddCommGroup U] [DecidableEq U] [Fintype U]
    (H : ℕ) (β τ err C : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] (m : Z → ℝ)
    (P : Z → Finset ((I × K) × Move F U)) (B : Z → Exclusions F I K U)
    (t : I × K → Set (Move F U) → ℝ),
    (∀ z, 0 ≤ m z) → (∑ z, m z = 1) →
    (∀ z a, a ∈ P z → a.2 ∉ B z a.1) →
    (∑ z, m z * ((P z).card : ℝ) = Fintype.card (I × K) * (Fintype.card (Move F U):ℝ) * τ) →
    (∀ b s, 0 ≤ t b s) → (∀ b, ∑ s, t b s = 1) →
    (∀ b a, (∑ s, if a ∈ s then t b s else 0) = β) →
    (∀ Y : Exclusions F I K U → ℝ, ∑ z, m z * Y (B z) = ∑ E, Cells.mass t E * Y E) →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ)
      (Φ : Ω → State I K U → Exclusions F I K U → Fin H)
      (query : Ω → State I K U → Finset (I × K)),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r = 1) ∧
      (∀ r X E E', (∀ b ∈ query r X, E b = E' b) → Φ r X E = Φ r X E') ∧
      (τ-err)*(Fintype.card (I × K) * (Fintype.card (Move F U):ℝ)) * Fintype.card (State I K U) ≤
        ∑ r, p r * ∑ z, m z * ∑ X, (((P z).image (T.frozen (Φ r) X (B z))).card : ℝ) ∧
      (∑ r, p r * ∑ X, ((query r X).card : ℝ)) ≤ C * Fintype.card (State I K U)

variable {U : Type} [AddCommGroup U] [DecidableEq U] [Fintype U]
    {n Q L H : ℕ} (e : Fin Q ≃ F) (g : Fin L ≃ U)

include e g in
theorem frozen_to_cube {β τ err C : ℝ} (ht : 0 < τ) (hb : 0 ≤ β) (hu : τ ≤ 1-β)
    (hf : T.FrozenBound U H β τ err C)
    (h : Attains Q n L (τ * (Q-1:ℝ) * L)) :
    Attains Q (Fintype.card (I × K)*n) H
      ((τ - (err + C / Fintype.card (I × K))) * (Fintype.card (I × K) * (Q-1:ℝ) * L)) := by
  have hQ : 1 ≤ Q := by
    rw [← Fintype.card_fin Q,Fintype.card_congr e]
    exact Fintype.card_pos
  have hτ : τ * (((Q-1)*L:ℕ):ℝ) ≤ τ * (Q-1:ℝ) * L := by
    rw [Nat.cast_mul,Nat.cast_sub hQ,Nat.cast_one,mul_assoc]
  obtain ⟨f,hf',hd,_⟩ := law_of_attains e g h ht.le hb (by linarith) hτ
  let Z := I × K → Block n F U
  let m := fun _ : I × K => blockWeight (F := F) (U := U) f τ β
  let V := fun _ : I × K => active e g f
  have law (b : I × K) : Law (V b) (m b) τ β := hf'
  obtain ⟨t,h1,h2,h3,h4⟩ := product_table law
  have hn (z : Z) : 0 ≤ Cells.mass m z := prod_nonneg fun b _ => hf'.nonneg (z b)
  have hdis (z : Z) (a : (I × K) × Move F U) (ha : a ∈ thinPermits e g f z) :
      a.2 ∉ thinTable e g f z a.1 :=
    Set.disjoint_left.mp (tables_disjoint e g f (z a.1)) (mem_filter.mp ha).2
  obtain ⟨Ω,_,p,Φ,query,hp,hs,hΦ,hc,hq⟩ := hf Z (Cells.mass m)
    (thinPermits e g f) (thinTable e g f) t hn (product_total law) hdis (product_count law)
      h1 h2 h3 h4
  have hx := T.extract_joint e g f τ β Φ query p hp hs hd hΦ
    ((τ-err)*(Fintype.card (I × K) * (Fintype.card (Move F U):ℝ))) C hc hq
  rw [move_count e g,Nat.cast_mul,Nat.cast_sub hQ,Nat.cast_one] at hx
  have hv : (Fintype.card (I × K):ℝ) ≠ 0 := by positivity
  convert hx using 1
  field_simp
  ring

end
end AsymmetricCovering.Geometry.Tower
