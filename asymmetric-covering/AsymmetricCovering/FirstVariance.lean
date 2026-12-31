module
public import AsymmetricCovering.FirstOverlap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Point degrees in Ye Lemma 7, summed over the live event. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (z : Space I K)
    (p : Space I K → Bool → ℝ) (hp : ∀ y, ∑ u, p y u = 1)
    (hn : ∀ y u, 0 ≤ p y u) (q : ℝ) (hq : ∀ y, p y false = q)
    (ρ : ℝ)

def weight (m : Space I K → Bool) :=
  if absent (singles F z) m then ρ * mass p m else 0

def indicator (m : Space I K → Bool) (w : K) :=
  if absent (allTests F z w) m then (1:ℝ) else 0

omit [DecidableEq A] [Fintype K] [DecidableEq I] [Field K] in
theorem absent_union (m : Space I K → Bool) (S T : Finset (Space I K)) :
    absent (S ∪ T) m ↔ absent S m ∧ absent T m := by
  simp only [absent,forall_mem_union]

omit [DecidableEq A] in
theorem weight_sum : (∑ m, weight F z p ρ m) = ρ * prob p (absent (singles F z)) := by
  simp only [prob,mul_sum,weight,mul_ite,mul_zero]

omit [DecidableEq A] in
theorem weight_mul (m : Space I K → Bool) (w : K) :
    weight F z p ρ m * indicator F z m w =
      ρ * (if absent (allTests F z w) m then mass p m else 0) := by
  by_cases h : absent (allTests F z w) m
  · simp [indicator,weight,h,((absent_union _ _ _).mp h).1]
  · simp [indicator,h]

include hp hn hq in
theorem point_variance (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset K) (hs : ∀ w ∈ S, regular F z w) :
    ∑ m, weight F z p ρ m * ((∑ w ∈ S, indicator F z m w) - S.card * q ^ pairs F)^2 ≤
      S.card := by
  let X := fun m w => indicator F z m w - q ^ pairs F
  have h₀ : 0 ≤ q := by rw [← hq z]; exact hn _ _
  have h₁ : q ≤ 1 := by
    have h := hp z
    simp [hq] at h
    linarith [hn z true]
  have hq' := pow_le_one₀ h₀ h₁ (n := pairs F)
  have hpos : 0 ≤ q ^ pairs F := pow_nonneg h₀ _
  have hw (m) : 0 ≤ weight F z p ρ m := by
    unfold weight
    split
    · exact mul_nonneg hr.1 (prod_nonneg fun b _ => hn _ _)
    · exact le_rfl
  have hw' : (∑ m, weight F z p ρ m) ≤ 1 := by
    rw [weight_sum,absent_law p hp q hq]
    exact (mul_le_of_le_one_left (pow_nonneg h₀ _) hr.2).trans (pow_le_one₀ h₀ h₁)
  have hx (m w) (_ : w ∈ S) : |X m w| ≤ 1 := by
    rw [abs_le]
    unfold X indicator
    split <;> constructor <;> linarith
  have hm (w) (hw : w ∈ S) : (∑ m, weight F z p ρ m * indicator F z m w) =
      (∑ m, weight F z p ρ m) * q ^ pairs F := by
    simp_rw [weight_mul]
    rw [← mul_sum,weight_sum]
    exact point_probability F p hp q hq (hs w hw) ρ
  have h := overlap_variance _ hw hw' S X hx (fun i => {i}) 1
    (fun _ _ => by simp) (by
      intro w hw v hv hn
      refine centered_pair _ _ _ _ _ (hm w hw) (hm v hv) ?_
      have hne : w ≠ v := by simpa [eq_comm] using hn
      rw [weight_sum,← point_pair F p hp q hq (hs w hw) (hs v hv) hne ρ,prob,mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [← mul_assoc,weight_mul,absent_union]
      by_cases h : absent (allTests F z w) m <;>
        by_cases h' : absent (allTests F z v) m <;> simp [indicator,h,h'])
  simpa [X,sum_sub_distrib] using h

end
end AsymmetricCovering.Geometry.First
