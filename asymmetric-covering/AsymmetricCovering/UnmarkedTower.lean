module
public import AsymmetricCovering.UnmarkedMatching
public import AsymmetricCovering.BoardMatching
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096

/-! Specialize the first assignment to the field tower and project the common seed. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]

def base (s : Draw F I K U) : First.Draw I K := (s.1,s.2.1)

omit [Field I] [Field K] in
theorem project_first (p : Space I K → Bool → ℝ)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (l : Bool → ℝ) (f : First.Draw I K → ℝ) :
    (∑ s, world p t l s * f (base s)) = ∑ s, First.law p l s * f s := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  simp only [world,base,First.law,← sum_mul,← mul_sum,normalized t ht,mul_one]

omit [Fintype K] in
theorem row_number (T : Tower F I K) (a : Dir F I) :
    (First.others T.frame a).card + Fintype.card Fˣ = Fintype.card (Dir F I) := by
  rw [First.others_tower]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective (fun u : Fˣ => ((0:I),u))
    (fun _ _ h => congrArg Prod.snd h))

def b₀ (F I : Type) [Field F] [Fintype I] [Fintype Fˣ] :=
  Fintype.card (Dir F I) * (Fintype.card (Dir F I) - Fintype.card Fˣ) / 2

omit [Fintype K] in
theorem pair_number (T : Tower F I K) : First.pairs T.frame = b₀ F I := by
  rw [First.pairs,First.ordered_card T.frame (First.others_tower T)]
  rfl

theorem length_le (I K : Type) [DecidableEq I] [Fintype I] [Nonempty I] [Field K] [Fintype K] :
    Fintype.card K ≤ Fintype.card (First.Pt I K) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact Fintype.card_le_of_injective (fun x : K => (i,fun _ : I => (x,x)))
    (fun _ _ h => congrArg (fun t => (t.2 i).1) h)

theorem rounded (n M b : ℕ) (u v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : |(n:ℝ) - u*M| ≤ 1) :
    |n * v^b - (u * v^b) * M| ≤ 1 := by
  rw [show (n:ℝ)*v^b-u*v^b*M = (n-u*M)*v^b by ring,abs_mul,abs_of_nonneg (pow_nonneg hv.1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)).trans h

theorem unreserved_matching (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype I] [Fintype Fˣ] (q ρ ξ : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Ioc (0:ℝ) 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold : ℝ,
    ∀ (K U : Type) [Field K] [Fintype K] [Fintype U]
      (T : Tower F I K) (W : Finset K)
      (p : Space I K → Bool → ℝ) (_ : ∀ b, ∑ u, p b u = 1)
      (t : I × K → Set (Fˣ × U) → ℝ) (_ : ∀ b, ∑ u, t b u = 1)
      (l : Bool → ℝ) (_ : ∑ u, l u = 1)
      (_ : ∀ b u, 0 ≤ p b u) (_ : ∀ u, 0 ≤ l u)
      (_ : ∀ b, p b false = q) (_ : l false = ρ),
      |W.card - (ρ * q ^ (Fintype.card Fˣ - 1)) * Fintype.card K| ≤ 1 →
      threshold ≤ Fintype.card K →
      (∑ z, world p t l z * First.missed T.frame W s (base z)) ≤ ξ*Fintype.card (First.Pt I K) := by
  let r := Fintype.card (Dir F I)
  let c := ρ * q ^ (b₀ F I + Fintype.card Fˣ - 1)
  have hc : 0 < c := mul_pos hρ.1 (pow_pos hq.1 _)
  have hc' : c ≤ 1 :=
    (mul_le_of_le_one_right hρ.1.le (pow_le_one₀ hq.1.le hq.2)).trans hρ.2
  obtain ⟨s,hs,D,h⟩ := First.system_matching I (Dir F I) (0,1) c ξ hc hc' hξ
  refine ⟨s,hs,max D (2*r),?_⟩
  intro K U _ _ _ T W p hp t ht l hl hn hn' hq' hρ' hw hd
  rw [project_first p t ht l (First.missed T.frame W s)]
  have hm : (Fintype.card K:ℝ) ≤ Fintype.card (First.Pt I K) :=
    Nat.cast_le.mpr (length_le I K)
  refine h K T.frame W p hp l hl hn hn' q hq' (Fintype.card Fˣ) T.row_number ?_ ?_
    Fintype.card_pos ((le_trans (le_max_right _ _) hd).trans hm)
    (le_trans (le_max_left _ _) hd)
    (hm.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  · rw [T.pair_number]
    have he : c = ρ * q ^ (Fintype.card Fˣ - 1) * q ^ b₀ F I := by
      unfold c
      rw [mul_assoc,← pow_add]
      have hh := Fintype.card_pos (α := Fˣ)
      congr 2
      omega
    rw [he]
    exact rounded _ _ _ _ _ ⟨hq.1.le,hq.2⟩ hw
  · rw [hρ',T.pair_number]

end
end AsymmetricCovering.Geometry.Tower
