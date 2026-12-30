module
public import SignBounds.Strict
public import SignBounds.TailConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

private theorem flip_mass (B : Mat n) (i : Fin n) :
    ∑ x ∈ wins B, pos B (flip i x) =
    ∑ x ∈ wins B, pos B x * (if flip i x ∈ wins B then (1:ℝ) else 0) := by
  have h : ∑ x ∈ wins B, pos B (flip i x) =
      ∑ x, (if x ∈ wins B then pos B (flip i x) else 0) := by
    rw [← sum_filter]
    simp
  rw [h, sum_subset (subset_univ (wins B))
    (show ∀ x ∈ univ, x ∉ wins B → pos B x *
      (if flip i x ∈ wins B then (1:ℝ) else 0) = 0 by
      intro x _ hx; rw [lose_zero B x hx,zero_mul])]
  apply Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i))
  intro x
  simp [flip_twice,mul_ite]

private theorem weighted_losses (B : Mat n) :
    let S := ∑ x ∈ wins B, pos B x
    let L := fun i => S - ∑ x ∈ wins B, pos B (flip i x)
    (∀ i, 0 ≤ L i) ∧ ∑ i, L i ≤ 4*S := by
  intro S L
  have h (x) (hx : x ∈ wins B) :
      ∑ i, (pos B x - pos B (flip i x)) ≤ 4*pos B x := by
    have he : ∑ i, (centered B x - centered B (flip i x)) = 4*centered B x := by
      have he := eigen B x
      simp only [lap,diff, div_eq_mul_inv, ← sum_mul] at he
      linarith
    rw [show pos B x = centered B x from max_eq_left (win_mem.mp hx).le, ← he]
    exact sum_le_sum fun i _ => sub_le_sub_left (le_max_left _ _) _
  constructor
  · intro i
    unfold L S
    rw [flip_mass]
    apply sub_nonneg.mpr
    apply sum_le_sum
    intro x _
    split
    · rw [mul_one]
    · rw [mul_zero]
      exact le_max_right _ _
  · unfold L S
    simp_rw [← sum_sub_distrib]
    rw [sum_comm, mul_sum]
    exact sum_le_sum h

theorem weighted_lower (B : Mat n) (H : Finset (Fin n)) (j : Fin n)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : H.card = 4)
    (hl : ∀ i ∈ H, a j ≤ a i) (hu : ∀ i ∉ H, a i ≤ a j)
    (p m : ℝ) (hp : p = (wins B).card / (Fintype.card (Cube n) : ℝ))
    (hm : m = Tail.avg (pos B)) (hm0 : 0 < m) :
    let F := fun x => pos B x*p/m
    let Y := fun x => ∑ i, min (a i) (a j) * (if flip i x ∈ wins B then (1:ℝ) else 0)
    (wins B).card*(∑ i ∈ Hᶜ, a i) ≤ ∑ x ∈ wins B, F x*Y x := by
  intro F Y
  let w := fun i => min (a i) (a j)
  let S := ∑ x ∈ wins B, pos B x
  let L := fun i => S - ∑ x ∈ wins B, pos B (flip i x)
  let s := ∑ i ∈ Hᶜ, a i
  have hw : ∑ i, w i = s+4*a j := by
    rw [← sum_add_sum_compl H w]
    have h1 : ∑ i ∈ H, w i = 4*a j := by
      rw [sum_congr rfl (g := fun _ => a j)
        (fun i hi => min_eq_right (hl i hi)),sum_const,hc,nsmul_eq_mul]
      norm_num
    have h2 : ∑ i ∈ Hᶜ, w i = s :=
      sum_congr rfl fun i hi => min_eq_left (hu i (mem_compl.mp hi))
    rw [h1,h2,add_comm]
  obtain ⟨hn,ht⟩ := weighted_losses B
  have hh : ∑ i, w i * L i ≤ a j * (4*S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (ha j))
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hn i)
  have hsum : ∑ x ∈ wins B, pos B x * Y x =
      (s+4*a j)*S - ∑ i, w i * L i := by
    rw [← hw, sum_mul, ← sum_sub_distrib]
    unfold Y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold L
    rw [flip_mass, mul_sub, sub_sub_cancel, mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have hmn : S * (p/m) = (wins B).card := by
    have he : S = ∑ x, pos B x :=
      sum_subset (subset_univ _) (fun x _ hx => lose_zero B x hx)
    have hn : (0:ℝ) < Fintype.card (Cube n) := by positivity
    unfold Tail.avg at hm
    rw [← he, eq_div_iff hn.ne'] at hm
    rw [hp, ← hm]
    field_simp
  have he : ∑ x ∈ wins B, F x * Y x =
      (∑ x ∈ wins B, pos B x * Y x) * (p/m) := by
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by unfold F; ring
  have hpp : 0 ≤ p/m := by rw [hp]; positivity
  have hlow : S*s ≤ ∑ x ∈ wins B, pos B x * Y x := by rw [hsum]; linarith only [hh]
  rw [he, ← hmn]
  change S*(p/m)*s ≤ _
  rw [mul_right_comm S]
  exact mul_le_mul_of_nonneg_right hlow hpp

end QuadraticSigns
