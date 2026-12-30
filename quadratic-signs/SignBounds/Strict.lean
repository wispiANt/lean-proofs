module
public import SignBounds.Projection
public import SignBounds.Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

def pos (B : Mat n) (x : Cube n) := max (centered B x) 0
def wins (B : Mat n) := univ.filter (fun x => 0 < centered B x)
theorem win_mem {B : Mat n} {x : Cube n} : x ∈ wins B ↔ 0 < centered B x := by
  simp [wins]
theorem win_prob (B : Mat n) :
    prob (fun x => centered B x > 0) = (wins B).card / (Fintype.card (Cube n) : ℝ) := by
  unfold prob wins
  rw [sum_boole]
theorem lose_zero (B : Mat n) (x : Cube n) (hx : x ∉ wins B) : pos B x = 0 :=
  max_eq_right (le_of_not_gt (mt win_mem.mpr hx))

theorem wins_nonempty (B : Mat n) (hn : ∃ x, centered B x ≠ 0) :
    (wins B).Nonempty := by
  by_contra h
  have hh (x : Cube n) : centered B x ≤ 0 :=
    le_of_not_gt fun hx => h ⟨x,win_mem.mpr hx⟩
  obtain ⟨x,hx⟩ := hn
  exact hx ((sum_eq_zero_iff_of_nonpos (fun y _ => hh y)).mp (mean_zero B) x (mem_univ _))

theorem pos_anti (B : Mat n) (x : Cube n) : pos B (anti x) = pos B x := by
  have h (i) : sign (anti x i) = -sign (x i) := by
    unfold anti; cases x i <;> simp [sign]
  simp [pos, centered, form, h]

theorem cauchy_support (f : Cube n → ℝ) (A : Finset (Cube n)) (ha : A.Nonempty)
    (hz : ∀ x, x ∉ A → f x = 0) :
    (∑ x, f x)^2 ≤ A.card * mass f ∧
    ((∑ x, f x)^2 = A.card * mass f → ∀ x ∈ A, ∀ y ∈ A, f x = f y) := by
  let m := ∑ x, f x
  let a : ℝ := A.card
  have h₁ : ∑ x ∈ A, f x = m := sum_subset (subset_univ A) (fun x _ => hz x)
  have h₂ : ∑ x ∈ A, f x ^ 2 = mass f :=
    sum_subset (subset_univ A) (fun x _ hx => by simp [hz x hx])
  have hp : 0 < a := by unfold a; exact_mod_cast card_pos.mpr ha
  have h : ∑ x ∈ A, (a*f x-m)^2 = a*(a*mass f-m^2) := by
    simp_rw [sub_sq, mul_pow, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, h₁, h₂, sum_const, nsmul_eq_mul]
    change _ + a * _ = _
    ring
  have hnn : 0 ≤ ∑ x ∈ A, (a*f x-m)^2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h ▸ hnn) hp)
  · intro he
    change m^2 = a*mass f at he
    rw [he, sub_self, mul_zero] at h
    have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
    intro x hx y hy
    exact mul_left_cancel₀ hp.ne' ((sub_eq_zero.mp (sq_eq_zero_iff.mp (ht x hx))).trans
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (ht y hy))).symm)

theorem project_wins (box : LinearBox n) (B : Mat n)
    (h : 8*(wins B).card ≤ Fintype.card (Cube n)) (i : Fin n)
    (a : Fin n → ℝ) (ha : ∀ x, lowPart (diff i (pos B)) x = sign (x i) * lin a x) :
    mass (lowPart (diff i (pos B))) ≤ 3/4 * mass (diff i (pos B)) ∧
    (mass (lowPart (diff i (pos B))) = 3/4 * mass (diff i (pos B)) →
      (∀ x ∈ edges (wins B) i, lowPart (diff i (pos B)) x = 3/4 * diff i (pos B) x) ∧
      (3/4 * (∑ x, lin a x ^ 2) ≤ ∑ x ∈ edges (wins B) i, lin a x ^ 2)) := by
  apply project_bound box _ _ _ _ _ _ ha
  · have := edges_card (wins B) i
    omega
  · intro x hx
    simp only [mem_edges, not_or] at hx
    simp [diff,lose_zero B x hx.1,lose_zero B _ hx.2]

theorem raw_gap (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) :
    4 * (mass f * (Fintype.card (Cube n) : ℝ) - (∑ x, f x)^2) ≤
      ((∑ i, mass (diff i f)) + ∑ i, mass (lowPart (diff i f))) *
        Fintype.card (Cube n) := by
  have h := spectral_gap f hf
  simp only [div_eq_mul_inv, ← sum_mul] at h
  simp only [← div_eq_mul_inv] at h
  have hn : (0:ℝ) < Fintype.card (Cube n) := by positivity
  field_simp at h
  unfold mass
  linarith

theorem strict_small (box : LinearBox n) (B : Mat n) (hn : ∃ x, centered B x ≠ 0)
    (hs : 8*(wins B).card ≤ Fintype.card (Cube n)) :
    8*(wins B).card = Fintype.card (Cube n) ∧
    (∀ x ∈ wins B, ∀ y ∈ wins B, pos B x = pos B y) ∧
    (∑ i, mass (diff i (pos B))) = 2 * mass (pos B) ∧
    (∀ i, mass (lowPart (diff i (pos B))) = 3/4 * mass (diff i (pos B))) ∧
    0 < mass (pos B) := by
  let f := pos B
  let N := (Fintype.card (Cube n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hm : 0 < mass f := by
    obtain ⟨x,hx⟩ := wins_nonempty B hn
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨x,mem_univ _,pow_pos ((win_mem.mp hx).trans_le (le_max_left _ _)) 2⟩
  have hp (i : Fin n) (_ : i ∈ univ) :
      mass (lowPart (diff i f)) ≤ 3/4 * mass (diff i f) := by
    obtain ⟨a,_,ha⟩ := low_linear f i
    exact (project_wins box B hs i a ha).1
  have hsum := sum_le_sum hp
  rw [← mul_sum] at hsum
  have hu : (∑ i, mass (diff i f)) ≤ 2 * mass f := energy_upper B
  have hlow := raw_gap f (pos_anti B)
  have hc := cauchy_support f (wins B) (wins_nonempty B hn) (lose_zero B)
  have hle : 8 * ((wins B).card : ℝ) ≤ N := by unfold N; exact_mod_cast hs
  have hrev : N * mass f ≤ 8 * ((∑ x, f x)^2) := by
    unfold N
    linarith only [hlow, mul_le_mul_of_nonneg_right hu hN.le, mul_le_mul_of_nonneg_right hsum hN.le]
  have he : 8 * ((wins B).card : ℝ) = N := by
    apply le_antisymm hle
    apply le_of_mul_le_mul_right _ hm
    linarith only [hrev,hc.1]
  have hc' : (∑ x, f x)^2 = (wins B).card * mass f := by
    rw [← he] at hrev
    linarith only [hrev,hc.1]
  have hgap : 7/2 * mass f ≤ (∑ i, mass (diff i f)) +
      ∑ i, mass (lowPart (diff i f)) := by
    apply le_of_mul_le_mul_right _ hN
    change 4 * (mass f * N - _) ≤ _ * N at hlow
    rw [hc', ← he] at hlow
    rw [← he]
    linarith only [hlow]
  refine ⟨?_, hc.2 hc', by linarith only [hgap,hu,hsum], ?_, hm⟩
  · unfold N at he; exact_mod_cast he
  · intro i
    apply (sum_eq_sum_iff_of_le hp).mp _ i (mem_univ _)
    rw [← mul_sum]
    linarith only [hgap,hu,hsum]
end QuadraticSigns
