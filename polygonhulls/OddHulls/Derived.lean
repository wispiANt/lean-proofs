module

public import OddHulls.Interface

/-! Relations between targets: `contact_types` implies `contact`, and `corners_exist` with `labels`
implies `walk`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls
open Real MeasureTheory Relation
open Chains (ang rad)
open EvenHulls (det dot gapAtom gapCross)


theorem contactSame_le {k : ℕ} (hk : 0 < k) (ho : Odd k) (z : ℤ) (w : Point) :
    contactSame k z w ≤ contactNorm k w := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ciSup_le fun j => ?_
  have h4 : (0 : ℤ) < 4 * k := by omega
  set J : ℤ := 2 * (z + 1 + 2 * (j.val : ℤ)) + k with hJ
  have e0 := Int.emod_nonneg J h4.ne'
  have e1 := Int.emod_lt_of_pos J h4
  have e2 := Int.emod_add_mul_ediv J (4 * k)
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le e0
  have hi4 : i < 4 * k := by omega
  have hodd : i % 2 = 1 := by
    obtain ⟨l, hl⟩ := ho
    have : J % 2 = 1 := by omega
    have h2 : (4 * (k : ℤ) * (J / (4 * k))) % 2 = 0 := by
      rw [show 4 * (k : ℤ) * (J / (4 * k)) = 2 * (2 * k * (J / (4 * k))) by ring]; omega
    omega
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hang : (i : ℝ) * (ang k / 2) = ((z + 1 + 2 * (j.val : ℤ) : ℤ) : ℝ) * ang k + π / 2 -
      ((J / (4 * k) : ℤ) : ℝ) * (2 * π) := by
    have : (i : ℝ) = 2 * ((z + 1 + 2 * (j.val : ℤ) : ℤ) : ℝ) + k - 4 * k * ((J / (4 * k) : ℤ) : ℝ) := by
      have h3 : (i : ℤ) = 2 * (z + 1 + 2 * (j.val : ℤ)) + k - 4 * k * (J / (4 * k)) := by omega
      exact_mod_cast h3
    rw [this, ang]; field_simp; ring
  have key : 2 * rad k * det (unit (((z + 1 + 2 * (j.val : ℤ) : ℤ) : ℝ) * ang k)) w =
      (if i % 2 = 1 then 2 * rad k else contactOne k) * dot w (unit (i * (ang k / 2))) := by
    rw [ite_eq_left hodd, hang]
    simp only [unit, det, dot, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, cos_add_pi_div_two, sin_add_pi_div_two]
    ring
  rw [key]
  exact le_ciSup (f := fun l : Fin (4 * k) =>
    (if l.val % 2 = 1 then 2 * rad k else contactOne k) * dot w (unit (l.val * (ang k / 2))))
    (Set.finite_range _).bddAbove ⟨i, hi4⟩

theorem contact_of_types (H : Target.contact_types) : Target.contact := by
  intro k n P σ M x p hk ho hA hC
  refine (H k n P σ M x p hk ho hA hC).trans ?_
  unfold phi
  rw [add_assoc]
  gcongr with g _
  split_ifs
  · exact contactSame_le (by omega) ho _ _
  · exact le_rfl

theorem walk_of_labels (H : Target.corners_exist) (H' : Target.labels) : Target.walk := by
  intro k m P σ u v h hk ho hA hT
  obtain ⟨M, x, p, hC⟩ := H k (m + 1) P σ hk ho (by omega) hA
  exact ⟨M, x, p, H' k m P σ u v h M x p hk ho hA hT hC⟩

end OddHulls
