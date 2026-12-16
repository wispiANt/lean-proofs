module

public import EK.CapCount

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Cap
open Counting EK.Finite

variable {k : ℕ} {F : Family k}

/-- The complement of any member of size k-2 already accounts for this many
missing (k+1)-sets as a fraction of the full layer. -/
theorem obstruction (hk : 4 ≤ k) (hf : NoFour F)
    {X : Finset (Point k)} (hx : X ∈ F) (cx : X.card = k-2) :
    ((3*k+3).choose (k+1) : ℝ)/(3*((4*k+1).choose (k+1) : ℝ)) ≤
      density (univ \ F) (k+1) := by
  have h := Operator.missing_third (by omega) hf
    (mem_powersetCard.mpr ⟨subset_univ _,cx⟩) hx
  have hu : (univ \ X).card = 3*k+3 := by
    rw [card_sdiff_of_subset (subset_univ _), cx, card_univ, Fintype.card_fin]
    omega
  unfold avg ind layer at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, hu] at h
  have hp : (0:ℝ) < (3*k+3).choose (k+1) := by
    exact_mod_cast Nat.choose_pos (show k+1 ≤ 3*k+3 by omega)
  rw [le_div_iff₀ hp] at h
  have sub : (powersetCard (k+1) (univ \ X)).filter (· ∈ univ \ F) ⊆
      (univ \ F).filter (fun A => A.card = k+1) := by
    intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2,(mem_powersetCard.mp (mem_filter.mp ha).1).2⟩
  have c := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
  rw [← div_div, density]
  exact div_le_div_of_nonneg_right (by linarith only [h,c]) (by positivity)

theorem small_empty (hk : 4 ≤ k) (hz : k ≤ 8) (hf : NoFour F)
    (hb : density (univ \ F) (k+1) ≤ (cap k 3 : ℝ)) :
    F.filter (fun A => A.card = k-2) = ∅ := by
  have h := Rat.cast_lt (K:=ℝ) |>.mpr (small_choose k hk hz)
  push_cast at h
  apply eq_empty_iff_forall_notMem.mpr
  intro X hx
  obtain ⟨ha,cx⟩ := mem_filter.mp hx
  exact (not_lt_of_ge ((obstruction hk hf ha cx).trans hb)) h

/-- The mixed estimate applies after the initial b cap. For k ≤ 8 even one
member at rank k-2 would violate the initial cap. -/
theorem height_bound (hk : 4 ≤ k) (hf : NoFour F)
    (hb : density (univ \ F) (k+1) ≤ (cap k 3 : ℝ)) :
    density F (k-2) ≤ (height k : ℝ) * density (univ \ F) (k+1) := by
  by_cases hz : k ≤ 8
  · simp [height,hz,density,small_empty hk hz hf hb]
  have h := Rat.cast_lt (K:=ℝ) |>.mpr (cap_checks hk).2.2.2.1
  push_cast at h
  have t := (Operator.noFour_density hk hf (density_avg F (k-2)).symm
    (density_avg (univ \ F) (k+1)).symm).1 (hb.trans h.le)
  unfold height
  rw [ite_eq_right hz]
  push_cast
  exact t

theorem initial (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) (big : target k ≤ F.card) :
    density (univ \ F) (k+1) ≤ (cap k 3 : ℝ) ∧ density F (k-1) < ((k:ℝ)-1)/(4*k+1) := by
  apply bounds hk hf hu (cap_checks hk).1
  apply budget hk hu big (by norm_num)
  simpa using density_low (by omega : 3 ≤ k) hf

/-- The improved size inequality and caps of the finite and large-rank routes. -/
theorem improved (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) (big : target k ≤ F.card) :
    Budget F (height k) ∧ density (univ \ F) (k+1) ≤ (cap k (height k) : ℝ) ∧
    density (univ \ F) (k+1) ≤ (bmax k : ℝ) ∧
    density F (k-1) < ((k:ℝ)-1)/(4*k+1) := by
  have hh : 0 ≤ height k := by unfold height; split <;> norm_num
  have hi := budget hk hu big hh (height_bound hk hf (initial hk hf hu big).1)
  obtain ⟨b,c⟩ := bounds hk hf hu (beta_height hk) hi
  exact ⟨hi,b,b.trans (Rat.cast_le.mpr (cap_checks hk).2.2.2.2),c⟩

end EK.Cap
