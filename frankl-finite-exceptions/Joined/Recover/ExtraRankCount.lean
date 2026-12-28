module

public import Joined.Recover.TiltedRankSum

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1100000 in
/-- The near positive ranks split at a small threshold. Below it only
the number of ranks matters, and above it the small probability matters. -/
theorem positive_rank_near_count (I : Finset ℕ) (f : ℕ → ℝ)
    {v B h W p : ℝ} (hv : 0 < v) (hB : 0 ≤ B) (hh : 0 ≤ h) (hW : 0 ≤ W) (hp : 0 ≤ p)
    (hJ : ∀ j ∈ I, 0 < j ∧ v*j ≤ B)
    (hBase : ∀ j ∈ I, f j ≤ W*Real.exp (3*v*j))
    (hHigh : ∀ j ∈ I, h < v*j → f j ≤ W*Real.exp (3*v*j)*p) :
    ∑ j ∈ I, f j ≤ (W/v)*Real.exp (3*B)*(h+B*p) := by
  classical
  let Ilow := I.filter (fun j : ℕ => v*j ≤ h)
  let Ihi := I.filter (fun j : ℕ => h < v*j)
  have hCard (R : Finset ℕ) (z : ℝ) (hz : 0 ≤ z)
      (hR : ∀ j ∈ R, 0 < j ∧ v*j ≤ z) : (R.card : ℝ) ≤ z/v := by
    let g := ⌊z/v⌋₊
    have hsub : R ⊆ Icc 1 g := by
      intro j hj
      obtain ⟨hP,hj⟩ := hR j hj
      have h : (j : ℝ) ≤ z/v := (le_div_iff₀ hv).mpr (by simpa only [mul_comm] using hj)
      exact mem_Icc.mpr ⟨hP,(Nat.le_floor_iff (by positivity)).mpr h⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hlo := hCard Ilow h hh (fun _ hj => ⟨(hJ _ (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩)
  have hhi := hCard Ihi B hB (fun _ hj => hJ _ (mem_filter.mp hj).1)
  have hE (j : ℕ) (hj : j ∈ I) : Real.exp (3*v*j) ≤ Real.exp (3*B) :=
    Real.exp_le_exp.mpr (by nlinarith only [(hJ j hj).2])
  have hl : ∑ j ∈ Ilow, f j ≤ h/v*(W*Real.exp (3*B)) := by
    have h := sum_le_sum (s := Ilow) (fun j hj =>
      (hBase j (mem_filter.mp hj).1).trans (mul_le_mul_of_nonneg_left (hE j (mem_filter.mp hj).1) hW))
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hlo (by positivity))
  have hR : ∑ j ∈ Ihi, f j ≤ B/v*(W*Real.exp (3*B)*p) := by
    have h := sum_le_sum (s := Ihi) (fun j hj =>
      (hHigh j (mem_filter.mp hj).1 (mem_filter.mp hj).2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE j (mem_filter.mp hj).1) hW) hp))
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hhi (by positivity))
  have he : (∑ j ∈ Ilow, f j)+(∑ j ∈ Ihi, f j) = ∑ j ∈ I, f j := by
    simpa only [Ilow,Ihi,not_le] using
      (sum_filter_add_sum_filter_not (s := I) (p := fun j : ℕ => v*j ≤ h) (f := f))
  rw [← he]
  exact (add_le_add hl hR).trans_eq (by ring)

set_option maxHeartbeats 950000 in
/-- A geometric bound for the far positive ranks after shifting them
to negative offsets. -/
theorem positive_rank_far_sum (I : Finset ℕ) (f : ℕ → ℝ) {v B W : ℝ}
    (hv : 0 < v) (hW : 0 ≤ W)
    (hJ : ∀ j ∈ I, B ≤ v*j)
    (hBound : ∀ j ∈ I, f j ≤ W*Real.exp (1-5*v*j)) :
    ∑ j ∈ I, f j ≤ W*Real.exp (1-5*B)/(1-Real.exp (-5*v)) := by
  classical
  let g (j : ℕ) : ℤ := -(j : ℤ)
  have hI : Set.InjOn g I := by intro i _ j _ h; dsimp [g] at h; omega
  have hSum := exponential_rank_sum (I.image g) (L := 5*v) (x := -B/v)
    (by positivity) (fun j hj => by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      dsimp [g]
      push_cast
      rw [neg_div]
      exact neg_le_neg ((div_le_iff₀ hv).mpr (by simpa only [mul_comm] using hJ k hk)))
  rw [sum_image hI] at hSum
  have h := sum_le_sum (s := I) hBound
  refine h.trans ?_
  calc
    _ = W*Real.exp 1*(∑ j ∈ I, Real.exp ((5*v)*(g j : ℝ))) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show 1-5*v*(j : ℝ)=1+(5*v)*(g j : ℝ) by unfold g; push_cast; ring,
        Real.exp_add,mul_assoc]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by
      have he : 5*v*(-B/v)=-(5*B) := by field_simp [hv.ne']
      have he' : Real.exp (1-5*B)=Real.exp 1*Real.exp (-(5*B)) := by
        rw [show 1-5*B=1+ -(5*B) by ring,Real.exp_add]
      rw [he,he']
      ring)

end Window.Recover
