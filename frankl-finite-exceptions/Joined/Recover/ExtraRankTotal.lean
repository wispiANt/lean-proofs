module

public import Joined.Recover.ExtraRankCount

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1200000 in
/-- Sum the three ranges of extra rows used in §10(4), including a single
uniform error from the change of rank. -/
theorem extra_rank_total (I : Finset ℕ) (f : ℕ → ℝ)
    {v B s h W p E : ℝ} (hv : 0 < v) (hv' : 5*v ≤ 1)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hh : 0 ≤ h) (hW : 0 ≤ W) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hJ : ∀ j ∈ I, 0 < j ∧ v*j ≤ s)
    (hBase : ∀ j ∈ I, f j ≤ W*Real.exp (3*v*j))
    (hNear : ∀ j ∈ I, h < v*j → v*j ≤ B →
      f j ≤ W*Real.exp (3*v*j)*(p+E))
    (hFar : ∀ j ∈ I, B < v*j →
      f j ≤ W*Real.exp (3*v*j)*(Real.exp (1-8*v*j)+E)) :
    ∑ j ∈ I, f j ≤ W/v*(Real.exp (3*B)*(h+B*p)+Real.exp (1-5*B)+
      s*E*Real.exp (3*s)) := by
  classical
  let L := I.filter (fun j : ℕ => v*j ≤ B)
  let R := I.filter (fun j : ℕ => B < v*j)
  let g (j : ℕ) := f j-W*Real.exp (3*v*j)*E
  have hN := positive_rank_near_count L g hv hB hh hW hp
    (fun j hj => ⟨(hJ j (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩)
    (fun j hj => by
      dsimp [g]
      have h := hBase j (mem_filter.mp hj).1
      have hp : 0 ≤ W*Real.exp (3*v*j)*E := by positivity
      linarith only [h,hp])
    (fun j hj hu => by
      dsimp [g]
      have h := hNear j (mem_filter.mp hj).1 hu (mem_filter.mp hj).2
      nlinarith only [h])
  have hR := positive_rank_far_sum R g hv hW (fun j hj => ((mem_filter.mp hj).2).le)
    (fun j hj => by
      dsimp [g]
      have h := hFar j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      refine (sub_le_iff_le_add.mpr (h.trans_eq ?_))
      rw [show 1-5*v*(j : ℝ)=3*v*j+(1-8*v*j) by ring,Real.exp_add]
      ring)
  have hDen := width_exp_denominator (show 0 ≤ 5*v by positivity) hv'
  have hR' : ∑ j ∈ R, g j ≤ W/v*Real.exp (1-5*B) := by
    refine hR.trans ?_
    rw [show W/v*Real.exp (1-5*B)=W*Real.exp (1-5*B)/v by ring]
    exact div_le_div_of_nonneg_left (by positivity) hv (by
      change (5*v)/2 ≤ 1-Real.exp (- (5*v)) at hDen
      rw [show (-5 : ℝ)*v= -(5*v) by ring]
      linarith only [hDen,hv])
  have hI : (I.card : ℝ) ≤ s/v := by
    let n := ⌊s/v⌋₊
    have hsub : I ⊆ Icc 1 n := by
      intro j hj
      have hh := hJ j hj
      refine mem_Icc.mpr ⟨hh.1,?_⟩
      exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hv).mpr (by simpa only [mul_comm] using hh.2))
    have h := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hBi : (∑ j ∈ L, g j)+(∑ j ∈ R, g j) = ∑ j ∈ I, g j := by
    simpa only [L,R,not_le] using
      (sum_filter_add_sum_filter_not (s := I) (p := fun j : ℕ => v*j ≤ B) (f := g))
  have hErr : ∑ j ∈ I, W*Real.exp (3*v*j)*E ≤ (s/v)*(W*Real.exp (3*s)*E) := by
    have h := sum_le_sum (s := I) (fun j hj =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [(hJ j hj).2] : 3*v*j ≤ 3*s)) hW) hE)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hI (by positivity))
  calc
    _ = (∑ j ∈ I, g j)+∑ j ∈ I, W*Real.exp (3*v*j)*E := by
      unfold g
      rw [sum_sub_distrib,sub_add_cancel]
    _ ≤ _ := by
      rw [← hBi]
      exact (add_le_add (add_le_add hN hR') hErr).trans_eq (by ring)

end Window.Recover
