module

public import FixedProof.ResidualDefectAverage
public import FixedProof.ModifiedMass
public import FixedProof.ModifiedTest
public import FixedProof.Greedy.Point
public import FixedProof.Scores.SizeE

@[expose] public section

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

set_option maxHeartbeats 1300000 in
/-- The exact mass hypothesis of Lemma 44 for the score-clipped test.
The only losses from the original block comparison are the original
upper-tail mass and the removed-family mass on the entire slice. -/
theorem score_clip_mass_bound {r n m t u d K L : ℕ} {h η D : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L) (hB : (r - 1) * L ≤ K) (hL : K + L ≤ d)
    {c : Fin n → ℝ} (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1) :
    let f := Test.scoreClip r m d K L D c F cut.shifted cross
    let removed := fun X : Finset (Fin n) =>
      if X ∈ F ∧ ¬ f.acc (((X ∩ inside n m).card : ℤ) - K) X then (1 : ℝ) else 0
    (- (upper m d K F L) - Locate.E d removed) ≤
      ∑ j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), weight n d m (rank K j) *
        (avg n m (fun σ => if j ≤ f.cut σ then 1 else 0) - if j ≤ 0 then 1 else 0) := by
  intro f removed
  let J := Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)
  let orig (j : ℤ) (σ : Equiv.Perm (Fin n)) := chain m d σ (rank K j) ∈ F
  let modif (j : ℤ) (σ : Equiv.Perm (Fin n)) := f.acc j (chain m d σ (rank K j))
  have ec (j : ℤ) (hj : j ∈ J) :
      avg n m (fun σ => if orig j σ then (1 : ℝ) else 0) =
        avg n m (fun σ => if j ≤ cutoff r m d K L F σ then 1 else 0) := by
    rw [Last.Sc.avg_cut cut L hj, acc_avg]
    rfl
  have em (j : ℤ) (hj : j ∈ J) :
      avg n m (fun σ => if modif j σ then (1 : ℝ) else 0) =
        avg n m (fun σ => if j ≤ f.cut σ then 1 else 0) := by
    exact avg_congr fun σ hσ => by simp only [modif, f.le_cut frame hσ (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2]
  have eR (j : ℤ) (hj : j ∈ J) :
      avg n m (fun σ => if orig j σ ∧ ¬ modif j σ then (1 : ℝ) else 0) =
        avg n m (fun σ => removed (chain m d σ (rank K j))) := by
    have lo := (mem_Ioc.mp hj).1
    have hi := (mem_Ioc.mp hj).2
    have hk : (rank K j : ℤ) = K + j := by unfold rank; omega
    have hm := frame.hm
    have room := frame.hK
    have hr := frame.hr
    have lb : L ≤ (r - 1) * L := by
      simpa using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
    have leftRoom : (r - 1) * L ≤ K := hB
    have kM : rank K j ≤ m := by
      have rK : K + K ≤ r * K := by
        simpa [two_mul] using Nat.mul_le_mul_right K (show 2 ≤ r by omega)
      omega
    have kd : rank K j ≤ d := by omega
    have hdm := cut.hdm
    have slice := start_mem_slice (d := d) cut.mn kM kd (by omega : d - rank K j ≤ n - m)
    refine avg_congr fun σ hσ => ?_
    obtain ⟨_, H⟩ := mem_slice.mp (smul_slice hσ slice)
    change ((σ • start n m d (rank K j) ∩ inside n m).card) = rank K j at H
    have off : (((chain m d σ (rank K j) ∩ inside n m).card : ℕ) : ℤ) - K = j := by
      rw [chain_eq, H, hk]
      ring
    dsimp only [removed]
    rw [off]
  have original := Last.Sc.clip_mass cut hB
  have removedBound := weight_sum_clip_le_slice cut.hdm hB hL removed
    (fun X => by dsimp [removed]; split_ifs <;> norm_num)
  have er : (∑ j ∈ J, weight n d m (rank K j) *
        avg n m (fun σ => if orig j σ ∧ ¬ modif j σ then (1 : ℝ) else 0)) ≤ Locate.E d removed := by
    exact (sum_congr rfl fun j hj => by rw [eR j hj]).le.trans removedBound
  have original' : -(upper m d K F L) ≤ ∑ j ∈ J, weight n d m (rank K j) *
      (avg n m (fun σ => if orig j σ then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) :=
    original.trans_eq (sum_congr rfl fun j hj => by rw [ec j hj])
  have result := modified_layer_mass J (fun j => weight n d m (rank K j))
    (fun j => if j ≤ 0 then 1 else 0) orig modif
    (fun j _ => weight_nonneg _ _ _ _) original' er
  exact result.trans_eq (sum_congr rfl fun j hj => by rw [em j hj])

end Last
