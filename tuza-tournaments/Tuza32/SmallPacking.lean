module

public import Tuza32.Small

@[expose] public section

/-! Packing bounds at orders 4–9. The four triangle families are those of the
paper's `small.py`; their block sizes and pairwise intersections are checked by Lean. -/

open Finset

namespace Tuza32

theorem P4 : NuLB 4 1 := nuLB_four

theorem P5 : NuLB 5 2 := nuLB_five

/-- Use Theorem A with every block in `Tri`. A mean strictly above `g - 1`
forces an integral packing size of at least `g`. -/
private theorem triangle_packing_lb {n g : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset (Fin n)) (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hTri : ∀ i, (B i).card = 3)
    (hE : (g : ℚ) - 1 < (Fintype.card ι : ℚ) * tMin n / (n.choose 3 : ℚ)) :
    NuLB n g := by
  intro adj hT
  obtain ⟨_, P, hP, _, hcard⟩ := theoremA hT B hB univ (fun i _ => hTri i)
    (fun _ => 0) (fun i hi => (hi (mem_univ i)).elim)
  simp only [compl_univ, sum_empty, zero_add, card_univ] at hcard
  have hmean := Int.ceil_le.mp hcard
  have hmono : (Fintype.card ι : ℚ) * tMin n / (n.choose 3 : ℚ) ≤
      (Fintype.card ι : ℚ) * ttCount adj / (n.choose 3 : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ttCount_ge_tMin hT) (by positivity))
      (by positivity)
  refine ⟨P, hP, ?_⟩
  by_contra h
  have hshort : P.card + 1 ≤ g := by omega
  have hshortQ : (P.card : ℚ) + 1 ≤ (g : ℚ) := by exact_mod_cast hshort
  push_cast at hmean
  linarith

/-- Four edge-disjoint triangles in `K₆` give a mean of at least `12/5`. -/
theorem P6 : NuLB 6 3 := by
  refine triangle_packing_lb (ι := Fin 4) ![{0,1,2}, {0,3,4}, {1,3,5}, {2,4,5}]
    (by decide +kernel) (by decide +kernel) ?_
  rw [tMin_even (by decide : Even 6)]
  norm_num [Fintype.card_fin, Nat.choose]

/-- The Steiner triple system on seven points gives a mean of at least `21/5`. -/
theorem P7 : NuLB 7 5 := by
  refine triangle_packing_lb (ι := Fin 7)
    ![{0,1,3}, {1,2,4}, {2,3,5}, {3,4,6}, {4,5,0}, {5,6,1}, {6,0,2}]
    (by decide +kernel) (by decide +kernel) ?_
  rw [tMin_odd (by decide : Odd 7)]
  norm_num [Fintype.card_fin, Nat.choose]

/-- Eight edge-disjoint triangles in `K₈` give a mean of at least `36/7`. -/
theorem P8 : NuLB 8 6 := by
  refine triangle_packing_lb (ι := Fin 8)
    ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,7}, {2,4,6}, {2,5,7}, {3,6,7}]
    (by decide +kernel) (by decide +kernel) ?_
  rw [tMin_even (by decide : Even 8)]
  norm_num [Fintype.card_fin, Nat.choose]

/-- The Steiner triple system on nine points gives a mean of at least `54/7`. -/
theorem P9 : NuLB 9 8 := by
  refine triangle_packing_lb (ι := Fin 12)
    ![{0,1,2}, {3,4,5}, {6,7,8}, {0,3,6}, {1,4,7}, {2,5,8},
      {0,4,8}, {1,5,6}, {2,3,7}, {0,5,7}, {1,3,8}, {2,4,6}]
    (by decide +kernel) (by decide +kernel) ?_
  rw [tMin_odd (by decide : Odd 9)]
  norm_num [Fintype.card_fin, Nat.choose]


end Tuza32
