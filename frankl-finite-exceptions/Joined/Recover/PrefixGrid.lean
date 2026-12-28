module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Recover

/-- Left endpoints of consecutive grid intervals, together with the
final endpoint. The step must be positive when the grid is used. -/
def prefixGrid (a b g : ℕ) : Finset ℕ :=
  insert b ((range ((b-a)/g+1)).image (fun j => a+j*g))

theorem prefixGrid_card (a b g : ℕ) : (prefixGrid a b g).card ≤ (b-a)/g+2 := by
  unfold prefixGrid
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans_eq (card_range _)) 1)

theorem prefixGrid_subset_Icc {a b g : ℕ} (hab : a ≤ b) :
    prefixGrid a b g ⊆ Icc a b := by
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact mem_Icc.mpr ⟨hab,le_rfl⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have h := mem_range.mp hk
  have hm := (Nat.mul_le_mul_right g (show k ≤ (b-a)/g by omega)).trans
    (Nat.div_mul_le_self (b-a) g)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

/-- Every prefix in the interval is within one step of the grid point
immediately to its left. -/
theorem prefixGrid_cover {a b g v : ℕ} (hg : 0 < g) (ha : a ≤ v) (hb : v ≤ b) :
    ∃ u ∈ prefixGrid a b g, u ≤ v ∧ v-u ≤ min g (b-u) := by
  let j := (v-a)/g
  let u := a+j*g
  have hj : j ≤ (b-a)/g := Nat.div_le_div_right (Nat.sub_le_sub_right hb a)
  have hjv : j*g ≤ v-a := Nat.div_mul_le_self _ _
  have huv : u ≤ v := by dsimp [u]; omega
  refine ⟨u,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega : j < (b-a)/g+1))),
    huv,le_min ?_ (Nat.sub_le_sub_right hb _)⟩
  have h : v-a < (j+1)*g := by
    simpa only [j,Nat.mul_comm] using Nat.lt_mul_div_succ (v-a) hg
  dsimp [u]
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

end Window.Recover
