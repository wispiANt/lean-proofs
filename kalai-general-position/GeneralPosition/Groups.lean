module

public import GeneralPosition.LargeLow
public import GeneralPosition.Transfer

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Two
noncomputable section
variable {d r k : ℕ} (f : Failure d r k) {K A : ℕ} {J : Finset (Fin r)}

def sevens := univ.filter fun j => f.rank j = 7

-- A bound for the designated endpoints, after the reserved names are removed.
def Group (J : Finset (Fin r)) (A : ℕ) :=
  ∀ I ⊆ J, ∀ D ⊆ f.pool, 400000*D.card ≤ 98*transverse f.X f.x →
    3000*12+transverse f.X f.x < 3000*I.card →
    ∀ L, f.Lists I (f.ground I \ D) L → ∀ i ∈ I, Edge f.X f.x (L i) (f.support i) →
      A*(I.card-12) ≤ (f.support i ∩ f.strict I (f.ground I \ D)).card

theorem group_sum (hg : f.Group J A) (hr : ∀ i ∈ J, 7 ≤ f.rank i)
    (hc : ∑ i ∈ J, (f.rank i+1) ≤ transverse f.X f.x+1)
    (hm : 400000*K ≤ 14*transverse f.X f.x) (P : Finset (Fin r))
    (hp : ∀ i ∈ P, f.rank i ≤ 6) (D : Finset (Point d)) (hd : D ⊆ f.pool)
    (hD : D.card ≤ 7*K) :
    (A:ℝ)*(max 0 ((J.card:ℝ)-slack (transverse f.X f.x) K))^2 ≤
      ∑ j ∈ J, ((f.joint P D j).card:ℝ) := by
  obtain ⟨I,hi,hsize,L,hl,he⟩ := f.retain J hc D
  have ht : (J.card:ℝ) ≤ (I.card:ℝ)+7*K :=
    by exact_mod_cast hsize.trans (Nat.add_le_add_left hD I.card)
  by_cases hs : 3000*12+transverse f.X f.x < 3000*I.card
  · have hy := hg I hi D hd (by omega) hs L hl
    have hs' : 12 ≤ I.card := by omega
    have hle : max 0 ((J.card:ℝ)-slack (transverse f.X f.x) K) ≤ ↑(I.card-12) := by
      apply max_le (by positivity)
      rw [Nat.cast_sub hs']
      unfold slack
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (transverse f.X f.x)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hle 2)
      (Nat.cast_nonneg _)).trans
    have hh : (I.card-12)*(A*(I.card-12)) ≤ ∑ j ∈ J, (f.joint P D j).card := by
      apply (Nat.mul_le_mul_right _ (Nat.sub_le I.card 12)).trans
      rw [← smul_eq_mul,← sum_const]
      refine (sum_le_sum (s := I) (g := fun j => (f.joint P D j).card) ?_).trans
        (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => Nat.zero_le _))
      intro j hj
      exact (hy j hj (he j hj)).trans (card_le_card
        (f.transfer I hd P hp (fun l h => hr l (hi h)) j))
    rw [sq,← mul_assoc,mul_comm _ (↑(I.card-12):ℝ)]
    exact_mod_cast hh
  have hs' : 3000*(I.card:ℝ) ≤ 3000*12+transverse f.X f.x := by
    exact_mod_cast le_of_not_gt hs
  rw [max_eq_left (by unfold slack;linarith : (J.card:ℝ)-slack (transverse f.X f.x) K ≤ 0)]
  simp
  positivity

theorem groups (hd : 400000 ≤ transverse f.X f.x)
    (hc : 2999*transverse f.X f.x ≤ 1000*∑ j, f.rank j)
    (hp : 1000*f.tail 7 ≤ 236*transverse f.X f.x)
    (h7 : 16*f.countAt 7 ≤ 16*12+transverse f.X f.x)
    (h8 : 24*(f.above 8).card ≤ 24*12+transverse f.X f.x)
    (g7 : f.Group f.sevens 16) (g8 : f.Group (f.above 8) 24) : False := by
  apply f.low_finish hd hc hp h7 h8
  intro K hk hm P D hd' _ hP hD
  have hJ (j) (hj : j ∈ f.sevens) : f.rank j = 7 := (mem_filter.mp hj).2
  have hH (j) (hj : j ∈ f.above 8) : 8 ≤ f.rank j := (mem_filter.mp hj).2
  have hcis : ∑ i ∈ f.sevens, (f.rank i+1) ≤ transverse f.X f.x+1 := by
    rw [sum_congr rfl (g := fun _ => 8) (fun i hi => by rw [hJ i hi]),
      sum_const,smul_eq_mul]
    change f.countAt 7*8 ≤ _
    omega
  have hcih := f.cost_bound (f.above 8) 7
  have hu := f.group_sum g7 (fun j h => (hJ j h).ge) hcis hm P hP D hd' hD
  have hv := f.group_sum g8 (fun j h => (show 7 ≤ 8 by decide).trans (hH j h))
    (by omega) hm P hP D hd' hD
  have he : f.above 7 = f.sevens ∪ f.above 8 := by ext; simp [above,sevens]; omega
  have hj : Disjoint f.sevens (f.above 8) := disjoint_left.mpr fun j h h' =>
    (Nat.not_succ_le_self 7) ((hH j h').trans (hJ j h).le)
  rw [he,sum_union hj]
  norm_num at hu hv
  exact add_le_add hu hv

end
end Cascade.Failure
