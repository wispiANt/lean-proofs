module

public import Fusible.EndpointCases
public import Fusible.EndpointCover

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

private theorem endpoint_successor_word (j : ℕ) (w : List ℕ)
    (low : (2049/1024:ℚ) ≤ ((j:ℚ)-1)/2048)
    (high : ((j:ℚ)-1)/2048 < (33/16:ℚ))
    (digits : Theorem6.Digits (4::w))
    (word : Theorem6.Point 1 (4::w) = 2*((j:ℚ)-1)/2048-17/8)
    (wt : (if (4::w).length = 1 then 2*Theorem6.endBit (4::w)+2
        else Theorem6.endBit (4::w)+4+2-(4::w).length) = 9) :
    IsSucc ((j:ℚ)/2048) := by
  let p : ℚ := ((j:ℚ)-1)/2048
  change (2049/1024:ℚ) ≤ p at low
  change p < (33/16:ℚ) at high
  have gp : EnxLimit.Grid p 11 := ⟨(j:ℤ)-1,by norm_num [p]⟩
  have fp := coarse_above_two_succ low gp
  have iv : InIv 1 (S 1) p 0 := by
    apply iv_of R2.one_fus <;> rw [R2.gapOf_one] <;> norm_num <;> linarith [low, high]
  have qref : Theorem6.Point 1 (4::w) = ref p 1 0 := by
    unfold ref partner S
    rw [R2.gapOf_one]
    dsimp [p]
    norm_num
    linarith
  have info := (good_first_band ⟨p,fp⟩ (by dsimp [p] at *; linarith) 1 (S 1) 0 iv)
  change IsFusible (ref p 1 0) ∧ hmax p = hmax (ref p 1 0)+1 at info
  rw [← qref] at info
  have price := (Theorem6.level_one_height digits).2.2 info.1
  rw [wt] at price
  have hp : hmax p = 10 := by rw [info.2, price]
  refine ⟨p,fp,?_⟩
  unfold gapOf
  rw [hp]
  norm_num [p]
  ring

/-- The four omitted numerators are successor roofs. Their immediate
predecessors have height 10, determined by the first-band identity. -/
theorem endpoint_index_successors :
    IsSucc (4101/2048:ℚ) ∧ IsSucc (4105/2048:ℚ) ∧
      IsSucc (4113/2048:ℚ) ∧ IsSucc (4129/2048:ℚ) := by
  refine ⟨endpoint_successor_word 4101 [5,6,7,8] ?_ ?_ ?_ ?_ ?_,
    endpoint_successor_word 4105 [5,6,7] ?_ ?_ ?_ ?_ ?_,
    endpoint_successor_word 4113 [5,6] ?_ ?_ ?_ ?_ ?_,
    endpoint_successor_word 4129 [5] ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [Theorem6.Digits, Theorem6.Ordered, List.pairwise_cons,
    Theorem6.Point, Theorem6.value, Theorem6.endBit, bit]

/-- A finite checker for the sorted 11-grid rectangles. The four successor
roofs are excluded because their open cells are empty. -/
def EndpointIndexedChecks : Prop :=
  ∀ j : ℕ, 4101 ≤ j → j ≤ 5122 →
    j ≠ 4101 → j ≠ 4105 → j ≠ 4113 → j ≠ 4129 →
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048)

/-- Every rectangle needed at the endpoint has a numerator in the finite
checker domain. -/
theorem endpoint_rectangle_index {A B : ℚ} (r : EndpointRectangle A B) :
    ∃ j : ℕ, 4101 ≤ j ∧ j ≤ 5122 ∧
      j ≠ 4101 ∧ j ≠ 4105 ∧ j ≠ 4113 ∧ j ≠ 4129 ∧
      A=(j:ℚ)/2048 ∧ B=(10245-(j:ℚ))/2048 := by
  obtain ⟨⟨m,hm⟩,_,lo,ord,_,sum,limA,_⟩ := r
  change (1025/512:ℚ) < A at lo
  norm_num at hm
  have low : (4100:ℤ) < m := by
    exact_mod_cast (show (4100:ℚ)<(m:ℚ) by linarith)
  have high : 2*m ≤ 10245 := by
    exact_mod_cast (show 2*(m:ℚ)≤10245 by linarith)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  have aj : A=(j:ℚ)/2048 := by simpa only [Int.cast_natCast] using hm
  have bj : B=(10245-(j:ℚ))/2048 := by linarith
  have hp := endpoint_index_successors
  refine ⟨j,by omega,by omega,?_,?_,?_,?_,aj,bj⟩
  · rintro rfl; exact limA.2.2 (aj.symm ▸ hp.1)
  · rintro rfl; exact limA.2.2 (aj.symm ▸ hp.2.1)
  · rintro rfl; exact limA.2.2 (aj.symm ▸ hp.2.2.1)
  · rintro rfl; exact limA.2.2 (aj.symm ▸ hp.2.2.2)

theorem endpoint_height_of_indexed_checks (checks : EndpointIndexedChecks) :
    hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1 := by
  apply endpoint_height_iff.mpr
  intro A B F G r split _ al au bl bu
  obtain ⟨j,lo,hi,e1,e2,e3,e4,aj,bj⟩ := endpoint_rectangle_index r
  rw [aj] at al au
  rw [bj] at bl bu
  exact checks j lo hi e1 e2 e3 e4 F G split al au bl bu

/-- The checker pays the reference for the successor of the first endpoint,
so the next instance of catalog membership follows. -/
theorem endpoint_successor_membership_of_indexed_checks (checks : EndpointIndexedChecks) :
    IsFusible (partner (2049/1024) (S (2049/1024)) (S (3073/1024)) 0) := by
  apply first_successor_iff_no_pair.mpr
  intro pair
  have bound := first_frontier_pair.mp pair
  have exactHeight := endpoint_height_of_indexed_checks checks
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_index_successors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_height_of_indexed_checks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_successor_membership_of_indexed_checks
