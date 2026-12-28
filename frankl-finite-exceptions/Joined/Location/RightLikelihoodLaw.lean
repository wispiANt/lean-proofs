module

public import Joined.Location.EndSlope
public import Joined.Location.NaturalRankLaw
public import Joined.Location.RightEndTest
public import Joined.Location.RightSurplusRank

@[expose] public section

namespace Window.Location

open Finset

/-- The feasible-rank right-end likelihood, written using the count
of available zeros in the expanded suffix. -/
theorem right_end_likelihood_zero_count (L B d i k : ℕ) (hd : d ≤ L)
    (hkB : k ≤ B) :
    _root_.Location.rightEndLikelihood L B d i k =
      (((B+i).choose i:ℝ)*(L.choose d:ℝ)) /
        (((B+i-k).choose i:ℝ)*((L+i).choose d:ℝ)) := by
  have hk : (0:ℝ) < B.choose k := by exact_mod_cast Nat.choose_pos hkB
  have hi : (0:ℝ) < (B+i-k).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ B+i-k)
  have hL : (0:ℝ) < (L+i).choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ L+i)
  have he := congrArg (fun n : ℕ => (n:ℝ)) (_root_.Location.end_choose_zeros (B+i) k i)
  rw [Nat.add_sub_cancel] at he
  push_cast at he
  unfold _root_.Location.rightEndLikelihood
  field_simp
  linear_combination (L.choose d:ℝ)*he

/-- Divide the feasible-rank comparison by the total population to
obtain precisely the reweighted contribution on the old slice. -/
theorem right_end_feasible_contribution {L d i b a : ℕ}
    (hd : d ≤ L) (hb : b ≤ L) (ha : a ≤ d) (hQ : d-a ≤ L-b)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    _root_.Location.rightEndLikelihood L (L-b) d i (d-a) *
      (∑ X ∈ (slice L d).filter (fun X => prefixCount b X = a), f X)/(L.choose d:ℝ) ≤
      (∑ Y ∈ (slice (L+i) d).filter (fun Y => prefixCount b Y = a),
        rightmostDeletion hd (Nat.le_add_right L i) f Y)/((L+i).choose d:ℝ) := by
  rw [right_end_likelihood_zero_count L (L-b) d i (d-a) hd hQ]
  have he : L+i-b = L-b+i := by omega
  have hu : i ≤ L+i-b-(d-a) := by omega
  have h := right_end_feasible_rank_ge hd hb hu f hf
  rw [he] at h
  change (↑((L-b+i).choose i):ℝ) * _ ≤ _ at h
  have hM : (0:ℝ) < L.choose d := by exact_mod_cast Nat.choose_pos hd
  have hM' : (0:ℝ) < (L+i).choose d := by exact_mod_cast Nat.choose_pos (hd.trans (Nat.le_add_right _ _))
  have hC : (0:ℝ) < (L-b+i-(d-a)).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ L-b+i-(d-a))
  field_simp
  exact h

/-- The feasible-rank mass reweighting is exact, even for zero atoms. -/
theorem right_end_feasible_mass {L d i b a : ℕ}
    (hd : d ≤ L) (hb : b ≤ L) (hQ : d-a ≤ L-b) :
    _root_.Location.rightEndLikelihood L (L-b) d i (d-a) * naturalRankWeight L d b a =
      naturalRankWeight (L+i) d b a := by
  have he : L+i-b = L-b+i := by omega
  have hu : i ≤ L+i-b-(d-a) := by omega
  have h := restricted_deletion_feasible_rank (d := d) (Nat.le_add_right L i) b a hb
    (by rwa [show L+i-L = i by omega]) (fun _ => 1)
  simp only [show L+i-L = i by omega,he] at h
  have hOne (Y : Row (L+i)) (hY : Y ∈ naturalRank (L+i) d b a) :
      restrictedDeletion ((initialSegment (L+i) b)ᶜ) (fun _ : Row L => (1:ℝ)) Y = 1 := by
    obtain ⟨hYd,hYa⟩ := mem_filter.mp hY
    let A := (initialSegment (L+i) b)ᶜ
    have hYd' := mem_slice.mp hYd
    have h₁ := card_sdiff_add_card_inter Y (initialSegment (L+i) b)
    have h₂ := card_sdiff_add_card_inter A Y
    have h₃ : Y \ initialSegment (L+i) b = A ∩ Y := by ext x; simp [A,and_comm]
    rw [h₃,show (Y ∩ initialSegment (L+i) b).card = a from hYa,hYd'] at h₁
    have hA₀ : A.card = L+i-b := by
      dsimp [A]
      rw [card_compl,Fintype.card_fin,card_initialSegment (hb.trans (Nat.le_add_right _ _))]
    have hCount : (A \ Y).card = L+i-b-(d-a) := by omega
    let C := ((slice (L+i) L).filter (fun I => Iᶜ ⊆ A)).filter (fun I => Y ⊆ I)
    have hC : C.card = (A \ Y).card.choose i := by
      rw [← card_map (complPerm (L+i)).toEmbedding,complement_restricted_containing A Y
        (Nat.le_add_right _ _),card_powersetCard,show L+i-L = i by omega]
    unfold restrictedDeletion
    change (∑ I ∈ C, _)/_ = _
    rw [sum_congr rfl (fun I hI => dite_eq_left (mem_slice.mp (mem_filter.mp (mem_filter.mp hI).1).1)),
      sum_const,nsmul_eq_mul,mul_one,hC,show L+i-L = i by omega,div_self]
    rw [hCount]
    exact_mod_cast (Nat.choose_pos hu).ne'
  change _ *(∑ Y ∈ naturalRank (L+i) d b a, _) = _ * (∑ X ∈ naturalRank L d b a, _) at h
  rw [sum_congr rfl hOne] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [right_end_likelihood_zero_count L (L-b) d i (d-a) hd hQ]
  unfold naturalRankWeight
  have hM : (0:ℝ) < L.choose d := by exact_mod_cast Nat.choose_pos hd
  have hM' : (0:ℝ) < (L+i).choose d := by exact_mod_cast Nat.choose_pos (hd.trans (Nat.le_add_right _ _))
  have hC : (0:ℝ) < (L-b+i-(d-a)).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ L-b+i-(d-a))
  field_simp
  linarith only [h]


end Window.Location
