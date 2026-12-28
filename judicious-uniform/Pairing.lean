module

public import Balance
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Boolean lattice sums in Section 5. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

/-- Orient each covering pair of subsets by its smaller endpoint. -/
theorem adjacent (T : Finset V) (g : Finset V → V → ℝ) :
    ∑ J ∈ T.powerset, ∑ i ∈ J, g J i =
    ∑ J ∈ T.powerset, ∑ i ∈ T \ J, g (insert i J) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2,a.2⟩) (fun a _ => ⟨insert a.2 a.1,a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,i⟩ ha
    simp only [mem_sigma,mem_powerset,mem_sdiff,notMem_erase,not_false_eq_true,and_true] at *
    exact ⟨(erase_subset _ _).trans ha.1,ha.1 ha.2⟩
  · rintro ⟨J,i⟩ ha
    simp only [mem_sigma,mem_powerset,mem_sdiff,mem_insert,true_or,and_true] at *
    exact insert_subset ha.2.1 ha.1
  · rintro ⟨J,i⟩ ha
    simp [insert_erase (mem_sigma.mp ha).2]
  · rintro ⟨J,i⟩ ha
    simp [erase_insert (mem_sdiff.mp (mem_sigma.mp ha).2).2]
  · rintro ⟨J,i⟩ ha
    simp [insert_erase (mem_sigma.mp ha).2]

/-- Pair the positive and negative boundary terms in the expansion of the
late contribution. I j J represents W(p_J) times the j-th primitive. -/
theorem late_pairing (T : Finset V) (I : ℕ → Finset V → ℝ)
    (W : Finset V → ℝ) (L : Finset V → ℝ)
    (h : ∀ J ⊆ T, L J = (if J = ∅ then W J else 0) +
      J.card * I (J.card-1) J - (T.card-J.card : ℝ) * I J.card J) :
    ∑ J ∈ T.powerset, L J = W ∅ +
      ∑ J ∈ T.powerset, ∑ i ∈ T \ J, (I J.card (insert i J) - I J.card J) := by
  have he (J : Finset V) (hj : J ∈ T.powerset) :
      L J = (if J = ∅ then W J else 0) +
      (∑ _i ∈ J, I (J.card-1) J) - ∑ _i ∈ T \ J, I J.card J := by
    have hJ := mem_powerset.mp hj
    rw [h J hJ,sum_const,sum_const,card_sdiff_of_subset hJ]
    simp [nsmul_eq_mul,Nat.cast_sub (card_le_card hJ)]
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,
    adjacent T (fun J _ => I (J.card-1) J)]
  simp only [sum_ite_eq',mem_powerset,empty_subset,↓reduceIte]
  rw [add_sub_assoc,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [card_insert_of_notMem (mem_sdiff.mp hi).2,Nat.add_sub_cancel]

/-- Count the adjacent contributions indexed by a fixed nonempty intersection U.
The smaller endpoint is missing exactly the distinguished vertex i of U. -/
theorem joint_count (T U : Finset V) (hu : U ⊆ T) (g : ℕ → ℝ) :
    (∑ J ∈ T.powerset, ∑ i ∈ T \ J,
      if i ∈ U ∧ U ⊆ insert i J then g (insert i J).card else 0) =
    ∑ d ∈ range ((T \ U).card + 1),
      ((T \ U).card.choose d : ℝ) * (U.card * g (U.card+d)) := by
  have h := adjacent T (fun J i => if i ∈ U ∧ U ⊆ J then g J.card else 0)
  rw [← h]
  calc
    _ = ∑ J ∈ T.powerset with U ⊆ J, (U.card:ℝ)*g J.card := by
      rw [sum_filter]
      refine sum_congr rfl fun J hJ => ?_
      by_cases hj : U ⊆ J
      · simp only [hj,and_true,↓reduceIte]
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hj,sum_const,nsmul_eq_mul]
      · simp [hj]
    _ = ∑ D ∈ (T \ U).powerset, (U.card:ℝ)*g (U.card+D.card) := by
      symm
      apply sum_bij' (fun D _ => U ∪ D) (fun J _ => J \ U)
      · simp only [mem_filter,mem_powerset]; grind
      · simp only [mem_filter,mem_powerset]; grind
      · simp only [mem_powerset]; grind
      · intro J hJ; exact union_sdiff_of_subset (mem_filter.mp hJ).2
      · intro D hD
        have hd : Disjoint U D := disjoint_right.mpr fun i hi =>
          (mem_sdiff.mp (mem_powerset.mp hD hi)).2
        rw [card_union_of_disjoint hd]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range ((T \ U).card+1))
        (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hD))))]
      refine sum_congr rfl fun d _ => ?_
      have he : ((T \ U).powerset.filter fun D => D.card = d) = powersetCard d (T \ U) := by
        ext; simp
      rw [he,← card_powersetCard,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]

end TwoColours
