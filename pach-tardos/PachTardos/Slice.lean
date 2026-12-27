module

public import PachTardos.Patterns
public import PachTardos.FaceMass

@[expose] public section

noncomputable section
namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C T : Finset α} {w : α → ℝ}

omit [DecidableEq α] in
lemma cut_sum (w : α → ℝ) (C : Finset α) (k : ℤ) :
    (∑ E ∈ C.powerset, if (E.card : ℤ) ≤ k then wt w E else 0) = cutMass w C k := by
  have hr (j : ℕ) : C.powersetCard j = C.powerset.filter (fun E => E.card = j) := by
    ext E
    simp
  simp only [cutMass,F,total,hr,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E he => ?_
  by_cases h : (E.card : ℤ) ≤ k
  · have hn : E.card ∈ range (k+1).toNat := mem_range.mpr (by omega)
    simp [h,hn]
  · have hn : E.card ∉ range (k+1).toNat := fun h' => by
      have := mem_range.mp h'
      omega
    simp [h,hn]

lemma parts_sum (h : Disjoint C T) (f : Finset α → ℝ) :
    ∑ E ∈ (C ∪ T).powerset, f E =
      ∑ Y ∈ T.powerset, ∑ X ∈ C.powerset, f (X ∪ Y) := by
  rw [← sum_product']
  refine sum_nbij' (fun E => (T ∩ E,C ∩ E)) (fun p => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · exact fun E _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_left,mem_powerset.mpr inter_subset_left⟩
  · intro p hp
    obtain ⟨hy,hx⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy))
  · intro E he
    exact (union_inter_distrib_right C T E).symm.trans (inter_eq_right.mpr (mem_powerset.mp he))
  · rintro ⟨Y,X⟩ hp
    obtain ⟨hy,hx⟩ := mem_product.mp hp
    have hc := (encode_parts h (mem_powerset.mp hx) (mem_powerset.mp hy)).2
    have ht := (encode_parts h.symm (mem_powerset.mp hy) (mem_powerset.mp hx)).2
    rw [union_comm] at ht
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.fst ht
    exact Prod.ext h1 h2
  · intro E he
    dsimp
    rw [← union_inter_distrib_right,inter_eq_right.mpr (mem_powerset.mp he)]

lemma complement_sum (T : Finset α) (f : Finset α → ℝ) :
    ∑ X ∈ T.powerset, f (T \ X) = ∑ X ∈ T.powerset, f X := by
  have hh : ∀ X ∈ T.powerset, T \ X ∈ T.powerset :=
    fun _ _ => mem_powerset.mpr sdiff_subset
  have hi : ∀ X ∈ T.powerset, T \ (T \ X) = X :=
    fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  exact sum_nbij' (fun X => T \ X) (fun X => T \ X) hh hh hi hi (fun _ _ => rfl)

lemma decodeL_weight (h : Disjoint C T) (f : Face α) :
    weight w (decodeL C T (realized T C.card f)) =
    ∑ Y ∈ T.powerset, wt w (T \ Y) * cutMass w C (f Y) := by
  unfold weight decodeL
  rw [sum_filter,parts_sum h,← complement_sum T (fun Y => wt w (T \ Y) * cutMass w C (f Y))]
  refine sum_congr rfl fun Y hy => ?_
  have hY := mem_powerset.mp hy
  rw [Finset.sdiff_sdiff_eq_self hY,← cut_sum,mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have hX := mem_powerset.mp hx
  have he := (encode_parts h hX hY).1
  simp only [he,mem_realized,sdiff_subset,card_le_card hX,true_and]
  split
  · unfold wt
    rw [prod_union (h.mono hX hY),mul_comm]
  · simp

lemma decodeR_weight (h : Disjoint C T) (f : Face α) :
    weight w (decodeR C T (realized T C.card f)) =
    ∑ Y ∈ T.powerset, wt w Y * cutMass w C (f Y) := by
  unfold weight decodeR
  rw [sum_filter,parts_sum h]
  refine sum_congr rfl fun Y hy => ?_
  have hY := mem_powerset.mp hy
  rw [← cut_sum,mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have hX := mem_powerset.mp hx
  have he := (encode_parts h hX hY).2
  simp only [he,mem_realized,hY,card_le_card hX,true_and]
  split
  · unfold wt
    rw [prod_union (h.mono hX hY),mul_comm]
  · simp
end PT.Height
