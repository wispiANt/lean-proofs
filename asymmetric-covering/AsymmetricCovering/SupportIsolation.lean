module
public import AsymmetricCovering.SupportMatch
public import AsymmetricCovering.SupportPair
import Mathlib.Tactic.Linarith

/-! Isolated supports provide a lower bound for each matching number. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H]
    (R : ℕ) (s : Finset I)

def neighbors := (univ.powersetCard R).filter fun t => s ≠ t ∧ ¬Disjoint s t

theorem neighbors_bound (hs : s.card = R) :
    (neighbors R s).card ≤ R * (Fintype.card I - 1).choose (R-1) := by
  let T := fun i : I => ((univ.erase i).powersetCard (R-1)).image (insert i)
  have h (i : I) : (T i).card ≤ (Fintype.card I - 1).choose (R-1) := by
    unfold T
    apply card_image_le.trans
    rw [card_powersetCard,card_erase_of_mem (mem_univ i),card_univ]
  have sub : neighbors R s ⊆ s.biUnion T := by
    intro t ht
    obtain ⟨h1,_,h2⟩ := mem_filter.mp ht
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h2
    refine mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨t.erase i,?_,insert_erase hi'⟩⟩
    rw [mem_powersetCard,card_erase_of_mem hi',(mem_powersetCard.mp h1).2]
    exact ⟨erase_subset_erase _ (subset_univ _),rfl⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := s) (fun i _ => h i)).trans
  rw [sum_const,smul_eq_mul,hs]

variable (y : H) (x : I → H)

def clean := (∑ i ∈ s, x i = y) ∧ ∀ t ∈ neighbors R s, (∑ i ∈ t, x i) ≠ y

theorem isolated_matching :
    matching R y x ((univ.powersetCard R).filter fun s => clean R s y x) := by
  constructor
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp h1).2,h2.1⟩
  · intro a ha b hb hn
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    by_contra h
    exact (mem_filter.mp ha).2.2 b (mem_filter.mpr ⟨hb1,hn,h⟩) hb2.1

theorem isolation_charge :
    marked y s x - ∑ t ∈ neighbors R s, marked y s x * marked y t x ≤
      if clean R s y x then (1:ℝ) else 0 := by
  have hp (t : Finset I) : 0 ≤ marked y t x := by unfold marked; split <;> norm_num
  by_cases hs : (∑ i ∈ s, x i) = y
  · have hv : marked y s x = 1 := by simp [marked,hs]
    simp only [hv,one_mul]
    split
    · exact sub_le_self _ (sum_nonneg fun t _ => hp t)
    · rename_i h
      simp only [clean,hs,true_and] at h
      push Not at h
      obtain ⟨t,ht,he⟩ := h
      apply sub_nonpos.mpr
      apply le_trans _ (single_le_sum (f := fun u => marked y u x) (fun u _ => hp u) ht)
      simp [marked,he]
  · simp [marked,hs,clean]

theorem total_charge :
    (∑ s ∈ univ.powersetCard R, (marked y s x -
      ∑ t ∈ neighbors R s, marked y s x * marked y t x)) ≤ (size R y x : ℝ) := by
  apply (sum_le_sum (fun s _ => isolation_charge R s y x)).trans
  rw [sum_boole]
  exact Nat.cast_le.mpr (size_ge R y x _ (isolated_matching R y x))

end
end AsymmetricCovering.Liu
