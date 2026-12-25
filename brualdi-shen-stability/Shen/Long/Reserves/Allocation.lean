module

public import Shen.Long.Reserves.Pool
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {I C : Type} [DecidableEq C]

/-- For any subcollection of pairs witnessed at the reference column,
one pair has enough columns to accommodate the whole subcollection. -/
def Rank (S : Finset I) (W : I → Finset C) (b : ℕ) :=
  ∀ T : Finset I, T ⊆ S → T.Nonempty → ∃ i ∈ T, T.card * b ≤ (W i).card

theorem allocate (S : Finset I) (W : I → Finset C) (b : ℕ) (hr : Rank S W b) :
    ∃ G : I → Finset C, (∀ i ∈ S, G i ⊆ W i ∧ (G i).card = b) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (G i) (G j) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨fun _ => ∅, by simp⟩
    obtain ⟨i,hi,hbig⟩ := hr S (Subset.refl _) hs
    let T := S.erase i
    obtain ⟨G,hG,hd⟩ := ih T (erase_ssubset hi)
      (fun U hU => hr U (Subset.trans hU (erase_subset _ _)))
    let used := T.biUnion G
    have hu : used.card ≤ T.card * b := calc
      _ ≤ ∑ j ∈ T, (G j).card := card_biUnion_le
      _ = _ := by rw [sum_congr rfl (fun j hj => (hG j hj).2)]; simp
    have hcard : S.card = T.card + 1 := (card_erase_add_one hi).symm
    rw [hcard, Nat.add_mul, one_mul] at hbig
    have hfree : b ≤ (W i \ used).card :=
      le_trans (by omega : b ≤ (W i).card - used.card) (le_card_sdiff _ _)
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hfree
    have hdis (j) (hj : j ∈ T) : Disjoint B (G j) := by
      apply disjoint_left.mpr
      intro c hc hg
      exact (mem_sdiff.mp (hB hc)).2 (mem_biUnion.mpr ⟨j,hj,hg⟩)
    refine ⟨fun j => if j = i then B else G j, ?_, ?_⟩
    · intro j hj
      dsimp only
      split
      · subst j; exact ⟨Subset.trans hB sdiff_subset, hb⟩
      · exact hG j (mem_erase.mpr ⟨by assumption,hj⟩)
    intro j hj l hl hne
    dsimp only
    split_ifs with hj' hl' hl'
    · exact (hne (hj'.trans hl'.symm)).elim
    · exact hdis l (mem_erase.mpr ⟨hl',hl⟩)
    · exact (hdis j (mem_erase.mpr ⟨hj',hj⟩)).symm
    · exact hd j (mem_erase.mpr ⟨hj',hj⟩) l (mem_erase.mpr ⟨hl',hl⟩) hne

/-- Charge each nonempty witness set at most b in total, spread over
its witnesses. At a column of cost at most one the rank bound follows. -/
theorem reference (P : Finset C) (L : Finset I) (W : I → Finset C) (b : ℕ)
    (hp : P.Nonempty) (hw : ∀ i ∈ L, W i ⊆ P) (hc : L.card * b ≤ P.card) :
    ∃ c ∈ P, Rank (L.filter fun i => c ∈ W i) W b := by
  let cost := fun i => (b : ℝ) / (W i).card
  let score := fun c => ∑ i ∈ L with c ∈ W i, cost i
  have htotal : ∑ c ∈ P, score c ≤ P.card := calc
    _ = ∑ i ∈ L, ∑ c ∈ P with c ∈ W i, cost i := by
      simp only [score, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ L, (b : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have he : P.filter (· ∈ W i) = W i := by
        ext c
        exact mem_filter.trans (and_iff_right_of_imp (fun h => hw i hi h))
      rw [he, sum_const, nsmul_eq_mul]
      by_cases hz : (W i).card = 0
      · simp [hz]
      · exact le_of_eq (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hz))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact_mod_cast hc
  obtain ⟨c,hc',hl⟩ : ∃ c ∈ P, score c ≤ 1 := by
    by_contra! h
    exact (not_lt.mpr htotal) (by simpa using sum_lt_sum_of_nonempty hp h)
  refine ⟨c,hc',?_⟩
  intro T ht hne
  have ht' : ∑ i ∈ T, cost i ≤ 1 := le_trans
    (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => by unfold cost; positivity)) hl
  by_contra! h
  have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hne.card_pos
  have low (i) (hi : i ∈ T) : 1 / (T.card : ℝ) < cost i := by
    have hp' : (0 : ℝ) < (W i).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨c,(mem_filter.mp (ht hi)).2⟩)
    unfold cost
    rw [div_lt_div_iff₀ hpos hp', one_mul, mul_comm (b : ℝ)]
    exact_mod_cast h i hi
  have hh := sum_lt_sum_of_nonempty hne low
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne'] at hh
  exact (not_lt.mpr ht') hh

end BrualdiShen.Long.Reserves
