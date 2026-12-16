module

public import EK.Three
public import EK.SizeCount
public import EK.Counting
public import EMC.Basic

@[expose] public section


open Finset EMC
namespace EK.Three
variable {F : Family 3}

def countCondition (F : Family 3) : Prop :=
  let a := avg (layer 3 univ) (ind F)
  let b := avg (layer 4 univ) (ind (univ \ F))
  let c := avg (layer 2 univ) (ind F)
  let D := avg (layer 5 univ) (ind (univ \ F))
  a + c ≤ 1/2+b+6*D + (1/2 + b - a)

private theorem ratio (F : Family 3) (k : ℕ) :
    avg (layer k univ) (ind F) = (level F k).card / (Nat.choose 13 k : ℝ) := by
  unfold avg ind layer
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
    card_univ, Fintype.card_fin]
  have eq : (powersetCard k (univ : Block)).filter (· ∈ F) = level F k := by
    ext X
    simp [mem_powersetCard, level, and_comm]
  rw [eq]

theorem missing_eq (F : Family 3) : level (univ \ F) 4 = missing F := by
  ext X
  simp [missing, level, mem_powersetCard, and_comm]

theorem count_ineq (hc : countCondition F) :
    30 * (level F 3).card + 55 * (level F 2).card ≤
      4290 + 12 * (missing F).card + 20 * (level (univ \ F) 5).card := by
  unfold countCondition at hc
  simp only [ratio, missing_eq, show Nat.choose 13 2 = 78 by decide,
    show Nat.choose 13 3 = 286 by decide, show Nat.choose 13 4 = 715 by decide,
    show Nat.choose 13 5 = 1287 by decide, Nat.cast_ofNat] at hc
  have he : 30 * ((level F 3).card : ℝ) + 55 * (level F 2).card ≤
      4290 + 12 * (missing F).card + 20 * (level (univ \ F) 5).card := by
    linarith only [hc]
  exact_mod_cast he

theorem cap_of_size (hf : NoFour F) (hc : countCondition F)
    (hs : 122 + (missing F).card + (level (univ \ F) 5).card ≤
      (level F 1).card + (level F 2).card + (level F 3).card) :
    level F 1 = ∅ ∧ 18 * (missing F).card + 25 * (level F 2).card +
      10 * (level (univ \ F) 5).card ≤ 630 := by
  have co := count_ineq hc
  have s : (level F 1).card ≤ 13 := by
    have sub : level F 1 ⊆ powersetCard 1 (univ : Block) := by
      intro X hx
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
    simpa [card_powersetCard, Point] using card_le_card sub
  have se : level F 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨ha, ca⟩ := mem_filter.mp hx
    have := singleton_bound hf ha ca
    omega
  exact ⟨se, by rw [se, card_empty] at hs; omega⟩

theorem size_three (he : ∅ ∉ F) (ht : target 3 ≤ F.card) :
    122 + (missing F).card + (level (univ \ F) 5).card ≤
      (level F 1).card + (level F 2).card + (level F 3).card := by
  have z : level F 0 = ∅ := by
    ext X
    simp [level]
    grind
  have hs := size_count (k := 3) (by decide) ht
  change 122 + (level (univ \ F) 4).card + (level (univ \ F) 5).card ≤
      ∑ j ∈ range 4, (level F j).card at hs
  rw [missing_eq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, z, card_empty, zero_add, zero_add] at hs
  exact hs

theorem reduce_of_count (hf : NoFour F) (he : ∅ ∉ F) (ht : target 3 ≤ F.card)
    (hc : countCondition F) :
    (missing F).card ≤ 35 ∧
    ((∃ A : Block, A.card = 2 ∧ F = marked 3 A) ∨
    (level F 1 = ∅ ∧ level F 2 = ∅ ∧
     122 + (missing F).card + (level (univ \ F) 5).card ≤ (level F 3).card)) := by
  have hs := size_three he ht
  obtain ⟨se, cap⟩ := cap_of_size hf hc hs
  refine ⟨by omega, ?_⟩
  rcases eq_empty_or_nonempty (level F 2) with pe | ⟨A, ha⟩
  · rw [se, pe, card_empty] at hs
    exact Or.inr ⟨se, pe, by omega⟩
  · have hp := card_pos.mpr (show (level F 2).Nonempty from ⟨_, ha⟩)
    exact Or.inl ⟨A, (mem_filter.mp ha).2, pair_equality hf he (by omega) ht ha⟩

private theorem counted (hf : NoFour F) (up : Counting.Up F) : countCondition F := by
  exact (count_bounds (by decide) hf up).2.2

private theorem no_empty (hf : NoFour F) (up : Counting.Up F) : ∅ ∉ F := by
  intro he
  have all (X : Block) := up ∅ he X (empty_subset X)
  obtain ⟨A,B,C,D,r⟩ := Counting.rows 3
  exact Counting.bad hf (all A) (all B) (all C)
    (by rw [r.ca]; decide) (by rw [r.cb]; decide) (by rw [r.cc]; decide)
    r.ab r.ac r.bc r.ad r.bd r.cd' (all D)

/-- At the endpoint all pairs and all missing five-sets vanish. -/
theorem cap (hf : NoFour F) (up : Counting.Up F) (ht : target 3 ≤ F.card) :
    (missing F).card ≤ 35 ∧
      ((missing F).card = 35 → level F 2 = ∅ ∧ level (univ \ F) 5 = ∅) := by
  have h := (cap_of_size hf (counted hf up) (size_three (no_empty hf up) ht)).2
  refine ⟨by omega, fun he => ?_⟩
  rw [← card_eq_zero, ← card_eq_zero]
  omega

/-- The remaining rank-three problem concerns only families with no small sets. -/
theorem reduce (hf : NoFour F) (up : Counting.Up F) (ht : target 3 ≤ F.card) :
    (missing F).card ≤ 35 ∧
    ((∃ A : Block, A.card = 2 ∧ F = marked 3 A) ∨
    (level F 1 = ∅ ∧ level F 2 = ∅ ∧
     122 + (missing F).card + (level (univ \ F) 5).card ≤ (level F 3).card)) :=
  reduce_of_count hf (no_empty hf up) ht (counted hf up)

end EK.Three
