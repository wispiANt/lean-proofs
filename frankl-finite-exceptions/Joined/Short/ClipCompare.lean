module

public import Joined.Short.CutoffSlabs
public import Joined.Short.LowerFinite

@[expose] public section

/-! §27.1(c), finite form: comparison of a family with the block on a clip. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ}

theorem upper_eq_expectation (b : Split a) (D : Family a.n) (L : ℕ) [DecidablePred fun X : Row a.n => X ∈ D ∧ (L : ℤ) < b.offset X] :
    expectation (slice a.n a.d) (fun X => if X ∈ D ∧ (L : ℤ) < b.offset X then (1 : ℝ) else 0) =
      b.upper D L := by
  classical
  unfold expectation Split.upper density
  rw [sum_boole]
  congr!

/-- `|D| ≥ |C_K|` as an inequality for the cutoff on the clip `(-M, L]`, the mass above it
and the rejections from `-M` on. -/
theorem clip_comparison_missing (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hs : Shifted D)
    (hD : D ⊆ slice a.n a.d)
    (hblock : ((slice a.n a.d).filter fun X => b.offset X ≤ 0).card ≤ D.card)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) :
    b.lowerMissing D M ≤ expectation (univ : Finset (ChainOrders b))
      (fun o => signedSum b.W (familyCutoff b D M L o)) + b.upper D L := by
  classical
  let S := slice a.n a.d
  let low (X : Row a.n) : ℝ := if b.offset X ≤ 0 then 1 else 0
  let up (X : Row a.n) : ℝ := if X ∈ D ∧ (L : ℤ) < b.offset X then 1 else 0
  let miss (X : Row a.n) : ℝ := if X ∉ D ∧ b.offset X ≤ -(M : ℤ) then 1 else 0
  let mid (X : Row a.n) : ℝ := if b.offset X ∈ Ioc (-(M : ℤ)) L then familyTest D X - low X else 0
  have hsum : 0 ≤ expectation S (fun X => familyTest D X - low X) := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [sum_sub_distrib]
    have e₁ : ∑ X ∈ S, familyTest D X = D.card := by
      simp only [familyTest]
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hD]
    have e₂ : ∑ X ∈ S, low X = (S.filter fun X => b.offset X ≤ 0).card := sum_boole _ _
    rw [e₁, e₂]
    exact sub_nonneg.mpr (by exact_mod_cast hblock)
  have hpt (X : Row a.n) : familyTest D X - low X ≤ mid X + up X - miss X := by
    have p₁ : 0 ≤ up X := by dsimp only [up]; split_ifs <;> norm_num
    by_cases h : b.offset X ∈ Ioc (-(M : ℤ)) L
    · have : mid X = familyTest D X - low X := if_pos h
      have hz : miss X = 0 := if_neg fun h' => absurd (mem_Ioc.mp h).1 (not_lt.mpr h'.2)
      linarith
    · have h₀ : mid X = 0 := if_neg h
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · have h₁ : low X = 1 := if_pos (by omega)
        have h₂ : familyTest D X = 1 - miss X := by
          dsimp only [miss, familyTest]
          by_cases hX : X ∈ D
          · rw [if_pos hX, if_neg fun h' => h'.1 hX]; norm_num
          · rw [if_neg hX, if_pos ⟨hX, h⟩]; norm_num
        linarith
      · have h₁ : low X = 0 := if_neg (by omega)
        have hz : miss X = 0 := if_neg fun h' => by omega
        have h₂ : familyTest D X ≤ up X := by
          dsimp only [up, familyTest]
          by_cases hX : X ∈ D
          · rw [if_pos hX, if_pos ⟨hX, h⟩]
          · rw [if_neg hX]; split_ifs <;> norm_num
        linarith
  have hmain : expectation S mid = expectation (univ : Finset (ChainOrders b))
      (fun o => signedSum b.W (familyCutoff b D M L o)) := by
    have hrank (j : ℤ) (hj : j ∈ Ioc (-(M : ℤ)) L) :
        expectation (b.rank j) mid = expectation (univ : Finset (ChainOrders b)) (fun o =>
          (if j ≤ familyCutoff b D M L o then (1 : ℝ) else 0) - (if j ≤ 0 then 1 else 0)) := by
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hj
      have hf := hfeas j h₁.le h₂
      rw [← chain_rank_law hm hK hf]
      unfold expectation
      congr 1
      refine sum_congr rfl fun o _ => ?_
      dsimp only [mid, low, familyTest]
      rw [chain_offset hm o hf, if_pos hj]
      congr 1
      exact if_congr (le_familyCutoff_iff hm hs hfeas o h₁ h₂).symm rfl rfl
    have hzero (j : ℤ) (hj : j ∉ Ioc (-(M : ℤ)) L) : b.W j * expectation (b.rank j) mid = 0 := by
      have : expectation (b.rank j) mid = 0 := by
        unfold expectation
        rw [sum_eq_zero, zero_div]
        intro X hX
        have hXj : b.offset X = j := (mem_filter.mp hX).2
        exact if_neg (hXj ▸ hj)
      rw [this, mul_zero]
    have hempty (j : ℤ) (hj : j ∉ S.image b.offset) :
        b.W j * expectation (b.rank j) mid = 0 := by
      have : b.rank j = ∅ := by
        refine eq_empty_of_forall_notMem fun X hX => hj ?_
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
        exact mem_image.mpr ⟨X, h₁, h₂⟩
      rw [this]; simp [expectation]
    rw [slice_by_ranks b]
    calc
      _ = ∑ j ∈ S.image b.offset ∪ Ioc (-(M : ℤ)) L, b.W j * expectation (b.rank j) mid :=
        sum_subset subset_union_left fun j _ hj => hempty j hj
      _ = ∑ j ∈ Ioc (-(M : ℤ)) L, b.W j * expectation (b.rank j) mid :=
        (sum_subset subset_union_right fun j _ hj => hzero j hj).symm
      _ = ∑ j ∈ Ioc (-(M : ℤ)) L, expectation (univ : Finset (ChainOrders b)) (fun o =>
          b.W j * ((if j ≤ familyCutoff b D M L o then (1 : ℝ) else 0) -
            (if j ≤ 0 then 1 else 0))) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hrank j hj, expectation_const_mul]
      _ = _ := by
        rw [← expectation_sum]
        unfold expectation
        congr 1
        refine sum_congr rfl fun o _ => ?_
        obtain ⟨h₁, h₂⟩ := familyCutoff_bounds (b := b) (D := D) (M := M) (L := L) o
        exact clip_signedSum b.W h₁ h₂
  have h₁ := hsum.trans (expectation_mono S fun X _ => hpt X)
  have e₁ : expectation S miss = b.lowerMissing D M := by
    unfold expectation Split.lowerMissing density
    congr 1
    dsimp only [miss]
    rw [sum_boole]
  have e₂ : expectation S (fun X => mid X + up X - miss X) =
      expectation S (fun X => mid X + up X) - expectation S miss := by
    unfold expectation; rw [sum_sub_distrib, sub_div]
  rw [e₂, expectation_add, hmain, upper_eq_expectation b D L, e₁] at h₁
  linarith

theorem lowerMissing_nonneg (b : Split a) (D : Family a.n) (k : ℕ) : 0 ≤ b.lowerMissing D k := by
  unfold Split.lowerMissing density; positivity

/-- `|D| ≥ |C_K|` as an inequality for the cutoff on the clip `(-M, L]` and the mass above it. -/
theorem clip_comparison (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hs : Shifted D)
    (hD : D ⊆ slice a.n a.d)
    (hblock : ((slice a.n a.d).filter fun X => b.offset X ≤ 0).card ≤ D.card)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) :
    0 ≤ expectation (univ : Finset (ChainOrders b))
      (fun o => signedSum b.W (familyCutoff b D M L o)) + b.upper D L :=
  (lowerMissing_nonneg b D M).trans (clip_comparison_missing hm hK hs hD hblock hfeas)

end WindowShort
