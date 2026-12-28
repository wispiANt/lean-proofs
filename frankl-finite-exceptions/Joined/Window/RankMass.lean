module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Joined.Window.RankCoefficient
public import Joined.Window.RankTail

@[expose] public section

open Finset Filter
open scoped BigOperators Topology

namespace Window

theorem block_negative_ranks {a : Parameters} (K : ℕ) :
    block a K = (range (K + 1)).biUnion
      (fun l => (Split.pure a K).rank (-(l : ℤ))) := by
  ext X
  rw [mem_block, mem_biUnion]
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨K - prefixCount (width a K) X, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_slice.mpr hd, ?_⟩⟩
    change (prefixCount (width a K) X : ℤ) - K = - ((K - prefixCount (width a K) X : ℕ) : ℤ)
    omega
  · rintro ⟨l, _, hX⟩
    obtain ⟨hd, hj⟩ := mem_filter.mp hX
    change (prefixCount (width a K) X : ℤ) - K = -(l : ℤ) at hj
    exact ⟨mem_slice.mp hd, by omega⟩

theorem negative_ranks_disjoint {a : Parameters} (b : Split a) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fun l => b.rank (-(l : ℤ))) := by
  intro i _ j _ h
  exact disjoint_left.mpr fun X hX hX' => h (by
    have h₁ := (mem_filter.mp hX).2
    have h₂ := (mem_filter.mp hX').2
    have he := h₁.symm.trans h₂
    omega)

theorem block_mass_eq {a : Parameters} (K : ℕ) :
    ((block a K).card : ℝ) / (slice a.n a.d).card =
      ∑ l ∈ range (K + 1), (Split.pure a K).W (-(l : ℤ)) := by
  rw [block_negative_ranks, card_biUnion (negative_ranks_disjoint _ _)]
  simp only [Nat.cast_sum, Split.W, sum_div]

theorem tail_mass_eq {a : Parameters} (K : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    density (slice a.n a.d) (fun X => ((Split.pure a K).offset X : ℝ) < -R) =
      ∑ l ∈ (range (K + 1)).filter (fun l : ℕ => R < (l : ℝ)), (Split.pure a K).W (-(l : ℤ)) := by
  let b := Split.pure a K
  let L := (range (K + 1)).filter fun l : ℕ => R < (l : ℝ)
  have he : (slice a.n a.d).filter (fun X => (b.offset X : ℝ) < -R) =
      L.biUnion (fun l => b.rank (- (l : ℤ))) := by
    ext X
    constructor
    · intro hX
      obtain ⟨hd, hj⟩ := mem_filter.mp hX
      have hj' : (prefixCount (width a K) X : ℝ) - K < -R := by
        change (( (prefixCount (width a K) X : ℤ) - K : ℤ) : ℝ) < -R at hj
        exact_mod_cast hj
      have hK : prefixCount (width a K) X ≤ K := by
        exact_mod_cast (show (prefixCount (width a K) X : ℝ) ≤ K by linarith)
      let l := K - prefixCount (width a K) X
      have hl : (l : ℝ) = K - prefixCount (width a K) X := Nat.cast_sub hK
      have hle : l ≤ K := Nat.sub_le ..
      refine mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩,
        mem_filter.mpr ⟨hd, ?_⟩⟩
      · linarith
      · change (prefixCount (width a K) X : ℤ) - K = - (l : ℤ)
        omega
    · intro hX
      obtain ⟨l, hl, hXl⟩ := mem_biUnion.mp hX
      obtain ⟨hd, hEq⟩ := mem_filter.mp hXl
      refine mem_filter.mpr ⟨hd, ?_⟩
      rw [hEq, Int.cast_neg, Int.cast_natCast]
      exact neg_lt_neg (mem_filter.mp hl).2
  unfold density
  change (((slice a.n a.d).filter (fun X => (b.offset X : ℝ) < -R)).card : ℝ) /
    ((slice a.n a.d).card : ℝ) = _
  rw [he, card_biUnion (negative_ranks_disjoint _ _)]
  simp only [Nat.cast_sum, Split.W, sum_div]
  rfl


private theorem exp_sum_bound (H : ℝ) (hp : 0 < H) (hH : H ≤ 1) (L : Finset ℕ) :
    (∑ l ∈ L, Real.exp (-H * l / 4)) ≤ 5 / H := by
  let q := Real.exp (-(H/4))
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - q := sub_pos.mpr hq₁
  have hg := summable_geometric_of_lt_one hq.le hq₁
  have he : ∑ l ∈ L, Real.exp (-H * l / 4) = ∑ l ∈ L, q^l := by
    apply sum_congr rfl
    intro n _
    rw [show -H * (n : ℝ) / 4 = (n : ℝ) * (-(H/4)) by ring, Real.exp_nat_mul]
  rw [he]
  refine (hg.sum_le_tsum L (fun _ _ => pow_nonneg hq.le _)).trans ?_
  rw [tsum_geometric_of_lt_one hq.le hq₁]
  have hpos : 0 < 1 + H/4 := by linarith
  have hExp : 1 + H/4 ≤ Real.exp (H/4) := by linarith [Real.add_one_le_exp (H/4)]
  have hqB : q ≤ 1 / (1 + H/4) := by
    unfold q
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos hExp
  have hD : H/5 ≤ 1 - q := by
    have hh : H/5 ≤ 1 - 1 / (1 + H/4) := by
      rw [sub_div' hpos.ne']
      apply (le_div_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hH hp.le]
    linarith
  rw [← one_div, div_le_div_iff₀ hd hp]
  linarith

private theorem exp_majorant {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (h0 : (b.rank 0).Nonempty)
    (hk : 1 ≤ b.K) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) (hEll : 0 ≤ b.ell)
    (l : ℕ) : b.W (-(l : ℤ)) ≤ Real.exp (1/2) * b.W 0 * Real.exp (-b.H * l / 2) := by
  have hk' : (0 : ℝ) < b.K := by exact_mod_cast (show 0 < b.K from hk)
  have hk₁ : (1 : ℝ) ≤ b.K := by exact_mod_cast hk
  have hP : 0 < b.P := Real.sqrt_pos.mpr hk'
  have hP2 : b.P^2 = (b.K : ℝ) := Real.sq_sqrt hk'.le
  have hPK : b.P ≤ b.K := by
    have hp₁ : (1 : ℝ) ≤ b.P := (Real.le_sqrt (by norm_num) hk'.le).mpr (by simpa using hk₁)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) hP.le, hP2]
  have hQ : (l : ℝ) / b.K ≤ l / b.P := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hP hPK
  have hSq := sq_nonneg ((l : ℝ) / b.P - 1)
  rw [sub_sq, div_pow, hP2] at hSq
  have hQuad : (l : ℝ) / (2*b.P) - 1/2 ≤ (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K) := by
    have h1 : (l : ℝ) / (2 * b.P) = ((l : ℝ) / b.P) / 2 := by ring
    have h2 : (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K) =
        ((l : ℝ)^2 / b.K - (l : ℝ) / b.K) / 2 := by ring
    rw [h1, h2]
    nlinarith only [hSq, hQ]
  have hExp : -(b.ell * l) - (l : ℝ) * ((l : ℝ) - 1) / (2 * b.K) ≤ 1/2 - b.H * l / 2 := by
    unfold Split.H
    have h1 : ((1 / b.P) * l) / 2 = (l : ℝ) / (2 * b.P) := by ring
    rw [add_mul, add_div, h1]
    linarith only [hQuad, mul_nonneg hEll (Nat.cast_nonneg (α := ℝ) l)]
  refine (negative_rank_decay b hm hK h0 hk' hU hg hv l).trans ?_
  calc
    _ ≤ b.W 0 * Real.exp (1 / 2 - b.H * l / 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by unfold Split.W; positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

theorem finite_rank_mass_upper {a : Parameters} (K : ℕ) (hm : width a K ≤ a.n)
    (hK : K ≤ a.d) (hk : 1 ≤ K) :
    let b := Split.pure a K
    (b.rank 0).Nonempty → 0 < (b.m : ℝ) - b.K →
    0 < (b.g : ℝ) → 0 < (b.N : ℝ) - b.g → 0 ≤ b.ell → 0 < b.H → b.H ≤ 1 →
    (((block a K).card : ℝ) / (slice a.n a.d).card ≤
      (5 * Real.exp (1/2)) * b.W 0 / b.H) ∧
    ∀ R : ℝ, 0 ≤ R →
      density (slice a.n a.d) (fun X => (b.offset X : ℝ) < -R) ≤
        (5 * Real.exp (1/2)) * Real.exp (-b.H * R / 4) * b.W 0 / b.H := by
  dsimp only
  let b := Split.pure a K
  intro h0 hU hg hv hEll hp hH
  have h0w : 0 ≤ b.W (0 : ℤ) := by unfold Split.W; positivity
  have hBd := exp_majorant b hm hK h0 hk hU hg hv hEll
  have hB : 0 ≤ Real.exp (1/2) * b.W 0 := mul_nonneg (Real.exp_pos _).le h0w
  constructor
  · rw [block_mass_eq]
    change (∑ l ∈ range (K + 1), b.W (-(l : ℤ))) ≤ _
    calc
      _ ≤ ∑ l ∈ range (K + 1), (Real.exp (1/2) * b.W 0) * Real.exp (-b.H * l / 4) := by
        apply sum_le_sum
        intro l _
        exact (hBd l).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) l)])) hB)
      _ = (Real.exp (1/2) * b.W 0) * (∑ l ∈ range (K + 1), Real.exp (-b.H * l / 4)) := by
        rw [mul_sum]
      _ ≤ (Real.exp (1/2) * b.W 0) * (5 / b.H) :=
        mul_le_mul_of_nonneg_left (exp_sum_bound b.H hp hH _) hB
      _ = _ := by ring
  · intro R hR
    rw [tail_mass_eq K hR]
    let L := (range (K + 1)).filter fun l : ℕ => R < (l : ℝ)
    let C := Real.exp (1/2) * b.W 0 * Real.exp (-b.H * R / 4)
    have hC : 0 ≤ C := mul_nonneg hB (Real.exp_pos _).le
    change (∑ l ∈ L, b.W (-(l : ℤ))) ≤ _
    calc
      _ ≤ ∑ l ∈ L, C * Real.exp (-b.H * l / 4) := by
        apply sum_le_sum
        intro l hl
        have hlR : R < (l : ℝ) := (mem_filter.mp hl).2
        refine (hBd l).trans ?_
        unfold C
        rw [mul_assoc (Real.exp (1/2) * b.W 0), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [mul_le_mul_of_nonneg_left hlR.le hp.le])) hB
      _ = C * (∑ l ∈ L, Real.exp (-b.H * l / 4)) := by rw [mul_sum]
      _ ≤ C * (5 / b.H) := mul_le_mul_of_nonneg_left (exp_sum_bound b.H hp hH L) hC
      _ = _ := by unfold C; ring

end Window
