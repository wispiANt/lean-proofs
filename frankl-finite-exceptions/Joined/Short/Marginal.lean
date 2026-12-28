module

public import Joined.Short.Residual
public import Joined.UniformPrefix
public import Joined.Window.Ranks

@[expose] public section

/-! The law of a chain row at a fixed rank, and the persistence of rejection. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a}

theorem map_insideLabel_univ (hm : b.m ≤ a.n) :
    (univ : Row b.m).map (insideLabel hm) = initialSegment a.n b.m := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_initialSegment]
  constructor
  · rintro ⟨u, rfl⟩
    exact u.isLt
  · intro h
    exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩

theorem map_outsideLabel_univ (hm : b.m ≤ a.n) :
    (univ : Row b.N).map (outsideLabel hm) = (initialSegment a.n b.m)ᶜ := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_compl, mem_initialSegment]
  constructor
  · rintro ⟨u, rfl⟩
    exact not_lt.mpr (Nat.le_add_right _ _)
  · intro h
    have hx := x.isLt
    refine ⟨⟨x.val - b.m, ?_⟩, Fin.ext ?_⟩
    · change x.val - b.m < a.n - b.m
      omega
    · change b.m + (x.val - b.m) = x.val
      omega

/-- A sum over a rank as an iterated sum over the two parts. -/
theorem rank_sum_parts (hm : b.m ≤ a.n) (k l : ℕ) (hd : k + l = a.d)
    {M : Type*} [AddCommMonoid M] (f : Row a.n → M) :
    ∑ X ∈ b.rank ((k : ℤ) - b.K), f X =
      ∑ A ∈ slice b.m k, ∑ B ∈ slice b.N l,
        f (A.map (insideLabel hm) ∪ B.map (outsideLabel hm)) := by
  rw [sum_rank b k l hd, sum_product, ← map_outsideLabel_univ hm, ← map_insideLabel_univ hm,
    powersetCard_map, powersetCard_map]
  simp only [sum_map, mapEmbedding_apply, RelEmbedding.coe_toEmbedding, slice]

/-- The row of rank `j` of a uniform chain is uniform in its rank. -/
theorem chain_rank_law (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) {j : ℤ} (hj : Feasible b j)
    (G : Row a.n → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => G ((chainOfOrders o).row j)) =
      expectation (b.rank j) G := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hj
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hgd : b.g = a.d - b.K := rfl
  have hk : (k : ℤ) = b.K + j := Int.toNat_of_nonneg h₁
  have hl : (l : ℤ) = b.g - j := Int.toNat_of_nonneg h₃
  have hd : k + l = a.d := by omega
  have hkm : k ≤ b.m := by omega
  have hlN : l ≤ b.N := by omega
  have hj' : j = (k : ℤ) - b.K := by omega
  let F (A : Row b.m) (B : Row b.N) := G (A.map (insideLabel hm) ∪ B.map (outsideLabel hm))
  have hL : expectation (univ : Finset (ChainOrders b)) (fun o => G ((chainOfOrders o).row j)) =
      𝔼 A ∈ slice b.m k, 𝔼 B ∈ slice b.N l, F A B := by
    unfold expectation
    rw [← expect_eq_sum_div_card, ← univ_product_univ, expect_product]
    simp only [chain_row_prefix hm]
    change (𝔼 u : Equiv.Perm (Fin b.m), 𝔼 v : Equiv.Perm (Fin b.N),
      F (orderedPrefix u k) (orderedPrefix v l)) = _
    rw [← uniform_order_prefix hkm (fun A => 𝔼 B ∈ slice b.N l, F A B)]
    exact expect_congr rfl fun u _ => uniform_order_prefix hlN (F (orderedPrefix u k))
  have hc : (b.rank j).card = (slice b.m k).card * (slice b.N l).card := by
    have h := rank_sum_parts hm k l hd (fun _ => (1 : ℕ))
    rw [← hj'] at h
    simpa using h
  rw [hL, expectation, hc, hj', rank_sum_parts hm k l hd]
  simp only [expect_eq_sum_div_card]
  rw [← sum_div, div_div]
  push_cast
  rw [mul_comm ((slice b.N l).card : ℝ)]

/-- Going down one rank is a right shift across the boundary of the split. -/
theorem chain_row_down (hm : b.m ≤ a.n) (o : ChainOrders b) {j : ℤ}
    (hj : Feasible b j) (hj' : Feasible b (j + 1)) :
    ∃ (x : Fin b.m) (y : Fin b.N),
      insideLabel hm x ∈ (chainOfOrders o).row (j + 1) ∧
      outsideLabel hm y ∉ (chainOfOrders o).row (j + 1) ∧
      (chainOfOrders o).row j =
        rightShift ((chainOfOrders o).row (j + 1)) (insideLabel hm x) (outsideLabel hm y) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hj
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := hj'
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - (j + 1)).toNat
  have hk : ((b.K : ℤ) + (j + 1)).toNat = k + 1 := by omega
  have hl : ((b.g : ℤ) - j).toNat = l + 1 := by omega
  have hkm : k < b.m := by omega
  have hlN : l < b.N := by omega
  let x := o.1 ⟨k, hkm⟩
  let y := o.2 ⟨l, hlN⟩
  have hx : x ∉ orderedPrefix o.1 k := by simp [x, orderedPrefix_mem]
  have hy : y ∉ orderedPrefix o.2 l := by simp [y, orderedPrefix_mem]
  have hxI : insideLabel hm x ∉ (orderedPrefix o.1 k).map (insideLabel hm) := by
    simpa only [mem_map'] using hx
  have hxO : insideLabel hm x ∉ (orderedPrefix o.2 l).map (outsideLabel hm) := fun h =>
    disjoint_left.mp (label_parts_disjoint hm {x} (orderedPrefix o.2 l))
      (mem_map_of_mem _ (mem_singleton_self x)) h
  have hyO : outsideLabel hm y ∉ (orderedPrefix o.2 l).map (outsideLabel hm) := by
    simpa only [mem_map'] using hy
  have hyI : outsideLabel hm y ∉ (insert x (orderedPrefix o.1 k)).map (insideLabel hm) := fun h =>
    disjoint_left.mp (label_parts_disjoint hm (insert x (orderedPrefix o.1 k)) {y}) h
      (mem_map_of_mem _ (mem_singleton_self y))
  have hr : (chainOfOrders o).row (j + 1) =
      (insert x (orderedPrefix o.1 k)).map (insideLabel hm) ∪
        (orderedPrefix o.2 l).map (outsideLabel hm) := by
    rw [chain_row_prefix hm, hk, orderedPrefix_succ o.1 hkm]
  have hr' : (chainOfOrders o).row j =
      (orderedPrefix o.1 k).map (insideLabel hm) ∪
        (insert y (orderedPrefix o.2 l)).map (outsideLabel hm) := by
    rw [chain_row_prefix hm, hl, orderedPrefix_succ o.2 hlN]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [hr]
    exact mem_union_left _ (mem_map_of_mem _ (mem_insert_self _ _))
  · rw [hr, mem_union]
    exact not_or.mpr ⟨hyI, hyO⟩
  · rw [hr, hr', map_insert, map_insert, rightShift]
    ext z
    simp only [mem_union, mem_insert, mem_erase]
    by_cases hz : z = insideLabel hm x
    · subst z
      have hne : insideLabel hm x ≠ outsideLabel hm y := fun h => hyI (by
        rw [← h]; exact mem_map_of_mem _ (mem_insert_self _ _))
      simp [hx, hxO, hne]
    · simp only [hz, false_or, not_false_eq_true, true_and, ne_eq]
      tauto

/-- Acceptance passes down a chain. -/
theorem chain_accept_down (hm : b.m ≤ a.n) {D : Family a.n} (hD : Shifted D)
    (o : ChainOrders b) {i j : ℤ} (hij : i ≤ j) (hi : Feasible b i) (hj : Feasible b j)
    (h : (chainOfOrders o).row j ∈ D) : (chainOfOrders o).row i ∈ D := by
  obtain ⟨l, rfl⟩ := Int.le.dest hij
  induction l with
  | zero => simpa using h
  | succ l ih =>
    have he : i + ((l + 1 : ℕ) : ℤ) = i + (l : ℤ) + 1 := by push_cast; ring
    have hmid : Feasible b (i + l) :=
      Feasible.of_mem_Icc hi hj (by omega) (by push_cast; omega)
    rw [he] at hj h
    obtain ⟨x, y, hx, hy, hs⟩ := chain_row_down hm o hmid hj
    refine ih (by omega) hmid ?_
    rw [hs]
    refine hD _ _ _ h hx hy (Fin.lt_def.mpr ?_)
    exact x.isLt.trans_le (Nat.le_add_right _ _)

end WindowShort
