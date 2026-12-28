module

public import Joined.ChainGeometry
public import Joined.ChainInsertion
public import Joined.Window.Basic

@[expose] public section

/-! Facts (ii) of §29: the score, the offset and the residual along a chain. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

/-- Rank `j` can be read on both parts of the split. -/
def Feasible {a : Parameters} (b : Split a) (j : ℤ) : Prop :=
  0 ≤ (b.K : ℤ) + j ∧ (b.K : ℤ) + j ≤ b.m ∧ 0 ≤ (b.g : ℤ) - j ∧ (b.g : ℤ) - j ≤ b.N

theorem Feasible.of_mem_Icc {a : Parameters} {b : Split a} {i j k : ℤ}
    (hi : Feasible b i) (hk : Feasible b k) (hij : i ≤ j) (hjk : j ≤ k) : Feasible b j := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hi
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hk
  exact ⟨by omega, by omega, by omega, by omega⟩

variable {a : Parameters} {b : Split a}

theorem label_parts_disjoint (hm : b.m ≤ a.n) (A : Row b.m) (B : Row b.N) :
    Disjoint (A.map (insideLabel hm)) (B.map (outsideLabel hm)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u, _, rfl⟩ := mem_map.mp hx
  obtain ⟨v, _, hv⟩ := mem_map.mp hy
  have h : b.m + v.val = u.val := congrArg Fin.val hv
  have := u.isLt
  omega

/-- The score of a chain row is the sum of its two prefix scores. -/
theorem chain_score (hm : b.m ≤ a.n) (o : ChainOrders b) (c : Fin a.n → ℝ) (j : ℤ) :
    score c ((chainOfOrders o).row j) =
      (∑ x ∈ orderedPrefix o.1 ((b.K : ℤ) + j).toNat, c (insideLabel hm x)) +
      ∑ y ∈ orderedPrefix o.2 ((b.g : ℤ) - j).toNat, c (outsideLabel hm y) := by
  rw [score, chain_row_prefix hm, sum_union (label_parts_disjoint hm _ _), sum_map, sum_map]

theorem chain_offset (hm : b.m ≤ a.n) (o : ChainOrders b) {j : ℤ} (hj : Feasible b j) :
    b.offset ((chainOfOrders o).row j) = j := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hj
  have hEq : (chainOfOrders o).row j ∩ initialSegment a.n b.m =
      (orderedPrefix o.1 ((b.K : ℤ) + j).toNat).map (insideLabel hm) := by
    rw [chain_row_prefix hm]
    ext x
    simp only [mem_inter, mem_union, mem_initialSegment]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · obtain ⟨v, _, rfl⟩ := mem_map.mp h
        change b.m + v.val < b.m at hx
        omega
    · intro h
      refine ⟨Or.inl h, ?_⟩
      obtain ⟨u, _, rfl⟩ := mem_map.mp h
      exact u.isLt
  unfold Split.offset prefixCount
  rw [hEq, card_map]
  have hc : (orderedPrefix o.1 ((b.K : ℤ) + j).toNat).card = ((b.K : ℤ) + j).toNat :=
    prefix_permutation_card o.1 (by omega)
  rw [hc]
  omega

/-- One step up the chain adds an inside label and removes an outside one. -/
theorem chain_score_step (hm : b.m ≤ a.n) (o : ChainOrders b) (c : Fin a.n → ℝ) {j : ℤ}
    (hj : Feasible b j) (hj' : Feasible b (j + 1)) :
    ∃ (x : Fin b.m) (y : Fin b.N),
      score c ((chainOfOrders o).row (j + 1)) = score c ((chainOfOrders o).row j) +
        c (insideLabel hm x) - c (outsideLabel hm y) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hj
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := hj'
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - (j + 1)).toNat
  have hk : ((b.K : ℤ) + (j + 1)).toNat = k + 1 := by omega
  have hl : ((b.g : ℤ) - j).toNat = l + 1 := by omega
  have hkm : k < b.m := by omega
  have hlN : l < b.N := by omega
  refine ⟨o.1 ⟨k, hkm⟩, o.2 ⟨l, hlN⟩, ?_⟩
  have hx : o.1 ⟨k, hkm⟩ ∉ orderedPrefix o.1 k := by simp [orderedPrefix_mem]
  have hy : o.2 ⟨l, hlN⟩ ∉ orderedPrefix o.2 l := by simp [orderedPrefix_mem]
  rw [chain_score hm, chain_score hm, hk, hl, orderedPrefix_succ o.1 hkm,
    orderedPrefix_succ o.2 hlN, sum_insert hx, sum_insert hy]
  ring

/-- Coefficient bounds of Theorem 20.1 that are used along chains. -/
def StepBounds (b : Split a) (q : PrecisionScore a.n) (C : ℝ) : Prop :=
  (∀ x, |q.coeff x| ≤ C) ∧
  ∀ x y : Fin a.n, x.val < b.m → b.m ≤ y.val → q.coeff x - q.coeff y ≤ 1

/-- §29 (ii): the residual does not increase along a chain, and each
step changes it by at most `2 C + 1`. -/
theorem residual_step (hm : b.m ≤ a.n) {q : PrecisionScore a.n} {C : ℝ}
    (hq : StepBounds b q C) (o : ChainOrders b) {j : ℤ}
    (hj : Feasible b j) (hj' : Feasible b (j + 1)) :
    q.residual b ((chainOfOrders o).row (j + 1)) ≤ q.residual b ((chainOfOrders o).row j) ∧
    q.residual b ((chainOfOrders o).row j) - (C + C + 1) ≤
      q.residual b ((chainOfOrders o).row (j + 1)) := by
  obtain ⟨x, y, h⟩ := chain_score_step hm o q.coeff hj hj'
  unfold PrecisionScore.residual
  rw [h, chain_offset hm o hj, chain_offset hm o hj']
  have h₁ := hq.2 (insideLabel hm x) (outsideLabel hm y) x.isLt (Nat.le_add_right _ _)
  have h₂ := abs_le.mp (hq.1 (insideLabel hm x))
  have h₃ := abs_le.mp (hq.1 (outsideLabel hm y))
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The iterated form of `residual_step`. -/
theorem residual_between (hm : b.m ≤ a.n) {q : PrecisionScore a.n} {C : ℝ}
    (hq : StepBounds b q C) (o : ChainOrders b) {i : ℤ} (l : ℕ)
    (hi : Feasible b i) (hl : Feasible b (i + l)) :
    q.residual b ((chainOfOrders o).row (i + l)) ≤ q.residual b ((chainOfOrders o).row i) ∧
    q.residual b ((chainOfOrders o).row i) - l * (C + C + 1) ≤
      q.residual b ((chainOfOrders o).row (i + l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hmid : Feasible b (i + l) :=
      Feasible.of_mem_Icc hi hl (by omega) (by push_cast; omega)
    have he : i + ((l + 1 : ℕ) : ℤ) = i + (l : ℤ) + 1 := by push_cast; ring
    rw [he] at hl ⊢
    obtain ⟨h₁, h₂⟩ := ih hmid
    obtain ⟨h₃, h₄⟩ := residual_step hm hq o hmid hl
    push_cast
    exact ⟨h₃.trans h₁, by linarith⟩

end WindowShort
