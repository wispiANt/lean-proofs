module

public import Joined.PrescribedArrangement
public import Joined.SmallEntropyCompletion

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
/-- Select the rows and disjoint targets in the short-tail experiment,
with the two conclusions needed by the complement repair. -/
theorem prescribed_short_target_witness {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (h k l u v k' l' : ℕ) (hku : k ≤ u) (hlv : l ≤ v)
    (hU : h*u ≤ b.m) (hV : h*v ≤ b.N) (hh : 0 < h)
    (p : RowPair b.m b.N → ℝ) (R C : ℝ) (hP : PrescribedPool b.m b.N k l u v R C p)
    (hK : h*k+k' ≤ b.m) (hL : h*l+l' ≤ b.N)
    (D : Finset (RowPair b.m b.N)) (r τ budget : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hLost : (h : ℝ) * (C * (1 + cost (productSlice b.m b.N k l) p / Real.log R)) ≤ r / 10000)
    (hCost : (h : ℝ) * (5 * cost (productSlice b.m b.N k l) p) ≤ budget)
    (hδ : density (productSlice b.m b.N k' l') (· ∉ D) +
      2 * Real.sqrt (max ((k' : ℝ) / (b.m - h*k : ℕ)) ((l' : ℝ) / (b.N - h*l : ℕ)) * budget) ≤ τ) :
    ∃ X Y : Fin h → RowPair b.m b.N,
      (∀ i, X i ∈ productSlice b.m b.N k l ∧ Y i ∈ productSlice b.m b.N k l ∧ 0 < p (X i)) ∧
      (∀ i j, i ≠ j → PartDisjoint (Y i) (Y j)) ∧
      ∑ i : Fin h, ((((Y i).1 \ (X i).1).card : ℝ) + (((Y i).2 \ (X i).2).card : ℝ)) ≤ r / 2000 ∧
      density ((productSlice b.m b.N k' l').filter (PartDisjoint (pairTargetUnion Y))) (· ∉ D) ≤ 5*τ := by
  classical
  obtain ⟨S,w,hW,hSupp,hDis,hLsum,hMap,_,hCost'⟩ :=
    prescribed_disjoint_arrangement b hm h k l u v hku hlv hU hV hh p R C hP
  let F (X : Fin h → RowPair b.m b.N × RowPair b.m b.N) : RowPair b.m b.N :=
    pairTargetUnion fun i => (X i).2
  let loss (X : Fin h → RowPair b.m b.N × RowPair b.m b.N) : ℝ :=
    ∑ i : Fin h, ((((X i).1.1 \ (X i).2.1).card : ℝ) + (((X i).1.2 \ (X i).2.2).card : ℝ))
  have hLn : ∀ X ∈ S, 0 ≤ loss X := fun X _ => sum_nonneg fun i _ => by positivity
  obtain ⟨X,hX,_,hL,hD⟩ := select_short_target_complement S w loss F hMap hW hLn hK hL D r τ budget hr hτ
    (hLsum.trans hLost) (hCost'.trans hCost) hδ
  refine ⟨fun i => (X i).1, fun i => (X i).2, hSupp X hX, hDis X hX, ?_, hD⟩
  have hsame {n : ℕ} {A B : Row n} (h : A.card = B.card) :
      (B \ A).card = (A \ B).card := by
    rw [card_sdiff, card_sdiff, inter_comm B A, h]
  refine Eq.trans_le ?_ hL
  apply sum_congr rfl
  intro i _
  obtain ⟨hXi,hYi,_⟩ := hSupp X hX i
  obtain ⟨hX₁,hX₂⟩ := mem_product.mp hXi
  obtain ⟨hY₁,hY₂⟩ := mem_product.mp hYi
  have h₁ := (mem_powersetCard.mp hX₁).2.trans (mem_powersetCard.mp hY₁).2.symm
  have h₂ := (mem_powersetCard.mp hX₂).2.trans (mem_powersetCard.mp hY₂).2.symm
  simp [loss, hsame h₁, hsame h₂]

end WindowRanks
