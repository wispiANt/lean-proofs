module

public import Joined.Tree.FirstGroup
public import Joined.Tree.OrderChains

@[expose] public section

open Finset Window

namespace WindowTree

/-- A contiguous block of an order, starting after the labels already
used by the first child. -/
def orderInterval {m n : ℕ} (σ : Fin m ↪ Fin n) (start len : ℕ) : Row n :=
  (univ.filter fun i : Fin m => start ≤ i.val ∧ i.val < start + len).map σ

theorem orderPrefix_interval {m n : ℕ} (σ : Fin m ↪ Fin n) (a b : ℕ) :
    orderPrefix σ a ∪ orderInterval σ a b = orderPrefix σ (a+b) ∧
      Disjoint (orderPrefix σ a) (orderInterval σ a b) := by
  constructor
  · rw [orderPrefix, orderInterval, orderPrefix, ← map_union]
    congr 1
    ext j
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · rw [orderPrefix, orderInterval, disjoint_map]
    exact disjoint_left.mpr (fun _ hx hy => (not_le_of_gt (mem_filter.mp hx).2)
      (mem_filter.mp hy).2.1)

/-- Reading the second pair of blocks directly after the first produces
disjoint children and the parent prefix pool at their summed offset. -/
theorem greedy_blocks_join {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hdis : Disjoint (univ.map σ) (univ.map τ)) (a b c d : ℕ) :
    let P := orderPrefix σ a ∪ orderPrefix τ b
    let Q := orderInterval σ a c ∪ orderInterval τ b d
    Disjoint P Q ∧ P ∪ Q = orderPrefix σ (a+c) ∪ orderPrefix τ (b+d) := by
  intro P Q
  have hs := orderPrefix_interval σ a c
  have ht := orderPrefix_interval τ b d
  constructor
  · change Disjoint (orderPrefix σ a ∪ orderPrefix τ b) (orderInterval σ a c ∪ orderInterval τ b d)
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hs.2, hdis.mono ?_ ?_⟩,⟨hdis.symm.mono ?_ ?_, ht.2⟩⟩ <;>
      exact map_subset_map.mpr (subset_univ _)
  · change (orderPrefix σ a ∪ orderPrefix τ b) ∪
      (orderInterval σ a c ∪ orderInterval τ b d) = _
    rw [union_union_union_comm,hs.1,ht.1]

/-- Greedy success below the first completed group is a parent success.
At the first completed group it either certifies the completed test
or has used enough artificial bottom rank to reach the bad-pool offset. -/
theorem greedy_first_completed_group {n a b d K L M budget : ℕ} {D : Family n}
    {I P Q : Row n} (hL : L ≤ K) (hM : M ≤ K)
    (hclip : (M : ℤ) ≥ (2*(a+b)-1 : ℤ)*L)
    (hd : Disjoint P Q)
    (hP : clippedPartition D I a d (K-M) (K+L) P)
    (hQ : clippedPartition D I b d (K-M) (K+L) Q) :
    upperRankRepair D I (a+b) d (K+L) budget (P ∪ Q) ∨
    ((P ∪ Q) ∩ I).card ≤ (a+b)*(K-L) := by
  rcases clippedPartition_completed_or_low
    (budget := budget) (clippedPartition_merge hd hP hQ) with h | h
  · exact Or.inl h
  · right
    by_cases hab : 0 < a+b
    · have hh : K-M+(a+b-1)*(K+L) ≤ (a+b)*(K-L) := by
        have hcL : ((K-L : ℕ) : ℤ) = (K : ℤ)-L := Int.ofNat_sub hL
        have hcM : ((K-M : ℕ) : ℤ) = (K : ℤ)-M := Int.ofNat_sub hM
        have hcAB : ((a+b-1 : ℕ) : ℤ) = (a : ℤ)+b-1 := by
          rw [Int.ofNat_sub hab, Nat.cast_add]; rfl
        apply Int.ofNat_le.mp
        push_cast [hcL,hcM,hcAB]
        nlinarith
      exact h.trans hh
    · have hz : a+b ≤ 0 := not_lt.mp hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      obtain ⟨X,hX,_,_⟩ := hP
      obtain ⟨Y,hY,_,_⟩ := hQ
      have hP' : P = ∅ := by rw [← hX]; subst a; simp
      have hQ' : Q = ∅ := by rw [← hY]; subst b; simp
      rw [hP',hQ']
      simp

end WindowTree
