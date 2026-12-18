module

public import EF.Divisible

@[expose] public section

open Finset
namespace EF
variable {n r t : ℕ}

private theorem cap_le {C : PointSet n} {a b : ℕ} (ha : a ≤ C.card)
    (he : ball C a = ball C b) : a ≤ b := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq ha
  have h : A ∈ ball C a := mem_ball.mpr (by rw [inter_eq_left.mpr hA,hc])
  rwa [he,mem_ball,inter_eq_left.mpr hA,hc] at h

theorem constant_block (hr : 0 < r) (ht : t ≤ n) {l : ℕ} (hl : l ≤ n-t)
    {F : Family n} (h : Block t l (fun _ : Fin r => F)) :
    ∃ a, r*a ≤ n-t ∧ Shape r t a F := by
  obtain ⟨C,hC,a,ha,hf⟩ := h
  have small (i) : a i ≤ C.card := by
    have he := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ha.1
    omega
  let j : Fin r := ⟨0,hr⟩
  have eq (i) : a i = a j := by
    have he : ball C (a i) = ball C (a j) := by simpa using congrArg dual ((hf i).symm.trans (hf j))
    exact le_antisymm (cap_le (small i) he) (cap_le (small j) he.symm)
  have he : r*a j = n-t-l := by
    calc
      _ = ∑ _i : Fin r, a j := by simp
      _ = ∑ i, a i := sum_congr rfl fun i _ => (eq i).symm
      _ = _ := ha.1
  exact ⟨a j,by omega,C,by omega,hf j⟩

theorem diagonal_divisible (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hm : r ∣ (n-t)) :
    Diagonal r n t := by
  intro G _ _ h
  have hc : Cross t (fun _ : Fin r => dual G) := (cross_iff hn _).mpr (by simpa using h)
  obtain ⟨le,eq⟩ := (product_theorem r n t hr ht hn).2 _ hc
  rw [prod_const,card_dual,card_univ,Fintype.card_fin] at le eq
  have hmax := Steps.maximum_le hr ht hn hm
  constructor
  · exact le_of_not_gt fun hh => (Nat.pow_lt_pow_left hh (by omega : r ≠ 0)).not_ge (le.trans hmax)
  intro hg
  obtain ⟨l,hl,_,hb⟩ := eq.mp (le.antisymm (by rwa [hg]))
  obtain ⟨a,ha,hs⟩ := constant_block (by omega) hn hl hb
  refine ⟨a,ha,hs.card.symm.trans ((card_dual G).trans hg),?_⟩
  obtain ⟨C,hC,he⟩ := hs
  exact ⟨C,hC,by simpa using congrArg dual he⟩

/-- Sharp single-family Erdős–Frankl theorem, allowing repetitions. -/
theorem single_theorem : SingleTheorem :=
  single_of_divisible fun _ _ _ hr ht hn hm => diagonal_divisible (by omega) ht hn hm
end EF
