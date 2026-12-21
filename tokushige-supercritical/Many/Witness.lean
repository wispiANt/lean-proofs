module

public import Many.Core

@[expose] public section


open Finset
namespace EF
variable {n r t d i : ℕ} {p : ℝ}

lemma initial_card (h : i ≤ n) : (initial n i).card = i := by
  suffices (initial n i).card = (univ : Finset (Fin i)).card by simpa using this
  apply card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin i))
  · intros; simp
  · intro x _ y _ he
    exact Fin.ext (congrArg (@Fin.val i) he)
  · intro y _
    exact ⟨⟨y.val, y.isLt.trans_le h⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩

lemma form (hr : 0 < r) (h : t+r*i ≤ n) : Shape r t i (G n r t i) := by
  refine ⟨_, initial_card h, ?_⟩
  ext X
  simp only [G, omissions, mem_filter, mem_univ, true_and]
  have := card_inter_add_card_sdiff (initial n (t+r*i)) X
  rw [initial_card h, inter_comm] at this
  rw [Nat.sub_mul, one_mul]
  have := Nat.mul_le_mul_right i hr
  omega

theorem feasible (n r t d : ℕ) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d)
    (hn : n = r*d+t-1) : admissible r t (H n r d) := by
  have hrd := Nat.mul_pos hr hd
  apply (cross_iff (by omega : t ≤ n) _).mpr
  intro X hx
  have h (i) : (X i).card < d ∨ (X i).card = d ∧ X i ⊆ initial n (r*d-1) := by
    simpa [H] using hx i
  by_cases he : ∃ i, (X i).card < d
  · have hh : (∑ i, (X i).card) < ∑ _ : Fin r, d :=
      sum_lt_sum (fun i _ => (h i).elim Nat.le_of_lt fun e => e.1.le)
        (he.imp fun _ hi => ⟨mem_univ _, hi⟩)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact card_biUnion_le.trans (by omega)
  · have sub : univ.biUnion X ⊆ initial n (r*d-1) := by
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact ((h i).resolve_left (fun hi => he ⟨i,hi⟩)).2 hi
    exact (card_le_card sub).trans (by rw [initial_card (by omega)]; omega)

theorem overlong (n r t d i : ℕ) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d)
    (hn : n = r*d+t-1) (hi : d ≤ i) : G n r t i ⊆ G n r t (d-1) := by
  have hrd := Nat.mul_pos hr hd
  obtain ⟨C,_,e⟩ := form hr (show t+r*(d-1) ≤ n by rw [Nat.mul_sub, mul_one]; omega)
  rw [e]
  intro X hx
  have hm := (mem_filter.mp hx).2.trans (card_le_card inter_subset_left)
  have hh := Nat.mul_le_mul_left (r-1) hi
  rw [Nat.sub_mul, one_mul] at hh
  refine mem_filter.mpr ⟨mem_univ _, (card_le_card (show C \ X ⊆ Xᶜ from
    fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)).trans ?_⟩
  rw [card_compl, Fintype.card_fin]
  omega

lemma hMass (hp : 0 < p) (hd : 0 < d) (h : r*d-1 ≤ n) :
    μ p (H n r d) = p^n * (S (odds p) n (d-1) +
      ((r*d-1).choose d : ℝ) * odds p ^ d) := by
  let C := initial n (r*d-1)
  have eq : dual (H n r d) = low univ (d-1) ∪ C.powersetCard d := by
    ext X
    simp only [mem_dual,H,mem_filter,mem_univ,compl_compl,true_and,mem_union,
      mem_low,subset_univ,mem_powersetCard,C]
    rw [@and_comm (X ⊆ _) _]
    rw [show X.card ≤ d-1 ↔ X.card < d by omega]
  have dis : Disjoint (low (univ : PointSet n) (d-1)) (C.powersetCard d) := by
    refine disjoint_left.mpr fun X hl hc => ?_
    have := (mem_low.mp hl).2
    have := (mem_powersetCard.mp hc).2
    omega
  rw [measure_dual hp, eq, weight, sum_union dis, ← weight, weight_low, card_univ,
    Fintype.card_fin]
  congr 2
  calc
    _ = ∑ _X ∈ C.powersetCard d, odds p ^ d :=
      sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]
    _ = _ := by simp [C, initial_card h]

lemma monoMass (hp : 0 < p) (hu : p < 1) {A B : Family n} (h : A ⊆ B) :
    μ p A ≤ μ p B := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by
  have : 0 < 1-p := by linarith
  positivity

theorem witnessSix (i : ℕ) : μ (5/6) (G 6 3 1 i) < μ (5/6) (H 6 3 2) := by
  have small (j : ℕ) (hj : j ≤ 1) : μ (5/6) (G 6 3 1 j) < μ (5/6) (H 6 3 2) := by
    rw [(form (by decide : 0 < 3) (by omega : 1+3*j ≤ 6)).measure (by norm_num),
      hMass (by norm_num) (by decide) (by decide)]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> norm_num [single, S, odds, sum_range_succ, Nat.choose]
  by_cases h : i ≤ 1
  · exact small i h
  exact lt_of_le_of_lt (monoMass (by norm_num) (by norm_num)
    (overlong 6 3 1 2 i (by decide) (by decide) (by decide) rfl (by omega))) (small 1 le_rfl)
set_option maxRecDepth 10000
theorem witnessEleven (i : ℕ) : μ (24/25) (G 11 5 2 i) < μ (24/25) (H 11 5 2) := by
  have small (j : ℕ) (hj : j ≤ 1) : μ (24/25) (G 11 5 2 j) < μ (24/25) (H 11 5 2) := by
    rw [(form (by decide : 0 < 5) (by omega : 2+5*j ≤ 11)).measure (by norm_num),
      hMass (by norm_num) (by decide) (by decide)]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> norm_num [single, S, odds, sum_range_succ, Nat.choose]
  by_cases h : i ≤ 1
  · exact small i h
  exact lt_of_le_of_lt (monoMass (by norm_num) (by norm_num)
    (overlong 11 5 2 2 i (by decide) (by decide) (by decide) rfl (by omega))) (small 1 le_rfl)

theorem refutation : ¬ conjecture := by
  intro h
  obtain ⟨i,⟨_,bound⟩,_⟩ := h 11 5 2 (by decide) (by decide) (by decide) (24/25)
    (by norm_num) (by norm_num)
  exact (witnessEleven i).not_ge (bound _ (feasible 11 5 2 2 (by decide)
    (by decide) (by decide) rfl))

end EF
