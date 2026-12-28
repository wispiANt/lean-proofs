module

public import Joined.Long.StopFields

@[expose] public section

/-! Recovery of the masked time by the fields of §33.5. `first_stop_error` bounds the mean
of the error term, so the gain is the only quantity of the trial that remains. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} (b : Split a)

open Classical in
/-- The comparison of the trial probability with the second row at an aggregate `(A, B)` and a
stop with row `X` of offset `i`. It is counted where the local cutoffs do not vanish. -/
noncomputable def stopDefect (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P R : ℝ) (χ : ℝ → ℝ)
    (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop) (z i : ℤ) (X : Row a.n) (A : Row b.m)
    (B : Row b.N) : ℝ :=
  if |score c X / P| ≤ 1 ∧ χ (z / R) ≠ 0 ∧ χ (score c (rankPairRow b hm (A, B)) / P) ≠ 0 then
    |p z (rankPairRow b hm (A, B)) - (if test (z - i) (rankPairRow b hm (A, B) \ X) then 1 else 0)|
  else 0

/-- The mean of the local cutoff over the second rows of offset `l`. -/
noncomputable def localMass (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P : ℝ) (χ : ℝ → ℝ)
    (o : ChainOrders b) (i l : ℤ) : ℝ :=
  𝔼 Y ∈ secondRows b o i l,
    χ (score c ((chainOfOrders o).row i) / P + score c (secondRow b hm Y) / P)

/-- The total defect at the stop `i` of the order `o`. -/
noncomputable def totalDefect (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P R : ℝ) (χ : ℝ → ℝ) (N : ℕ)
    (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop) (o : ChainOrders b) (i : ℤ) : ℝ :=
  ∑ z ∈ Icc (-(N : ℤ)) N,
    𝔼 A ∈ hiddenPartRows .contains (2 * (b.K : ℤ) + z).toNat
        (orderedPrefix o.1 ((b.K : ℤ) + i).toNat),
      𝔼 B ∈ hiddenPartRows .contains (2 * (b.g : ℤ) - z).toNat
        (orderedPrefix o.2 ((b.g : ℤ) - i).toNat),
        stopDefect b hm c P R χ p test z i ((chainOfOrders o).row i) A B

/-- **Recovery at the first stop, for each order.** Where the local mass is close to `d (x)` and
`d (x)` is at least one half, the fields return the masked time of the offset up to a
relative error and twice the total defect. -/
theorem stop_recovery (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) {P R : ℝ} {χ β d : ℝ → ℝ} {I : ℤ → ℝ}
    (N : ℕ) (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop) (o : ChainOrders b) (i : ℤ)
    (hI : Antitone I) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hroom : ∀ z ∈ Icc (-(N : ℤ)) N, StopRoom b i z)
    (hmask : ∀ z : ℤ, χ (z / R) ≠ 0 → |z| + |i| ≤ N) {ε : ℝ}
    (hx : |score c ((chainOfOrders o).row i) / P| ≤ 1)
    (hβ : β (score c ((chainOfOrders o).row i) / P) = 1)
    (hd : 1 / 2 ≤ d (score c ((chainOfOrders o).row i) / P))
    (hmass : ∀ z ∈ Icc (-(N : ℤ)) N,
      |localMass b hm c P χ o i (z - i) - d (score c ((chainOfOrders o).row i) / P)| ≤ ε) :
    let τ := maskedTime (fun z => χ (z / R)) I N i
    |(stopFields b c P R χ I N p test).value b c P R χ (localReciprocal β d)
        ((chainOfOrders o).row i) - τ| ≤
      2 * (ε * |τ| + totalDefect b hm c P R χ N p test o i) := by
  classical
  intro τ
  set X := (chainOfOrders o).row i with hX
  have hroom0 := hroom 0 (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [stop_fields_value b hm c I N p test o i (fun z hz _ => hroom z hz) hmask hroom0.inside]
  refine local_reciprocal_recovers hβ hd ?_
  refine (stop_value (fun z => secondRows b o i (z - i)) hI (fun z => (hχ _).1)
    (fun _ Y => χ (score c X / P + score c (secondRow b hm Y) / P))
    (fun z Y => p z (X ∪ secondRow b hm Y))
    (fun z Y => if test (z - i) (secondRow b hm Y) then 1 else 0) (fun _ _ => (hχ _).1) i
    hmass).trans ?_
  refine add_le_add le_rfl (sum_le_sum fun z hz => ?_)
  rw [superset_average b hm o (hroom z hz)
    fun A B => stopDefect b hm c P R χ p test z i X A B]
  refine expect_le_expect fun Y hY => ?_
  have hdis : Disjoint X (secondRow b hm Y) := second_row_disjoint b hm hY
  have e : rankPairRow b hm (orderedPrefix o.1 ((b.K : ℤ) + i).toNat ∪ Y.1,
      orderedPrefix o.2 ((b.g : ℤ) - i).toNat ∪ Y.2) = X ∪ secondRow b hm Y := by
    rw [hX, chain_row_as_rank_pair hm]; exact rank_pair_union b hm (_, _) Y
  unfold stopDefect
  rw [e, union_sdiff_cancel_left hdis, score_disjoint_union c hdis, add_div]
  set v := |p z (X ∪ secondRow b hm Y) - (if test (z - i) (secondRow b hm Y) then (1:ℝ) else 0)|
  have hv : 0 ≤ v := abs_nonneg _
  by_cases h1 : χ (z / R) = 0
  · rw [h1, zero_mul, zero_mul]; split_ifs <;> first | exact hv | exact le_rfl
  by_cases h2 : χ (score c X / P + score c (secondRow b hm Y) / P) = 0
  · rw [h2, mul_zero, zero_mul]; split_ifs <;> first | exact hv | exact le_rfl
  rw [ite_eq_left ⟨hx, h1, h2⟩]
  exact mul_le_of_le_one_left hv (mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2)

/-- The aggregate row of offset `z` in the order `o`: the first `2K + z` labels inside and the
first `2g - z` labels outside. -/
noncomputable def aggregateRow (hm : b.m ≤ a.n) (o : ChainOrders b) (z : ℤ) : Row a.n :=
  rankPairRow b hm (orderedPrefix o.1 (2 * (b.K : ℤ) + z).toNat,
    orderedPrefix o.2 (2 * (b.g : ℤ) - z).toNat)

open Classical in
/-- The trial probability `p_z` of an aggregate row. Among all orders with this aggregate the
first row stops at its cutoff and the second row is the rest. The weight is `h` of the
contrast, with the uniform law if its mean is below one half. -/
noncomputable def trialProbability {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (u : Fin f.count)
    (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P : ℝ) (h : ℝ → ℝ) (test : ℤ → Row a.n → Prop) (z : ℤ)
    (A : Row a.n) : ℝ :=
  let X (o : ChainOrders b) := (chainOfOrders o).row (f.cutoff o u)
  splitProbability (univ.filter fun o : ChainOrders b => aggregateRow b hm o z = A)
    (fun o => h (score c (X o) / P - score c (aggregateRow b hm o z \ X o) / P))
    fun o => test (z - f.cutoff o u) (A \ X o)

/-- Orders whose stop is at most `H` in absolute value stay in the room of the aggregates. -/
structure TrialRoom (H N : ℕ) : Prop where
  small : 2 * (N + H) ≤ b.K ∧ N + H ≤ b.g
  inside : 2 * b.K + N ≤ b.m
  outside : 2 * b.g + N ≤ b.N
  pos : 4 ≤ b.K

theorem chain_row_subset_aggregate (hm : b.m ≤ a.n) (o : ChainOrders b) {i z : ℤ}
    (h1 : (b.K : ℤ) + i ≤ 2 * b.K + z) (h2 : (b.g : ℤ) - i ≤ 2 * b.g - z) :
    (chainOfOrders o).row i ⊆ aggregateRow b hm o z := by
  rw [chain_row_as_rank_pair hm, aggregateRow, rankPairRow_subset_iff]
  constructor <;> intro x hx <;> rw [orderedPrefix_mem] at hx ⊢ <;> omega

open Classical in
/-- **The mean defect at the first stop** is at most a multiple of the gain, up to `O(1/K)`
for each pair of offsets. Only the gain of the trial occurs on the right. The stops lie in `[-H, H]`,
and only those in `[-J, J]` are counted. -/
theorem total_defect_mean {M : ℕ} {L : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (hf : f.Valid) (hML : -(M : ℤ) ≤ L) (u : Fin f.count) {H N J : ℕ} (hJH : J ≤ H)
    (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ)) (hroom : TrialRoom b H N) (coeff : Fin a.n → ℝ)
    {P R : ℝ} {χ h : ℝ → ℝ} (hχ : ∀ x, χ x ≠ 0 → |x| ≤ 2) (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hlow : ∀ t, |t| ≤ 4 → c ≤ h t) (test : ℤ → Row a.n → Prop) :
    let p := trialProbability b f u hm coeff P h test
    (𝔼 o : ChainOrders b, if |f.cutoff o u| ≤ (J : ℤ) then
        totalDefect b hm coeff P R χ N p test o (f.cutoff o u) else 0) ≤
      8 / c * (∑ z ∈ Icc (-(N : ℤ)) N, 𝔼 o : ChainOrders b,
        p z (aggregateRow b hm o z) * (1 - p z (aggregateRow b hm o z))) +
      2 * (2 * N + 1) * (2 * J + 1) / b.K := by
  intro p
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hroom
  have hp (z : ℤ) (A : Row b.m) (B : Row b.N) : p z (rankPairRow b hm (A, B)) =
      splitProbability (splitsOf b (2 * (b.K : ℤ) + z).toNat (2 * (b.g : ℤ) - z).toNat A B)
        (fun o => h (score coeff ((chainOfOrders o).row (f.cutoff o u)) / P -
          score coeff (aggregateRow b hm o z \ (chainOfOrders o).row (f.cutoff o u)) / P))
        fun o => test (z - f.cutoff o u)
          (rankPairRow b hm (A, B) \ (chainOfOrders o).row (f.cutoff o u)) := by
    have e : (univ.filter fun o : ChainOrders b => aggregateRow b hm o z = rankPairRow b hm (A, B)) =
        splitsOf b (2 * (b.K : ℤ) + z).toNat (2 * (b.g : ℤ) - z).toNat A B := by
      ext o
      unfold splitsOf
      rw [mem_filter, mem_filter, aggregateRow, (rankPairRow_injective b hm).eq_iff, Prod.mk.injEq]
    change splitProbability _ _ _ = _
    rw [e]
  have key := first_stop_error hm f hf hML u H J hcut (Icc (-(N : ℤ)) N)
    (fun z => (2 * (b.K : ℤ) + z).toNat) (fun z => (2 * (b.g : ℤ) - z).toNat)
    (fun z hz i hi => by
      have h1 := mem_Icc.mp hz
      have h2 := abs_le.mp hi
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    (fun z i X A B => |i| ≤ (J : ℤ) ∧ |score coeff X / P| ≤ 1 ∧ χ (z / R) ≠ 0 ∧
      χ (score coeff (rankPairRow b hm (A, B)) / P) ≠ 0)
    (fun z i X A B => test (z - i) (rankPairRow b hm (A, B) \ X))
    (fun _ _ _ _ _ h => h.1)
    (fun z o => h (score coeff ((chainOfOrders o).row (f.cutoff o u)) / P -
      score coeff (aggregateRow b hm o z \ (chainOfOrders o).row (f.cutoff o u)) / P))
    (fun _ _ => hh _) hc hc1 (fun z hz o ho => by
      obtain ⟨-, g1, -, g3⟩ := ho
      have h1 := mem_Icc.mp hz
      have h2 := abs_le.mp (hcut o)
      have hsub : (chainOfOrders o).row (f.cutoff o u) ⊆ aggregateRow b hm o z :=
        chain_row_subset_aggregate b hm o (by omega) (by omega)
      have h3 : score coeff (aggregateRow b hm o z \ (chainOfOrders o).row (f.cutoff o u)) =
          score coeff (aggregateRow b hm o z) - score coeff ((chainOfOrders o).row (f.cutoff o u)) :=
        eq_sub_of_add_eq (sum_sdiff hsub)
      have h4 := abs_le.mp (hχ _ g3)
      have h5 := abs_le.mp g1
      change -2 ≤ score coeff (aggregateRow b hm o z) / P ∧
        score coeff (aggregateRow b hm o z) / P ≤ 2 at h4
      refine hlow _ ?_
      rw [h3, sub_div, abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2])
  dsimp only at key
  simp only [← hp] at key
  refine le_trans (expect_le_expect fun o _ => ?_) (key.trans (add_le_add le_rfl ?_))
  · by_cases hJ : |f.cutoff o u| ≤ (J : ℤ)
    · rw [if_pos hJ]
      refine le_of_eq (sum_congr rfl fun z _ => expect_congr rfl fun A _ => expect_congr rfl fun B _ => ?_)
      unfold stopDefect
      simp only [hJ, true_and]
    · rw [if_neg hJ]
      exact sum_nonneg fun z _ => expect_nonneg fun A _ => expect_nonneg fun B _ => by
        split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  have hK : (0:ℝ) < b.K := by exact_mod_cast (show 0 < b.K by omega)
  have hterm (z : ℤ) (hz : z ∈ Icc (-(N : ℤ)) N) (i : ℤ) (hi : i ∈ Icc (-(J : ℤ)) J) :
      1 / (((2 * (b.K : ℤ) + z).toNat - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) ≤ 2 / b.K := by
    have h1 := mem_Icc.mp hz
    have h2 := mem_Icc.mp hi
    have h3 : b.K ≤ 2 * ((2 * (b.K : ℤ) + z).toNat - ((b.K : ℤ) + i).toNat) := by omega
    have h4 : (b.K : ℝ) ≤ 2 * (((2 * (b.K : ℤ) + z).toNat - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [div_le_div_iff₀ (by linarith) hK]; linarith
  refine (sum_le_sum fun z hz => sum_le_sum fun i hi => hterm z hz i hi).trans_eq ?_
  have hcard (n : ℕ) : ((Icc (-(n : ℤ)) n).card : ℝ) = 2 * n + 1 := by
    rw [Int.card_Icc]
    have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [this]; push_cast; ring
  simp only [sum_const, nsmul_eq_mul, hcard]
  ring

end WindowLong
