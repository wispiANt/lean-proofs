module

public import Joined.ChainInsertion
public import Joined.ClippedCutoff
public import Joined.Long.StopSlice
public import Joined.RoundingActualUniformControls
public import Joined.RoundingPartGeometry

@[expose] public section

/-! The first stop of §33.5 for the chain. On the left the other row is disjoint from the
row at the stop and otherwise independent. On the right it is read from the same order, as
in a trial. Estimate (6) then bounds the right side by the gain. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

section trial
variable {Ω : Type*}

open Classical in
/-- Success probability of a trial on the finite set `S` of splits: the law is weighted by
`w` if the mean weight is at least one half, and uniform otherwise. -/
noncomputable def splitProbability (S : Finset Ω) (w : Ω → ℝ) (pass : Ω → Prop) : ℝ :=
  let d := ∑ ω ∈ S, (S.card : ℝ)⁻¹ * w ω
  ∑ ω ∈ S, (if 1 / 2 ≤ d then (S.card : ℝ)⁻¹ * w ω / d else (S.card : ℝ)⁻¹) *
    (if pass ω then 1 else 0)

open Classical in
/-- Estimate (6) on one aggregate. -/
theorem split_error (S : Finset Ω) (hS : S.Nonempty) (w : Ω → ℝ) (near pass : Ω → Prop) {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hw : ∀ ω ∈ S, w ω ∈ Set.Icc (0:ℝ) 2)
    (hlow : ∀ ω ∈ S, near ω → c ≤ w ω) :
    𝔼 ω ∈ S, (if near ω then |splitProbability S w pass - (if pass ω then 1 else 0)| else 0) ≤
      4 / c * (splitProbability S w pass * (1 - splitProbability S w pass)) := by
  have hcard : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have h := ordinary_split_error S (S.filter near) (filter_subset _ _) (fun _ => (S.card : ℝ)⁻¹) w
    pass hc hc' (fun _ _ => by positivity) (by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    (fun ω hω => (hw ω hω).1) (fun ω hω => (hw ω hω).2)
    (fun ω hω => hlow ω (mem_filter.mp hω).1 (mem_filter.mp hω).2)
  refine le_trans (le_of_eq ?_) h
  rw [expect_eq_sum_div_card, sum_filter, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_ite, mul_zero]
  rfl

theorem split_probability_mem (S : Finset Ω) (hS : S.Nonempty) (w : Ω → ℝ) (pass : Ω → Prop)
    (hw : ∀ ω ∈ S, 0 ≤ w ω) : splitProbability S w pass ∈ Set.Icc (0:ℝ) 1 := by
  classical
  have hcard : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  unfold splitProbability
  dsimp only
  set d := ∑ ω ∈ S, (S.card : ℝ)⁻¹ * w ω with hd
  have h0 (ω) (hω : ω ∈ S) : 0 ≤ (if 1 / 2 ≤ d then (S.card : ℝ)⁻¹ * w ω / d else (S.card : ℝ)⁻¹) := by
    split_ifs with h
    · exact div_nonneg (mul_nonneg (by positivity) (hw ω hω)) (by linarith)
    · positivity
  have h1 : ∑ ω ∈ S, (if 1 / 2 ≤ d then (S.card : ℝ)⁻¹ * w ω / d else (S.card : ℝ)⁻¹) = 1 := by
    split_ifs with h
    · rw [← sum_div]; exact div_self (by rw [← hd]; linarith)
    · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  refine ⟨sum_nonneg fun ω hω => mul_nonneg (h0 ω hω) (by split_ifs <;> norm_num), ?_⟩
  refine (sum_le_sum fun ω hω => ?_).trans h1.le
  exact mul_le_of_le_one_right (h0 ω hω) (by split_ifs <;> norm_num)

end trial

variable {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}

/-- Whether the clipped chain stops at offset `i`, given its rows at `i` and `i + 1`. -/
def StopsAt (f : PrivateRankTests b M L) (u : Fin f.count) (i : ℤ) (X X' : Row a.n) : Prop :=
  (i = -(M : ℤ) ∨ f.test u i X = true) ∧ ¬ f.test u (i + 1) X' = true

theorem cutoff_eq_iff (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b)
    (u : Fin f.count) {i : ℤ} (hi : -(M : ℤ) ≤ i) (hlow : -(M : ℤ) ≤ f.cutoff o u) :
    f.cutoff o u = i ↔ StopsAt f u i ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) := by
  unfold StopsAt
  rw [← clipped_chain_survival f hf o u (i+1) (by omega)]
  rcases hi.eq_or_lt with h | h
  · subst h; constructor
    · intro h; exact ⟨Or.inl rfl, by omega⟩
    · rintro ⟨-, h⟩; omega
  · rw [← clipped_chain_survival f hf o u i h]
    constructor
    · intro h; exact ⟨Or.inr (by omega), by omega⟩
    · rintro ⟨h1 | h1, h2⟩ <;> omega

open Classical in
/-- One offset of the stop and one aggregate with `l` labels inside and `t` outside. -/
theorem stop_offset_le (hm : b.m ≤ a.n) (Q : Row a.n → Row a.n → Prop) (i : ℤ)
    (ψ : Row a.n → Row b.m → Row b.N → ℝ) (hψ : ∀ X A B, ψ X A B ∈ Set.Icc (0:ℝ) 1) {l t : ℕ}
    (h0 : 0 ≤ (b.K : ℤ) + i) (h1 : (b.K : ℤ) + i + 2 ≤ l) (hl : l ≤ b.m)
    (h2 : (b.g : ℤ) - i ≤ t) (ht : t ≤ b.N) :
    𝔼 o : ChainOrders b, (if Q ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then
        𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix o.1 ((b.K : ℤ) + i).toNat),
          𝔼 B ∈ hiddenPartRows .contains t (orderedPrefix o.2 ((b.g : ℤ) - i).toNat),
            ψ ((chainOfOrders o).row i) A B else 0) ≤
      2 * (𝔼 o : ChainOrders b, (if Q ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then
        ψ ((chainOfOrders o).row i) (orderedPrefix o.1 l) (orderedPrefix o.2 t) else 0)) +
      1 / ((l - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) := by
  set k := ((b.K : ℤ) + i).toNat with hk
  set r := ((b.g : ℤ) - i).toNat with hr
  have hk' : ((b.K : ℤ) + (i+1)).toNat = k + 1 := by omega
  have hr' : ((b.g : ℤ) - (i+1)).toNat ≤ r := by omega
  set r' := ((b.g : ℤ) - (i+1)).toNat with hr'd
  have hrow (o : ChainOrders b) : (chainOfOrders o).row i =
      rankPairRow b hm (orderedPrefix o.1 k, orderedPrefix o.2 r) := chain_row_as_rank_pair hm o i
  have hrow' (o : ChainOrders b) : (chainOfOrders o).row (i+1) =
      rankPairRow b hm (orderedPrefix o.1 (k+1), orderedPrefix o.2 r') := by
    rw [chain_row_as_rank_pair hm, hk']
  let q (V V' : Row b.N) (X X' : Row b.m) : ℝ :=
    if Q (rankPairRow b hm (X, V)) (rankPairRow b hm (X', V')) then 1 else 0
  have hq (V V' X X') : q V V' X X' ∈ Set.Icc (0:ℝ) 1 := by
    simp only [q]; split_ifs <;> norm_num
  let φ (V : Row b.N) (X A : Row b.m) : ℝ :=
    𝔼 B ∈ hiddenPartRows .contains t V, ψ (rankPairRow b hm (X, V)) A B
  have hφ (V X A) : φ V X A ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨expect_nonneg fun B _ => (hψ _ _ _).1, ?_⟩
    rcases (hiddenPartRows .contains t V).eq_empty_or_nonempty with h | h
    · simp only [φ, h, expect_empty]; exact zero_le_one
    · exact (expect_le_expect fun B _ => (hψ _ _ _).2).trans_eq (expect_const h _)
  -- the outside order
  have hout (p : Equiv.Perm (Fin b.m)) : 𝔼 s : Equiv.Perm (Fin b.N),
      q (orderedPrefix s r) (orderedPrefix s r') (orderedPrefix p k) (orderedPrefix p (k+1)) *
        ψ (rankPairRow b hm (orderedPrefix p k, orderedPrefix s r)) (orderedPrefix p l)
          (orderedPrefix s t) =
      𝔼 s : Equiv.Perm (Fin b.N),
      q (orderedPrefix s r) (orderedPrefix s r') (orderedPrefix p k) (orderedPrefix p (k+1)) *
        φ (orderedPrefix s r) (orderedPrefix p k) (orderedPrefix p l) := by
    rw [expect_order_fiber r]
    refine expect_congr rfl fun s _ => ?_
    unfold φ
    rw [← order_fiber_terminal (show r ≤ t by omega) ht s, mul_expect]
    refine expect_congr rfl fun s' hs' => ?_
    rw [order_fiber_prefix le_rfl hs', order_fiber_prefix hr' hs']
  have hE (F : Equiv.Perm (Fin b.m) → Equiv.Perm (Fin b.N) → ℝ) :
      𝔼 o : ChainOrders b, F o.1 o.2 = 𝔼 s, 𝔼 p, F p s := by
    rw [← univ_product_univ, expect_product, expect_comm]
  have e1 (o : ChainOrders b) : (if Q ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then
        𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix o.1 k),
          𝔼 B ∈ hiddenPartRows .contains t (orderedPrefix o.2 r),
            ψ ((chainOfOrders o).row i) A B else 0) =
      q (orderedPrefix o.2 r) (orderedPrefix o.2 r') (orderedPrefix o.1 k)
        (orderedPrefix o.1 (k+1)) * 𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix o.1 k),
          φ (orderedPrefix o.2 r) (orderedPrefix o.1 k) A := by
    rw [hrow, hrow']; simp only [q, ite_mul, one_mul, zero_mul]; rfl
  have e2 (o : ChainOrders b) : (if Q ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then
        ψ ((chainOfOrders o).row i) (orderedPrefix o.1 l) (orderedPrefix o.2 t) else 0) =
      q (orderedPrefix o.2 r) (orderedPrefix o.2 r') (orderedPrefix o.1 k)
        (orderedPrefix o.1 (k+1)) * ψ (rankPairRow b hm (orderedPrefix o.1 k, orderedPrefix o.2 r))
          (orderedPrefix o.1 l) (orderedPrefix o.2 t) := by
    rw [hrow, hrow']; simp only [q, ite_mul, one_mul, zero_mul]
  simp only [e1, e2]
  rw [hE fun p s => q (orderedPrefix s r) (orderedPrefix s r') (orderedPrefix p k)
        (orderedPrefix p (k+1)) * 𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix p k),
          φ (orderedPrefix s r) (orderedPrefix p k) A,
    hE fun p s => q (orderedPrefix s r) (orderedPrefix s r') (orderedPrefix p k)
        (orderedPrefix p (k+1)) * ψ (rankPairRow b hm (orderedPrefix p k, orderedPrefix s r))
          (orderedPrefix p l) (orderedPrefix s t),
    expect_comm (s := (univ : Finset (Equiv.Perm (Fin b.N)))) (t := univ)
      (f := fun s p => q (orderedPrefix s r) (orderedPrefix s r') (orderedPrefix p k)
        (orderedPrefix p (k+1)) * ψ (rankPairRow b hm (orderedPrefix p k, orderedPrefix s r))
          (orderedPrefix p l) (orderedPrefix s t))]
  simp only [hout]
  rw [expect_comm (s := (univ : Finset (Equiv.Perm (Fin b.m)))) (t := univ), mul_expect]
  have hconst : (1 / ((l - k : ℕ) : ℝ)) = 𝔼 _s : Equiv.Perm (Fin b.N), 1 / ((l - k : ℕ) : ℝ) :=
    (expect_const univ_nonempty _).symm
  rw [hconst, ← expect_add_distrib]
  exact expect_le_expect fun s _ => stop_prefix_le (show k + 2 ≤ l by omega) hl
    (q (orderedPrefix s r) (orderedPrefix s r')) (φ (orderedPrefix s r)) (hq _ _) (hφ _)

/-- The splits of the aggregate `(A, B)`. -/
def splitsOf (b : Split a) (l t : ℕ) (A : Row b.m) (B : Row b.N) : Finset (ChainOrders b) :=
  univ.filter fun o => orderedPrefix o.1 l = A ∧ orderedPrefix o.2 t = B

open Classical in
/-- **The first stop, finite form.** The chain with test `f` stops at `T`, and `pass z` is the
event that the second row passes in the aggregate of offset `z`. The trial probability is
computed from all splits of the aggregate, with weight `w z`. Where the contrast is small
the second row, taken disjoint from the row at the stop, agrees with the trial probability
up to the gain and `O(1/K)` for each pair of offsets. Only stops with `|i| ≤ J` are counted. -/
theorem first_stop_error (hm : b.m ≤ a.n) (f : PrivateRankTests b M L) (hf : f.Valid)
    (hML : -(M : ℤ) ≤ L) (u : Fin f.count) (H J : ℕ) (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ))
    (Z : Finset ℤ) (l t : ℤ → ℕ)
    (hsize : ∀ z ∈ Z, ∀ i : ℤ, |i| ≤ (H : ℤ) → 0 ≤ (b.K : ℤ) + i ∧ (b.K : ℤ) + i + 2 ≤ l z ∧
      l z ≤ b.m ∧ (b.g : ℤ) - i ≤ t z ∧ t z ≤ b.N)
    (near pass : ℤ → ℤ → Row a.n → Row b.m → Row b.N → Prop)
    (hJ : ∀ z i X A B, near z i X A B → |i| ≤ (J : ℤ))
    (w : ℤ → ChainOrders b → ℝ) (hw : ∀ z o, w z o ∈ Set.Icc (0:ℝ) 2) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1)
    (hlow : ∀ z ∈ Z, ∀ o : ChainOrders b, near z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u))
      (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) → c ≤ w z o) :
    let p (z : ℤ) (A : Row b.m) (B : Row b.N) : ℝ :=
      splitProbability (splitsOf b (l z) (t z) A B) (w z) fun o =>
        pass z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u)) A B
    let ψ (z i : ℤ) (X : Row a.n) (A : Row b.m) (B : Row b.N) : ℝ :=
      if near z i X A B then |p z A B - (if pass z i X A B then 1 else 0)| else 0
    𝔼 o : ChainOrders b, ∑ z ∈ Z,
        𝔼 A ∈ hiddenPartRows .contains (l z) (orderedPrefix o.1 ((b.K : ℤ) + f.cutoff o u).toNat),
          𝔼 B ∈ hiddenPartRows .contains (t z) (orderedPrefix o.2 ((b.g : ℤ) - f.cutoff o u).toNat),
            ψ z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u)) A B ≤
      8 / c * (∑ z ∈ Z, 𝔼 o : ChainOrders b,
        p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) *
          (1 - p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)))) +
      ∑ z ∈ Z, ∑ i ∈ Icc (-(J : ℤ)) J, 1 / ((l z - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) := by
  intro p ψ
  have hp (z : ℤ) (A) (B) : p z A B ∈ Set.Icc (0:ℝ) 1 := by
    rcases (splitsOf b (l z) (t z) A B).eq_empty_or_nonempty with h | h
    · simp [p, splitProbability, h]
    · exact split_probability_mem _ h _ _ fun o _ => (hw z o).1
  have hψ (z i X A B) : ψ z i X A B ∈ Set.Icc (0:ℝ) 1 := by
    have h1 := hp z A B
    simp only [ψ]
    split_ifs
    · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hlo (o : ChainOrders b) : -(M : ℤ) ≤ f.cutoff o u := (clippedCutoff_bounds _ _ hML _).1
  let I := (Icc (-(H : ℤ)) H).filter fun i => -(M : ℤ) ≤ i
  have hI (o : ChainOrders b) : f.cutoff o u ∈ I :=
    mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (hcut o)), hlo o⟩
  let Q (i : ℤ) := StopsAt f u i
  -- decomposition over the stop
  have hdec (F : ℤ → ChainOrders b → ℝ) : 𝔼 o : ChainOrders b, F (f.cutoff o u) o =
      ∑ i ∈ I, 𝔼 o : ChainOrders b,
        if Q i ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then F i o else 0 := by
    rw [← expect_sum_comm]
    refine expect_congr rfl fun o _ => ?_
    rw [sum_congr rfl fun i hi => if_congr
      (cutoff_eq_iff f hf o u (mem_filter.mp hi).2 (hlo o)).symm rfl rfl, sum_ite_eq, if_pos (hI o)]
  have hz (z : ℤ) (hzZ : z ∈ Z) : 𝔼 o : ChainOrders b,
      𝔼 A ∈ hiddenPartRows .contains (l z) (orderedPrefix o.1 ((b.K : ℤ) + f.cutoff o u).toNat),
        𝔼 B ∈ hiddenPartRows .contains (t z) (orderedPrefix o.2 ((b.g : ℤ) - f.cutoff o u).toNat),
          ψ z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u)) A B ≤
      8 / c * (𝔼 o : ChainOrders b, p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) *
          (1 - p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)))) +
        ∑ i ∈ Icc (-(J : ℤ)) J, 1 / ((l z - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) := by
    rw [hdec fun i o => 𝔼 A ∈ hiddenPartRows .contains (l z) (orderedPrefix o.1 ((b.K : ℤ) + i).toNat),
        𝔼 B ∈ hiddenPartRows .contains (t z) (orderedPrefix o.2 ((b.g : ℤ) - i).toNat),
          ψ z i ((chainOfOrders o).row i) A B]
    refine (sum_le_sum (g := fun i => 2 * (𝔼 o : ChainOrders b,
        (if Q i ((chainOfOrders o).row i) ((chainOfOrders o).row (i+1)) then
          ψ z i ((chainOfOrders o).row i) (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) else 0)) +
        if |i| ≤ (J : ℤ) then 1 / ((l z - ((b.K : ℤ) + i).toNat : ℕ) : ℝ) else 0) fun i hi => ?_).trans ?_
    · by_cases hiJ : |i| ≤ (J : ℤ)
      swap
      · have h0 (X A B) : ψ z i X A B = 0 := if_neg fun h => hiJ (hJ z i X A B h)
        simp [h0, hiJ]
      rw [if_pos hiJ]
      obtain ⟨s1, s2, s3, s4, s5⟩ := hsize z hzZ i (abs_le.mpr (mem_Icc.mp (mem_filter.mp hi).1))
      exact stop_offset_le hm (Q i) i (ψ z i) (hψ z i) s1 s2 s3 s4 s5
    · rw [sum_add_distrib, ← mul_sum, ← hdec fun i o => ψ z i ((chainOfOrders o).row i)
        (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z))]
      refine add_le_add ?_ (by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_Icc.mpr (abs_le.mp (mem_filter.mp hi).2)) fun _ _ _ => by positivity)
      have h6 : 𝔼 o : ChainOrders b, ψ z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u))
          (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) ≤
          𝔼 o : ChainOrders b, 4 / c * (p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)) *
            (1 - p z (orderedPrefix o.1 (l z)) (orderedPrefix o.2 (t z)))) := by
        rw [expect_history (fun o : ChainOrders b => (orderedPrefix o.1 (l z), orderedPrefix o.2 (t z)))]
        refine expect_le_expect fun o _ => ?_
        set A := orderedPrefix o.1 (l z) with hA
        set B := orderedPrefix o.2 (t z) with hB
        have hmem : o ∈ splitsOf b (l z) (t z) A B := by simp [splitsOf, A, B]
        refine le_trans (le_of_eq ?_) (split_error (splitsOf b (l z) (t z) A B) ⟨o, hmem⟩ (w z)
          (fun o => near z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u)) A B)
          (fun o => pass z (f.cutoff o u) ((chainOfOrders o).row (f.cutoff o u)) A B)
          hc hc' (fun o _ => hw z o) (fun o' ho' h => ?_))
        · refine expect_congr (by ext o'; simp [splitsOf, Prod.ext_iff]) fun o' ho' => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.mp ho').2
          rw [h1, h2]
        · obtain ⟨h1, h2⟩ := (mem_filter.mp ho').2
          exact hlow z hzZ o' (by rw [h1, h2]; exact h)
      rw [← mul_expect] at h6
      calc _ ≤ 2 * _ := mul_le_mul_of_nonneg_left h6 (by norm_num)
        _ = _ := by ring
  rw [expect_sum_comm, mul_sum, ← sum_add_distrib]
  exact sum_le_sum hz

end WindowLong
