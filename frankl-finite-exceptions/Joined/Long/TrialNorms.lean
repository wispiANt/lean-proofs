module

public import Joined.Long.SecondOrder

@[expose] public section

/-! The norms of the fields of the first stop add up to `O(S)` if the two cutoffs have fourth
moments `O(S⁴)` (§33.5). Here the comparison rate is `I z = 1` for `z ≤ 0` and `0` beyond. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- The comparison rate. -/
noncomputable def stepRate (z : ℤ) : ℝ := if z ≤ 0 then 1 else 0

theorem step_rate_antitone : Antitone stepRate := fun x y h => by
  unfold stepRate; split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)

section sums

/-- `max (|z|, 1)`. -/
noncomputable def absOne (z : ℤ) : ℝ := max |(z : ℝ)| 1

theorem abs_one_pos (z : ℤ) : 0 < absOne z := lt_of_lt_of_le one_pos (le_max_right _ _)

theorem sum_tail_squares (q N : ℕ) (hq : 0 < q) :
    ∑ n ∈ Ioc q N, (1:ℝ) / (n : ℝ)^2 ≤ 1 / (q : ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rcases le_total N q with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have key : ∑ n ∈ Ioc q N, (1:ℝ) / (n : ℝ)^2 ≤ 1 / (q : ℝ) - 1 / (N : ℝ) := by
    induction N, h using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [← insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp)]
      have : 1 / ((N + 1 : ℕ) : ℝ)^2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hN']
      linarith
  exact key.trans (sub_le_self _ (by positivity))

theorem sum_capped_nat (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n ∈ Ioc 0 N, min 1 (t^2 / (n : ℝ)^2) ≤ 2 * t + 1 := by
  set q := ⌊t⌋₊ + 1 with hq
  have h1 : t < q := by rw [hq]; push_cast; exact Nat.lt_floor_add_one t
  have h2 : (q : ℝ) ≤ t + 1 := by rw [hq]; push_cast; linarith [Nat.floor_le ht]
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.succ_pos _
  have hsub : Ioc 0 N ⊆ Ioc 0 q ∪ Ioc q N := by intro n; simp only [mem_union, mem_Ioc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_union (disjoint_left.mpr fun n h3 h4 => by simp only [mem_Ioc] at h3 h4; omega)]
  have h3 : ∑ n ∈ Ioc 0 q, min 1 (t^2 / (n : ℝ)^2) ≤ q :=
    (sum_le_card_nsmul _ _ 1 fun _ _ => min_le_left _ _).trans_eq (by simp)
  have h4 : ∑ n ∈ Ioc q N, min 1 (t^2 / (n : ℝ)^2) ≤ t := by
    refine (sum_le_sum (g := fun n : ℕ => t^2 * (1 / (n : ℝ)^2)) fun n _ =>
      (min_le_right _ _).trans_eq (by ring)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_tail_squares q N (Nat.succ_pos _)) (sq_nonneg t)).trans ?_
    rw [mul_one_div, div_le_iff₀ hq0]; nlinarith only [h1, ht]
  linarith

theorem sum_capped (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ z ∈ Icc (-(N : ℤ)) N, min 1 (t^2 / (absOne z)^2) ≤ 4 * t + 3 := by
  have hsub : Icc (-(N : ℤ)) N ⊆ {0} ∪ ((Ioc 0 N).image (fun n : ℕ => (n : ℤ)) ∪
      (Ioc 0 N).image fun n : ℕ => -(n : ℤ)) := by
    intro z hz
    have := mem_Icc.mp hz
    simp only [mem_union, mem_singleton, mem_image, mem_Ioc]
    rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inr (Or.inr ⟨z.natAbs, by omega, by omega⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨z.natAbs, by omega, by omega⟩)
  have hf (z : ℤ) : 0 ≤ min 1 (t^2 / (absOne z)^2) := by positivity
  have hu (s s' : Finset ℤ) : ∑ z ∈ s ∪ s', min 1 (t^2 / (absOne z)^2) ≤
      ∑ z ∈ s, min 1 (t^2 / (absOne z)^2) + ∑ z ∈ s', min 1 (t^2 / (absOne z)^2) := by
    rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun z _ => hf z)
  have ha (n : ℕ) (hn : n ∈ Ioc 0 N) : absOne (n : ℤ) = n ∧ absOne (-(n : ℤ)) = n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1
    unfold absOne; push_cast
    rw [abs_neg, abs_of_nonneg (by linarith), max_eq_left this]; exact ⟨rfl, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf z).trans ((hu _ _).trans ?_)
  have h0 : ∑ z ∈ ({0} : Finset ℤ), min 1 (t^2 / (absOne z)^2) ≤ 1 := by
    rw [sum_singleton]; exact min_le_left _ _
  have h1 : ∑ z ∈ (Ioc 0 N).image (fun n : ℕ => (n : ℤ)), min 1 (t^2 / (absOne z)^2) ≤ 2 * t + 1 := by
    rw [sum_image fun _ _ _ _ h => by exact_mod_cast h, sum_congr rfl fun n hn => by rw [(ha n hn).1]]
    exact sum_capped_nat N ht
  have h2 : ∑ z ∈ (Ioc 0 N).image (fun n : ℕ => -(n : ℤ)), min 1 (t^2 / (absOne z)^2) ≤ 2 * t + 1 := by
    rw [sum_image fun _ _ _ _ h => by exact_mod_cast neg_injective h,
      sum_congr rfl fun n hn => by rw [(ha n hn).2]]
    exact sum_capped_nat N ht
  linarith [hu ((Ioc 0 N).image (fun n : ℕ => (n : ℤ))) ((Ioc 0 N).image fun n : ℕ => -(n : ℤ))]

end sums

/-- The trial probability is at most four times the uniform one, for success and for failure. -/
theorem split_probability_uniform {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (w : Ω → ℝ)
    (pass : Ω → Prop) [DecidablePred pass] (hw : ∀ ω ∈ S, w ω ∈ Set.Icc (0:ℝ) 2) :
    splitProbability S w pass ≤ 4 * 𝔼 ω ∈ S, (if pass ω then 1 else 0) ∧
    1 - splitProbability S w pass ≤ 4 * 𝔼 ω ∈ S, (if pass ω then 0 else 1) := by
  classical
  have hcard : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  set d := ∑ ω ∈ S, (S.card : ℝ)⁻¹ * w ω with hd
  let q (ω : Ω) : ℝ := if 1 / 2 ≤ d then (S.card : ℝ)⁻¹ * w ω / d else (S.card : ℝ)⁻¹
  have hsum : ∑ ω ∈ S, q ω = 1 := by
    simp only [q]
    split_ifs with h
    · rw [← sum_div]; exact div_self (by rw [← hd]; linarith)
    · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hq (ω) (hω : ω ∈ S) : q ω ≤ 4 * (S.card : ℝ)⁻¹ := by
    simp only [q]
    have hi : (0:ℝ) < (S.card : ℝ)⁻¹ := inv_pos.mpr hcard
    split_ifs with h
    · rw [div_le_iff₀ (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left (hw ω hω).2 hi.le, mul_le_mul_of_nonneg_left h hi.le]
    · linarith
  have hp : splitProbability S w pass = ∑ ω ∈ S, q ω * if pass ω then 1 else 0 := by
    unfold splitProbability
    exact sum_congr rfl fun ω _ => by simp only [q, ← hd]; congr
  have hb (φ : Ω → ℝ) (hφ : ∀ ω, 0 ≤ φ ω) : ∑ ω ∈ S, q ω * φ ω ≤ 4 * 𝔼 ω ∈ S, φ ω := by
    rw [expect_eq_sum_div_card, div_eq_inv_mul, ← mul_assoc, mul_sum]
    exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_right (hq ω hω) (hφ ω)
  refine ⟨hp ▸ hb _ fun ω => by split_ifs <;> norm_num, ?_⟩
  have : 1 - splitProbability S w pass = ∑ ω ∈ S, q ω * if pass ω then 0 else 1 := by
    have e : (∑ ω ∈ S, q ω * if pass ω then 1 else 0) + (∑ ω ∈ S, q ω * if pass ω then 0 else 1) =
        ∑ ω ∈ S, q ω := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hp]; linarith
  rw [this]
  exact hb _ fun ω => by split_ifs <;> norm_num

variable {a : Parameters} (b : Split a)

/-- Mean of `|p_z - I_z|` over the aggregates, from the moments of order `n` of the two cutoffs. -/
theorem trial_probability_tail {M M' : ℕ} {L L' : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (f' : PrivateRankTests b M' L') (hf' : f'.Valid) (u : Fin f.count) (u' : Fin f'.count)
    {H N : ℕ} (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ)) (hroom : TrialRoom b H N) (hM' : N + H ≤ M')
    (c : Fin a.n → ℝ) (P : ℝ) {h : ℝ → ℝ} (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2) {z : ℤ}
    (hz : |z| ≤ (N : ℤ)) {E : ℝ} {n : ℕ}
    (hE : 𝔼 o, |(f.cutoff o u : ℝ)|^n ≤ E) (hE' : 𝔼 o, |(f'.cutoff o u' : ℝ)|^n ≤ E) :
    𝔼 o : ChainOrders b, |trialProbability b f u hm c P h (fun l X => f'.test u' l X = true) z
      (aggregateRow b hm o z) - stepRate z| ≤ 8 * 2^n * E / (absOne z)^n := by
  classical
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hroom
  have hz' := abs_le.mp hz
  set p := trialProbability b f u hm c P h (fun l X => f'.test u' l X = true) z
  let G (o : ChainOrders b) : ℝ := (if (z ≤ f.cutoff o u + f'.cutoff (secondOrder b z o) u') ↔ z ≤ 0
    then 0 else 1)
  have hsucc (o : ChainOrders b) := trial_success_iff b hm f f' hf' (hf'.2.2 u').2.2.2.2.2.2.1 u u' o
    (z := z) (by have := abs_le.mp (hcut o); omega) (by have := abs_le.mp (hcut o); omega)
    (by have := abs_le.mp (hcut o); omega) (by have := abs_le.mp (hcut o); omega)
    (by have := abs_le.mp (hcut o); omega) (by omega) (by omega)
  have h1 : 𝔼 o : ChainOrders b, |p (aggregateRow b hm o z) - stepRate z| ≤ 4 * 𝔼 o, G o := by
    rw [expect_history (fun o : ChainOrders b => aggregateRow b hm o z) G, mul_expect]
    refine expect_le_expect fun o _ => ?_
    set A := aggregateRow b hm o z
    set s := univ.filter fun o' : ChainOrders b => aggregateRow b hm o' z = A
    have hs : s.Nonempty := ⟨o, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    let X (o' : ChainOrders b) := (chainOfOrders o').row (f.cutoff o' u)
    let w (o' : ChainOrders b) := h (score c (X o') / P - score c (aggregateRow b hm o' z \ X o') / P)
    let pass (o' : ChainOrders b) : Prop := f'.test u' (z - f.cutoff o' u) (A \ X o') = true
    have hw : ∀ o' ∈ s, w o' ∈ Set.Icc (0:ℝ) 2 := fun _ _ => hh _
    have hp : p A = splitProbability s w pass := rfl
    have hpass (o') (ho' : o' ∈ s) : pass o' ↔ z ≤ f.cutoff o' u + f'.cutoff (secondOrder b z o') u' := by
      rw [← hsucc o', (mem_filter.mp ho').2]
    obtain ⟨u1, u2⟩ := split_probability_uniform s hs w pass hw
    obtain ⟨v1, v2⟩ := split_probability_mem s hs w pass fun o' ho' => (hw o' ho').1
    have hgoal : |p A - stepRate z| ≤ 4 * 𝔼 o' ∈ s, G o' := by
      rw [hp]
      unfold stepRate
      split_ifs with h0
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        refine u2.trans_eq (congrArg _ (expect_congr rfl fun o' ho' => ?_))
        simp only [G, hpass o' ho', h0, iff_true]
      · rw [sub_zero, abs_of_nonneg v1]
        refine u1.trans_eq (congrArg _ (expect_congr rfl fun o' ho' => ?_))
        simp only [G, hpass o' ho', h0, iff_false, ite_not]
    refine hgoal.trans_eq (congrArg _ (expect_congr ?_ fun _ _ => rfl))
    ext o'; simp only [s, mem_filter]
  have hpos := abs_one_pos z
  have h2 (o : ChainOrders b) : G o ≤ 2^n / (absOne z)^n *
      (|(f.cutoff o u : ℝ)|^n + |(f'.cutoff (secondOrder b z o) u' : ℝ)|^n) := by
    set T := f.cutoff o u
    set T' := f'.cutoff (secondOrder b z o) u'
    simp only [G]
    split_ifs with hg
    · positivity
    have h3 : absOne z ≤ |(T:ℝ) + T'| := by
      have h4 : max |z| 1 ≤ |T + T'| := by
        rcases le_or_gt z 0 with h0 | h0
        · have : ¬ z ≤ T + T' := fun h => hg ⟨fun _ => h0, fun _ => h⟩
          rw [abs_of_nonpos h0, abs_of_nonpos (by omega)]; omega
        · have : z ≤ T + T' := by
            by_contra h; exact hg ⟨fun h' => absurd h' h, fun h' => absurd h' (by omega)⟩
          rw [abs_of_pos h0, abs_of_nonneg (by omega)]; omega
      unfold absOne
      exact_mod_cast h4
    have h5 : (absOne z)^n ≤ 2^n * (|(T:ℝ)|^n + |(T':ℝ)|^n) := by
      refine (pow_le_pow_left₀ hpos.le (h3.trans (abs_add_le _ _)) n).trans ?_
      have h6 : |(T:ℝ)| + |(T':ℝ)| ≤ 2 * max |(T:ℝ)| |(T':ℝ)| := by
        linarith [le_max_left |(T:ℝ)| |(T':ℝ)|, le_max_right |(T:ℝ)| |(T':ℝ)|]
      refine (pow_le_pow_left₀ (by positivity) h6 n).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice |(T:ℝ)| |(T':ℝ)| with h7 | h7 <;> rw [h7]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    rwa [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  have h3 : 𝔼 o, G o ≤ 2^n / (absOne z)^n * (E + E) := by
    refine (expect_le_expect fun o _ => h2 o).trans ?_
    rw [← mul_expect, expect_add_distrib,
      expect_second_order b z fun o => |(f'.cutoff o u' : ℝ)|^n]
    exact mul_le_mul_of_nonneg_left (add_le_add hE hE') (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq ?_)
  ring

end WindowLong
