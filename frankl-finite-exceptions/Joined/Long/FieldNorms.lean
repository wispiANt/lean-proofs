module

public import Joined.Long.TrialNorms

@[expose] public section

/-! The conditions `sup_deviation` and `dis_deviation` of `LocalFields.Good` for the fields of
the first stop, from fourth moments of the two cutoffs. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} (b : Split a)

theorem field_deviation_chain (hm : b.m ≤ a.n) (F : HiddenField a) (hI : F.insideSize ≤ b.m)
    (hO : F.outsideSize ≤ b.N) : (F.deviation b)^2 = 𝔼 o : ChainOrders b,
      (F.test (rankPairRow b hm (orderedPrefix o.1 F.insideSize, orderedPrefix o.2 F.outsideSize)) -
        F.center)^2 := by
  rw [hidden_field_deviation_coordinates b hm F, ← univ_product_univ, expect_product]
  have e1 (p : Equiv.Perm (Fin b.m)) := uniform_order_prefix hO (fun V =>
    (F.test (rankPairRow b hm (orderedPrefix p F.insideSize, V)) - F.center)^2)
  simp only [e1]
  exact (uniform_order_prefix hI fun U => 𝔼 V ∈ slice b.N F.outsideSize,
    (F.test (rankPairRow b hm (U, V)) - F.center)^2).symm

/-- A deviation from its square, with the cap one. -/
theorem deviation_cap {F : HiddenField a} {E t : ℝ} (z : ℤ) (h1 : (F.deviation b)^2 ≤ 1)
    (h : (F.deviation b)^2 ≤ E / (absOne z)^4) (ht : 0 ≤ t) (hE : E ≤ t^4) :
    F.deviation b ≤ min 1 (t^2 / (absOne z)^2) := by
  have hpos := abs_one_pos z
  have h0 : 0 ≤ F.deviation b := Real.sqrt_nonneg _
  refine le_min (by nlinarith only [h1, h0]) ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h.trans ((div_le_div_of_nonneg_right hE (by positivity)).trans_eq ?_)
  rw [div_pow]; ring

theorem step_rate_mem (z : ℤ) : stepRate z ∈ Set.Icc (0:ℝ) 1 := by
  unfold stepRate; split_ifs <;> norm_num

/-- **The norms of `𝖲𝗎𝗉`** add up to `O(t)` if both cutoffs have fourth moment at most `E` with
`128 E ≤ t⁴`. -/
theorem sup_norms {M M' : ℕ} {L L' : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (f' : PrivateRankTests b M' L') (hf' : f'.Valid) (u : Fin f.count) (u' : Fin f'.count)
    {H N : ℕ} (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ)) (hroom : TrialRoom b H N) (hM' : N + H ≤ M')
    (c : Fin a.n → ℝ) (P R : ℝ) {h χ : ℝ → ℝ} (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) {E t : ℝ} (hE : 𝔼 o, (f.cutoff o u : ℝ)^4 ≤ E)
    (hE' : 𝔼 o, (f'.cutoff o u' : ℝ)^4 ≤ E) (ht : 0 ≤ t) (hEt : 128 * E ≤ t^4) :
    let test : ℤ → Row a.n → Prop := fun l X => f'.test u' l X = true
    let G := stopFields b c P R χ stepRate N (trialProbability b f u hm c P h test) test
    ∑ j, (G.sup j).deviation b ≤ 4 * t + 3 := by
  intro test G
  set p := trialProbability b f u hm c P h test
  have hp (z A) : p z A ∈ Set.Icc (0:ℝ) 1 := by
    rcases (univ.filter fun o : ChainOrders b => aggregateRow b hm o z = A).eq_empty_or_nonempty
      with h0 | h0
    · simp [p, trialProbability, splitProbability, h0]
    · exact split_probability_mem _ h0 _ _ fun _ _ => (hh _).1
  refine le_trans ?_ (sum_capped N ht)
  rw [← sum_fin_offset N fun z => min 1 (t^2 / (absOne z)^2)]
  refine sum_le_sum fun j _ => ?_
  set z : ℤ := (j : ℤ) - N with hz
  have hzN : |z| ≤ (N : ℤ) := by
    have : (j : ℕ) < 2 * N + 1 := j.isLt
    rw [abs_le]; omega
  have hz' := abs_le.mp hzN
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hroom
  have hsq : ((G.sup j).deviation b)^2 = 𝔼 o : ChainOrders b,
      (χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) *
        (p z (aggregateRow b hm o z) - stepRate z)) - 0)^2 :=
    field_deviation_chain b hm (G.sup j)
      (show (2 * (b.K : ℤ) + z).toNat ≤ b.m by omega) (show (2 * (b.g : ℤ) - z).toNat ≤ b.N by omega)
  have hpt (o : ChainOrders b) : (χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) *
      (p z (aggregateRow b hm o z) - stepRate z)) - 0)^2 ≤
      |p z (aggregateRow b hm o z) - stepRate z| := by
    set v := p z (aggregateRow b hm o z) - stepRate z
    have hv : |v| ≤ 1 := by
      have h1 := hp z (aggregateRow b hm o z)
      have h2 := step_rate_mem z
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hx := hχ (z / R)
    have hy := hχ (score c (aggregateRow b hm o z) / P)
    have h3 : |χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) * v) - 0| ≤ |v| := by
      rw [sub_zero, abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_left (mul_nonneg hy.1 (abs_nonneg _)) hx.2).trans
        (mul_le_of_le_one_left (abs_nonneg _) hy.2)
    rw [← sq_abs]
    nlinarith only [h3, hv, abs_nonneg (χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) * v) - 0),
      abs_nonneg v]
  have h4 (x : ℝ) : |x|^4 = x^4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have hle := (hsq.le.trans (expect_le_expect fun o _ => hpt o))
  refine deviation_cap b (E := 128 * E) z ?_ (hle.trans (trial_probability_tail b hm f f' hf' u u' hcut
    ⟨⟨r1, r2⟩, r3, r4, r5⟩ hM' c P hh hzN (n := 4) (E := E) (by simpa only [h4] using hE)
    (by simpa only [h4] using hE') |>.trans_eq (by norm_num))) ht hEt
  refine hle.trans ((expect_le_expect fun o _ => ?_).trans_eq (expect_const univ_nonempty (1:ℝ)))
  have h1 := hp z (aggregateRow b hm o z)
  have h2 := step_rate_mem z
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The norms of `𝖣𝗂𝗌`** add up to `O(t)`, from the fourth moment of the second cutoff. -/
theorem dis_norms {M' : ℕ} {L' : ℤ} (hm : b.m ≤ a.n) (f' : PrivateRankTests b M' L')
    (hf' : f'.Valid) (u' : Fin f'.count) {N : ℕ} (hN : N < M') (c : Fin a.n → ℝ) (P R : ℝ)
    (χ : ℝ → ℝ) (p : ℤ → Row a.n → ℝ) {E t : ℝ} (hE' : 𝔼 o, (f'.cutoff o u' : ℝ)^4 ≤ E)
    (ht : 0 ≤ t) (hEt : E ≤ t^4) :
    let test : ℤ → Row a.n → Prop := fun l X => f'.test u' l X = true
    let G := stopFields b c P R χ stepRate N p test
    ∑ j, (G.dis j).deviation b ≤ 4 * t + 3 := by
  classical
  intro test G
  obtain ⟨-, -, -, q1, q2, q3, -⟩ := hf'.2.2 u'
  refine le_trans ?_ (sum_capped N ht)
  rw [← sum_fin_offset N fun z => min 1 (t^2 / (absOne z)^2)]
  refine sum_le_sum fun j _ => ?_
  set l : ℤ := (j : ℤ) - N with hl
  have hlN : -(N:ℤ) ≤ l ∧ l ≤ N := by
    have : (j : ℕ) < 2 * N + 1 := j.isLt
    omega
  have hsq : ((G.dis j).deviation b)^2 = 𝔼 o : ChainOrders b,
      ((if l ≤ f'.cutoff o u' then (1:ℝ) else 0) - stepRate l)^2 := by
    refine (field_deviation_chain b hm (G.dis j) (show ((b.K : ℤ) + l).toNat ≤ b.m by omega)
      (show ((b.g : ℤ) - l).toNat ≤ b.N by omega)).trans (expect_congr rfl fun o _ => ?_)
    have e (Y : Row a.n) : (G.dis j).test Y - (G.dis j).center =
        (if f'.test u' l Y = true then (1:ℝ) else 0) - stepRate l := by
      change (@ite ℝ (f'.test u' l Y = true) (Classical.propDecidable _) 1 0 - stepRate l) - 0 = _
      rw [sub_zero]; congr
    rw [e]
    change ((if f'.test u' l (rankPairRow b hm (orderedPrefix o.1 ((b.K : ℤ) + l).toNat,
      orderedPrefix o.2 ((b.g : ℤ) - l).toNat)) = true then (1:ℝ) else 0) - stepRate l)^2 = _
    rw [← chain_row_as_rank_pair hm]
    simp only [clipped_chain_survival f' hf' o u' l (by omega)]
  have hpos := abs_one_pos l
  have hpt (o : ChainOrders b) : ((if l ≤ f'.cutoff o u' then (1:ℝ) else 0) - stepRate l)^2 ≤ 1 ∧
      ((if l ≤ f'.cutoff o u' then (1:ℝ) else 0) - stepRate l)^2 ≤
        1 / (absOne l)^4 * (f'.cutoff o u' : ℝ)^4 := by
    set T := f'.cutoff o u'
    by_cases hg : (l ≤ T ↔ l ≤ 0)
    · have : (if l ≤ T then (1:ℝ) else 0) - stepRate l = 0 := by
        unfold stepRate; rw [if_congr hg rfl rfl, sub_self]
      rw [this, zero_pow two_ne_zero]; exact ⟨zero_le_one, by positivity⟩
    have h1 : ((if l ≤ T then (1:ℝ) else 0) - stepRate l)^2 = 1 := by
      unfold stepRate
      by_cases g1 : l ≤ T <;> by_cases g2 : l ≤ 0
      · exact absurd ⟨fun _ => g2, fun _ => g1⟩ hg
      · rw [ite_eq_left g1, ite_eq_right g2]; norm_num
      · rw [ite_eq_right g1, ite_eq_left g2]; norm_num
      · exact absurd ⟨fun h => absurd h g1, fun h => absurd h g2⟩ hg
    have h3 : absOne l ≤ |(T:ℝ)| := by
      have h4 : max |l| 1 ≤ |T| := by
        rcases le_or_gt l 0 with h0 | h0
        · have : ¬ l ≤ T := fun h => hg ⟨fun _ => h0, fun _ => h⟩
          rw [abs_of_nonpos h0, abs_of_nonpos (by omega)]; omega
        · have : l ≤ T := by
            by_contra h; exact hg ⟨fun h' => absurd h' h, fun h' => absurd h' (by omega)⟩
          rw [abs_of_pos h0, abs_of_nonneg (by omega)]; omega
      unfold absOne
      exact_mod_cast h4
    have h5 := pow_le_pow_left₀ hpos.le h3 4
    rw [show |(T:ℝ)|^4 = (T:ℝ)^4 by rw [← abs_pow]; exact abs_of_nonneg (by positivity)] at h5
    refine ⟨h1.le, ?_⟩
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  refine deviation_cap b (E := E) l ?_ ?_ ht hEt
  · rw [hsq]
    exact (expect_le_expect fun o _ => (hpt o).1).trans_eq (expect_const univ_nonempty (1:ℝ))
  · rw [hsq]
    refine (expect_le_expect fun o _ => (hpt o).2).trans ?_
    rw [← mul_expect, div_eq_mul_one_div E, mul_comm E]
    exact mul_le_mul_of_nonneg_left hE' (by positivity)

end WindowLong
