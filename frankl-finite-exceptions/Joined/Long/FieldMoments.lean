module

public import Joined.HiddenFieldExchangeTower
public import Joined.Long.FieldNorms

@[expose] public section

/-! The fourth moment of `𝖲𝗎𝗉` at offset zero is `O(S⁴)` (§33.5, step 2), from the moments of
order eight of the two cutoffs. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} (b : Split a)

theorem expect_pow_four_le {Ω : Type*} (S : Finset Ω) (g : Ω → ℝ) :
    (𝔼 x ∈ S, g x)^4 ≤ 𝔼 x ∈ S, (g x)^4 := by
  have h (f : Ω → ℝ) : (𝔼 x ∈ S, f x)^2 ≤ 𝔼 x ∈ S, (f x)^2 := sq_expect_le S f
  calc (𝔼 x ∈ S, g x)^4 = ((𝔼 x ∈ S, g x)^2)^2 := by ring
    _ ≤ (𝔼 x ∈ S, (g x)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (h g) 2
    _ ≤ 𝔼 x ∈ S, ((g x)^2)^2 := h _
    _ = _ := expect_congr rfl fun _ _ => by ring

/-- The triangle inequality in `L⁴`. -/
theorem expect_sum_pow_four {Ω ι : Type*} (S : Finset Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (q : ι → ℝ) (hq : ∀ j ∈ s, 0 < q j) (h : ∀ j ∈ s, 𝔼 x ∈ S, (f j x)^4 ≤ (q j)^4) :
    𝔼 x ∈ S, (∑ j ∈ s, f j x)^4 ≤ (∑ j ∈ s, q j)^4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set Q := ∑ j ∈ s, q j with hQ
  have hQ0 : 0 < Q := sum_pos hq hs
  have hpt (x : Ω) : (∑ j ∈ s, f j x)^4 ≤ ∑ j ∈ s, Q^3 / (q j)^3 * (f j x)^4 := by
    have h1 := Real.pow_arith_mean_le_arith_mean_pow_of_even s (fun j => q j / Q)
      (fun j => Q / q j * f j x) (fun j hj => (div_pos (hq j hj) hQ0).le)
      (by rw [← sum_div]; exact div_self hQ0.ne') (n := 4) (by decide)
    refine (le_of_eq ?_).trans (h1.trans_eq ?_)
    · congr 1; exact sum_congr rfl fun j hj => by have := hq j hj; field_simp
    · exact sum_congr rfl fun j hj => by have := hq j hj; field_simp
  refine (expect_le_expect fun x _ => hpt x).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum (g := fun j => Q^3 * q j) fun j hj => ?_).trans_eq (by rw [← mul_sum]; ring)
  have h0 := hq j hj
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (h j hj) (by positivity)).trans_eq (by field_simp)

theorem expect_hidden_part {n k d : ℕ} (mode : HiddenFieldMode)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ d) (k+d ≤ n) mode)
    (g : Row n → ℝ) : 𝔼 A ∈ slice n k, 𝔼 Y ∈ hiddenPartRows mode d A, g Y = 𝔼 Y ∈ slice n d, g Y := by
  have h := hidden_part_terminal_mean mode (Nat.zero_le k) hFit (∅ : Row n) card_empty g
  have h1 (e : ℕ) : hiddenPartRows .contains e (∅ : Row n) = slice n e := by
    ext Y; simp [hiddenPartRows]
  have h2 : hiddenPartRows mode d (∅ : Row n) = slice n d := by
    cases mode <;> · ext Y; simp [hiddenPartRows]
  rwa [h1, h2] at h

/-- Averaging a field at offset zero. -/
theorem field_moment_central (hm : b.m ≤ a.n) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N) (F : HiddenField a)
    (h1 : HiddenFieldMode.rec (motive := fun _ => Prop) (b.K ≤ F.insideSize)
      (b.K + F.insideSize ≤ b.m) F.mode)
    (h2 : HiddenFieldMode.rec (motive := fun _ => Prop) (b.g ≤ F.outsideSize)
      (b.g + F.outsideSize ≤ b.N) F.mode)
    (hI : F.insideSize ≤ b.m) (hO : F.outsideSize ≤ b.N) :
    𝔼 o : ChainOrders b, (F.value b ((chainOfOrders o).row 0))^4 ≤ 𝔼 o : ChainOrders b,
      (F.test (rankPairRow b hm (orderedPrefix o.1 F.insideSize, orderedPrefix o.2 F.outsideSize)))^4 := by
  have e (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K, orderedPrefix o.2 b.g) := by
    rw [chain_row_as_rank_pair hm]
    simp only [Int.add_zero, Int.sub_zero, Int.toNat_natCast]
  simp only [e, hidden_field_value_coordinates b hm]
  let φ (Y : Row b.m) (Z : Row b.N) : ℝ := (F.test (rankPairRow b hm (Y, Z)))^4
  have hpt (o : ChainOrders b) :
      (𝔼 Y ∈ hiddenPartRows F.mode F.insideSize (orderedPrefix o.1 b.K),
        𝔼 Z ∈ hiddenPartRows F.mode F.outsideSize (orderedPrefix o.2 b.g),
          F.test (rankPairRow b hm (Y, Z)))^4 ≤
      𝔼 Y ∈ hiddenPartRows F.mode F.insideSize (orderedPrefix o.1 b.K),
        𝔼 Z ∈ hiddenPartRows F.mode F.outsideSize (orderedPrefix o.2 b.g), φ Y Z :=
    (expect_pow_four_le _ _).trans (expect_le_expect fun Y _ => expect_pow_four_le _ _)
  refine (expect_le_expect fun o _ => hpt o).trans (le_of_eq ?_)
  have l := central_orders_expect hK hg (fun X U => 𝔼 Y ∈ hiddenPartRows F.mode F.insideSize X,
    𝔼 Z ∈ hiddenPartRows F.mode F.outsideSize U, φ Y Z)
  refine l.trans ?_
  have m1 (X : Row b.m) : 𝔼 U ∈ slice b.N b.g, 𝔼 Y ∈ hiddenPartRows F.mode F.insideSize X,
      𝔼 Z ∈ hiddenPartRows F.mode F.outsideSize U, φ Y Z =
      𝔼 Y ∈ hiddenPartRows F.mode F.insideSize X, 𝔼 Z ∈ slice b.N F.outsideSize, φ Y Z := by
    rw [expect_comm]
    exact expect_congr rfl fun Y _ => expect_hidden_part F.mode h2 (φ Y)
  simp only [m1]
  rw [expect_hidden_part F.mode h1 fun Y => 𝔼 Z ∈ slice b.N F.outsideSize, φ Y Z,
    ← univ_product_univ, expect_product]
  have e1 (p : Equiv.Perm (Fin b.m)) := uniform_order_prefix hO (φ (orderedPrefix p F.insideSize))
  simp only [φ] at e1 ⊢
  simp only [e1]
  exact (uniform_order_prefix hI fun U => 𝔼 V ∈ slice b.N F.outsideSize,
    (F.test (rankPairRow b hm (U, V)))^4).symm

/-- **The fourth moment of `𝖲𝗎𝗉` at offset zero.** -/
theorem sup_fourth_moment {M M' : ℕ} {L L' : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (f' : PrivateRankTests b M' L') (hf' : f'.Valid) (u : Fin f.count) (u' : Fin f'.count)
    {H N : ℕ} (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ)) (hroom : TrialRoom b H N) (hM' : N + H ≤ M')
    (hNK : N ≤ b.K) (hNg : N ≤ b.g)
    (c : Fin a.n → ℝ) (P R : ℝ) {h χ : ℝ → ℝ} (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) {E t : ℝ} (hE : 𝔼 o, (f.cutoff o u : ℝ)^8 ≤ E)
    (hE' : 𝔼 o, (f'.cutoff o u' : ℝ)^8 ≤ E) (ht : 0 < t) (hEt : 2048 * E ≤ t^8) :
    let test : ℤ → Row a.n → Prop := fun l X => f'.test u' l X = true
    let G := stopFields b c P R χ stepRate N (trialProbability b f u hm c P h test) test
    𝔼 o : ChainOrders b, (∑ j, (G.sup j).value b ((chainOfOrders o).row 0))^4 ≤ (4 * t + 3)^4 := by
  intro test G
  set p := trialProbability b f u hm c P h test
  have hp (z A) : p z A ∈ Set.Icc (0:ℝ) 1 := by
    rcases (univ.filter fun o : ChainOrders b => aggregateRow b hm o z = A).eq_empty_or_nonempty
      with h0 | h0
    · simp [p, trialProbability, splitProbability, h0]
    · exact split_probability_mem _ h0 _ _ fun _ _ => (hh _).1
  let q (z : ℤ) : ℝ := min 1 (t^2 / (absOne z)^2)
  have hq (z : ℤ) : 0 < q z := lt_min one_pos (div_pos (by positivity) (pow_pos (abs_one_pos z) 2))
  have hQ : ∑ j : Fin G.count, q ((j : ℤ) - N) ≤ 4 * t + 3 :=
    (sum_fin_offset N q).trans_le (sum_capped N ht.le)
  refine (expect_sum_pow_four univ univ (fun j o => (G.sup j).value b ((chainOfOrders o).row 0))
    (fun j => q ((j : ℤ) - N)) (fun j _ => hq _) fun j _ => ?_).trans
    (pow_le_pow_left₀ (sum_nonneg fun j _ => (hq _).le) hQ 4)
  set z : ℤ := (j : ℤ) - N with hz
  have hzN : |z| ≤ (N : ℤ) := by
    have : (j : ℕ) < 2 * N + 1 := j.isLt
    rw [abs_le]; omega
  have hz' := abs_le.mp hzN
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hroom
  have h0 := field_moment_central b hm (by omega) (by omega) (G.sup j)
    (show b.K ≤ (2 * (b.K : ℤ) + z).toNat by omega) (show b.g ≤ (2 * (b.g : ℤ) - z).toNat by omega)
    (show (2 * (b.K : ℤ) + z).toNat ≤ b.m by omega) (show (2 * (b.g : ℤ) - z).toNat ≤ b.N by omega)
  have hpt (o : ChainOrders b) : (χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) *
      (p z (aggregateRow b hm o z) - stepRate z)))^4 ≤
      |p z (aggregateRow b hm o z) - stepRate z| ∧
      |p z (aggregateRow b hm o z) - stepRate z| ≤ 1 := by
    set v := p z (aggregateRow b hm o z) - stepRate z
    have hv : |v| ≤ 1 := by
      have h1 := hp z (aggregateRow b hm o z)
      have h2 := step_rate_mem z
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨?_, hv⟩
    have hx := hχ (z / R)
    have hy := hχ (score c (aggregateRow b hm o z) / P)
    have h3 : |χ (z / R) * (χ (score c (aggregateRow b hm o z) / P) * v)| ≤ |v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_left (mul_nonneg hy.1 (abs_nonneg _)) hx.2).trans
        (mul_le_of_le_one_left (abs_nonneg _) hy.2)
    rw [← (show Even 4 by decide).pow_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h3 4).trans
      (pow_le_of_le_one (abs_nonneg _) hv (by norm_num))
  have h1 := h0.trans (expect_le_expect fun o _ => (hpt o).1)
  have h8 (x : ℝ) : |x|^8 = x^8 := (show Even 8 by decide).pow_abs x
  have h2 := trial_probability_tail b hm f f' hf' u u' hcut ⟨⟨r1, r2⟩, r3, r4, r5⟩ hM' c P hh hzN
    (n := 8) (E := E) (by simpa only [h8] using hE) (by simpa only [h8] using hE')
  change _ ≤ (min 1 (t^2 / (absOne z)^2))^4
  rcases min_choice 1 (t^2 / (absOne z)^2) with h3 | h3 <;> rw [h3]
  · rw [one_pow]
    exact h1.trans ((expect_le_expect fun o _ => (hpt o).2).trans_eq (expect_const univ_nonempty 1))
  · refine h1.trans (h2.trans ?_)
    have hpos := abs_one_pos z
    refine (div_le_div_of_nonneg_right (c := (absOne z)^8) (show 8 * 2^8 * E ≤ t^8 by linarith)
      (by positivity)).trans_eq ?_
    rw [div_pow]; ring

end WindowLong
