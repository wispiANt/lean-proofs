module

public import Joined.Last.LevelsB

@[expose] public section

universe u v w

/-! Lemma 24 (a), (d): norms of `D g`, and the increments of `P_A g = D_{A,B} g(X_A)` along prefixes. -/
open Finset
open scoped BigOperators InnerProductSpace
set_option linter.unusedSectionVars false

namespace Last.Lev
variable {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {A B j : ℕ}

/-- a map with fibres of constant size takes the uniform law to the uniform law -/
theorem expect_fiber {κ : Type w} {μ : Type v} [decMu : DecidableEq μ] {U : Finset κ} {V : Finset μ} (f : κ → μ) (hf : ∀ u ∈ U, f u ∈ V) {q : ℕ}
    (hq : 0 < q) (h : ∀ v ∈ V, (U.filter fun u => f u = v).card = q) (g : μ → ℝ) : 𝔼 u ∈ U, g (f u) = 𝔼 v ∈ V, g v := by
  have h1 : (U.card : ℝ) = q * V.card := by
    have := card_eq_sum_card_fiberwise hf
    rw [this, sum_congr rfl h, sum_const, smul_eq_mul]; push_cast; ring
  have h2 : ∑ u ∈ U, g (f u) = q * ∑ v ∈ V, g v := by
    rw [← sum_fiberwise_of_maps_to hf, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2], sum_const, h v hv, nsmul_eq_mul]
  have : (0 : ℝ) < q := by exact_mod_cast hq
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, h1, h2, mul_div_mul_left _ _ this.ne']

/-- an iterated mean with inner sets of constant size -/
theorem expect_sigma_const {κ : Type w} {μ : κ → Type*} (U : Finset κ) (V : (k : κ) → Finset (μ k)) {p : ℕ}
    (h : ∀ u ∈ U, (V u).card = p) (g : (Σ k, μ k) → ℝ) : 𝔼 u ∈ U, 𝔼 v ∈ V u, g ⟨u, v⟩ = 𝔼 x ∈ U.sigma V, g x := by
  simp only [expect_eq_sum_div_card]
  rw [card_sigma, sum_congr rfl h, sum_const, smul_eq_mul, sum_sigma, sum_congr rfl fun u hu => by rw [h u hu], ← sum_div, div_div]
  push_cast; ring

/-- the mean of `g²` -/
noncomputable def ms (I : Finset α) (A : ℕ) (g : Finset α → ℝ) : ℝ := realExpect (powersetCard A I) (fun X => g X ^ 2)

theorem ms_apply (g : Finset α → ℝ) :
    ms I A g = 𝔼 X ∈ powersetCard A I, g X ^ 2 := rfl

theorem ms_eq (g : Finset α → ℝ) : ms I A g = ‖res I A g‖ ^ 2 / I.card.choose A := by
  rw [← real_inner_self_eq_norm_sq, inner_res, ms_apply, expect_eq_sum_div_card, card_powersetCard]
  simp only [sq]

theorem dis_one (hAB : A + B ≤ I.card) {X : Finset α} (hX : X ∈ powersetCard A I) : dis I B (fun _ => 1) X = 1 := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  rw [dis_apply, expect_const]
  exact powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset h1, h2]; omega)

theorem choose_id {M : ℕ} : (M.choose A * (M - A).choose B : ℝ) = M.choose B * (M - B).choose A := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial A B
  have h2 := Nat.choose_mul (n := M) (k := A + B) (s := A) (by omega)
  have h3 := Nat.choose_mul (n := M) (k := A + B) (s := B) (by omega)
  have h4 : (A + B).choose A = (A + B).choose B := Nat.choose_symm_add
  rw [Nat.add_sub_cancel_left] at h2; rw [Nat.add_sub_cancel_right] at h3
  exact_mod_cast h2.symm.trans ((congrArg _ h4).trans h3)

/-- Lemma 24 (a): `E (D g)² = Σ_j τ_j² E g_j²` -/
theorem ms_dis (hAB : A + B ≤ I.card) (g : Finset α → ℝ) :
    ms I A (dis I B g) = (∑ j ∈ range (B + 1), tsq B A I.card j * ‖pr I B j (res I B g)‖ ^ 2) / I.card.choose B := by
  have a0 : (0 : ℝ) < I.card.choose A := by exact_mod_cast Nat.choose_pos (by omega)
  have b0 : (0 : ℝ) < I.card.choose B := by exact_mod_cast Nat.choose_pos (by omega)
  have c0 : (0 : ℝ) < (I.card - A).choose B := by exact_mod_cast Nat.choose_pos (by omega)
  have d0 : (0 : ℝ) < (I.card - B).choose A := by exact_mod_cast Nat.choose_pos (by omega)
  have e1 : ⟪res I B g, D I B A (D I A B (res I B g))⟫_ℝ = ∑ j ∈ range (B + 1), tsq B A I.card j * ‖pr I B j (res I B g)‖ ^ 2 := by
    set x := res I B g
    have h1 : D I B A (D I A B x) = ∑ j ∈ range (B + 1), tsq B A I.card j • pr I B j x := by
      conv_lhs => rw [← pr_sum x, map_sum, map_sum]
      exact sum_congr rfl fun j _ => DD_scalar (by omega) (pr_mem x)
    rw [h1, inner_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [inner_smul_right, ← real_inner_self_eq_norm_sq]; congr 1
    rw [pr_symm, pr_of_mem (pr_mem x), ite_eq_left rfl]
  have h := D_adj hAB (res I B g) (D I A B (res I B g))
  rw [e1] at h
  rw [ms_eq, ← D_res, ← real_inner_self_eq_norm_sq, div_eq_div_iff a0.ne' b0.ne']
  have k := choose_id (A := A) (B := B) (M := I.card)
  refine mul_left_cancel₀ c0.ne' ?_
  calc _ = ((I.card - A).choose B * ⟪D I A B (res I B g), D I A B (res I B g)⟫_ℝ) * I.card.choose B := by ring
    _ = _ := by rw [h]; linear_combination -(∑ j ∈ range (B + 1), tsq B A I.card j * ‖pr I B j (res I B g)‖ ^ 2) * k

theorem ms_split (g : Finset α → ℝ) : ms I B g = (∑ j ∈ range (B + 1), ‖pr I B j (res I B g)‖ ^ 2) / I.card.choose B := by
  rw [ms_eq, norm_split]

theorem card_out {X : Finset α} (hX : X ∈ powersetCard A I) : (I \ X).card = I.card - A := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX; rw [card_sdiff_of_subset h1, h2]

/-- Lemma 24 (d): a martingale -/
theorem dis_mart (hAB : A + B < I.card) {X : Finset α} (hX : X ∈ powersetCard A I) (g : Finset α → ℝ) :
    𝔼 x ∈ I \ X, dis I B g (insert x X) = dis I B g X := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  have hc := card_out hX
  have e : ∀ x ∈ I \ X, (powersetCard B (I \ insert x X)).card = (I.card - (A + 1)).choose B := fun x hx => by
    rw [mem_sdiff] at hx
    rw [card_powersetCard, card_sdiff_of_subset (insert_subset hx.1 h1), card_insert_of_notMem hx.2, h2]
  simp only [dis_apply]
  rw [expect_sigma_const (μ := fun _ => Finset α) (I \ X) (fun x => powersetCard B (I \ insert x X)) e fun p => g p.2]
  refine expect_fiber (V := powersetCard B (I \ X)) (fun p : Σ _ : α, Finset α => p.2) ?_ (q := I.card - A - B) (by omega) ?_ g
  · rintro ⟨x, Y⟩ hp
    obtain ⟨-, hY⟩ := mem_sigma.mp hp
    exact powersetCard_mono (sdiff_subset_sdiff subset_rfl (subset_insert _ _)) hY
  · intro Y hY
    obtain ⟨y1, y2⟩ := mem_powersetCard.mp hY
    have : ((I \ X) \ Y).card = I.card - A - B := by rw [card_sdiff_of_subset y1, hc, y2]
    rw [← this]
    refine card_bij' (fun p _ => p.1) (fun x _ => ⟨x, Y⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x, Z⟩ hp
      obtain ⟨hq, rfl⟩ := mem_filter.mp hp
      obtain ⟨hx, hZ⟩ := mem_sigma.mp hq
      refine mem_sdiff.mpr ⟨hx, fun h => ?_⟩
      exact (mem_sdiff.mp ((mem_powersetCard.mp hZ).1 h)).2 (mem_insert_self _ _)
    · intro x hx
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hx, mem_powersetCard.mpr ⟨fun z hz => ?_, y2⟩⟩, rfl⟩
      obtain ⟨z1, z2⟩ := mem_sdiff.mp (y1 hz)
      refine mem_sdiff.mpr ⟨z1, fun h => ?_⟩
      rcases mem_insert.mp h with rfl | h
      · exact hx' hz
      · exact z2 h
    · rintro ⟨x, Z⟩ hp; obtain ⟨-, rfl⟩ := mem_filter.mp hp; rfl
    · intro x _; rfl

/-- a uniform `A`-set and a further uniform label -/
theorem add_label (g : Finset α → ℝ) :
    𝔼 X ∈ powersetCard A I, 𝔼 x ∈ I \ X, g (insert x X) = 𝔼 X ∈ powersetCard (A + 1) I, g X := by
  rw [expect_sigma_const (μ := fun _ => α) (powersetCard A I) (fun X => I \ X) (fun X hX => card_out hX) fun p => g (insert p.2 p.1)]
  refine expect_fiber (V := powersetCard (A + 1) I) (fun p : Σ _ : Finset α, α => insert p.2 p.1) ?_ (q := A + 1) (by omega) ?_ g
  · rintro ⟨X, x⟩ hp
    obtain ⟨hX, hx⟩ := mem_sigma.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
    obtain ⟨h3, h4⟩ := mem_sdiff.mp hx
    exact mem_powersetCard.mpr ⟨insert_subset h3 h1, by rw [card_insert_of_notMem h4, h2]⟩
  · intro Y hY
    obtain ⟨y1, y2⟩ := mem_powersetCard.mp hY
    rw [← y2]
    refine card_bij' (fun p _ => p.2) (fun x _ => ⟨Y.erase x, x⟩) ?_ ?_ ?_ ?_
    · rintro ⟨X, x⟩ hp; obtain ⟨-, rfl⟩ := mem_filter.mp hp; exact mem_insert_self _ _
    · intro x hx
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans y1, ?_⟩, ?_⟩, insert_erase hx⟩
      · rw [card_erase_of_mem hx, y2]; rfl
      · exact mem_sdiff.mpr ⟨y1 hx, notMem_erase _ _⟩
    · rintro ⟨X, x⟩ hp
      obtain ⟨hq, rfl⟩ := mem_filter.mp hp
      have := (mem_sdiff.mp (mem_sigma.mp hq).2).2
      simp only [erase_insert this]
    · intro x _; rfl

/-- the increments of the martingale -/
theorem incr_eq (hAB : A + B < I.card) (g : Finset α → ℝ) :
    𝔼 X ∈ powersetCard A I, 𝔼 x ∈ I \ X, (dis I B g (insert x X) - dis I B g X) ^ 2 =
      ms I (A + 1) (dis I B g) - ms I A (dis I B g) := by
  simp only [ms_apply]
  rw [← add_label fun X => dis I B g X ^ 2, ← expect_sub_distrib]
  refine expect_congr rfl fun X hX => ?_
  have ne : (I \ X).Nonempty := card_pos.mp (by rw [card_out hX]; omega)
  have m := dis_mart hAB hX g
  calc _ = 𝔼 x ∈ I \ X, (dis I B g (insert x X) ^ 2 - (2 * dis I B g X) * dis I B g (insert x X) + dis I B g X ^ 2) :=
        expect_congr rfl fun x _ => by ring
    _ = _ := by rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, m, expect_const ne]; ring

theorem mul_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (j : ℕ) : j * q ^ j ≤ 1 / (1 - q) := by
  have h : (j : ℝ) * q ^ j ≤ ∑ i ∈ range j, q ^ i := by
    rw [← nsmul_eq_mul]
    calc _ = (range j).card • q ^ j := by rw [card_range]
      _ ≤ _ := card_nsmul_le_sum _ _ _ fun i hi => pow_le_pow_of_le_one h0 h1.le (mem_range.mp hi).le
  refine h.trans ?_
  have := geom_sum_mul q j
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ q ^ j := by positivity
  linarith

theorem tsq_nonneg (A B M j : ℕ) : 0 ≤ tsq A B M j := mul_nonneg (cf_nonneg _ _ _ _) (cf_nonneg _ _ _ _)

/-- the change of `τ_j²` when `A` grows by one -/
theorem tsq_step {M : ℕ} (hAB : A + 1 + B ≤ M) :
    tsq B (A + 1) M j - tsq B A M j ≤ j * (1 / (A + 1 : ℕ) + 1 / (M - A : ℕ)) * tsq B (A + 1) M j := by
  rcases Nat.lt_or_ge (A + 1) j with h | h
  · have : tsq B (A + 1) M j = 0 := by unfold tsq cf; rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    rw [this]; have := tsq_nonneg B A M j; linarith
  rcases Nat.lt_or_ge B j with h' | h'
  · have : tsq B (A + 1) M j = 0 := by unfold tsq cf; rw [Nat.descFactorial_eq_zero_iff_lt.mpr h']; simp
    rw [this]; have := tsq_nonneg B A M j; linarith
  obtain ⟨m, rfl⟩ : ∃ m, M = A + 1 + m := ⟨M - (A + 1), by omega⟩
  have e1 : A + 1 + m - A = m + 1 := by omega
  have e2 : A + 1 + m - (A + 1) = m := by omega
  have f1 := Nat.succ_descFactorial A j
  have f2 := Nat.succ_descFactorial m j
  have f1' : ((A + 1 : ℕ) - j : ℝ) * (A + 1).descFactorial j = (A + 1 : ℕ) * A.descFactorial j := by
    rw [← Nat.cast_sub h]; exact_mod_cast f1
  have f2' : ((m + 1 : ℕ) - j : ℝ) * (m + 1).descFactorial j = (m + 1 : ℕ) * m.descFactorial j := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast f2
  have d1 : (0 : ℝ) < m.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have d2 : (0 : ℝ) < (m + 1).descFactorial j := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have a0 : (0 : ℝ) < (A + 1 : ℕ) := by positivity
  have m0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key : tsq B A (A + 1 + m) j = (1 - j / (A + 1 : ℕ)) * (1 - j / (m + 1 : ℕ)) * tsq B (A + 1) (A + 1 + m) j := by
    have g1 : (A.descFactorial j : ℝ) = (1 - j / (A + 1 : ℕ)) * (A + 1).descFactorial j := by
      field_simp; linarith
    have g2 : 1 / ((m + 1).descFactorial j : ℝ) = (1 - j / (m + 1 : ℕ)) * (1 / m.descFactorial j) := by
      field_simp; linarith
    unfold tsq cf; rw [e1, e2, g1, div_eq_mul_one_div (B.descFactorial j : ℝ) ((m + 1).descFactorial j), g2]; ring
  rw [key, e1]
  have t0 := tsq_nonneg B (A + 1) (A + 1 + m) j
  have p : 0 ≤ (j : ℝ) / (A + 1 : ℕ) * (j / (m + 1 : ℕ)) * tsq B (A + 1) (A + 1 + m) j := by positivity
  have : (j : ℝ) * (1 / (A + 1 : ℕ) + 1 / (m + 1 : ℕ)) = j / (A + 1 : ℕ) + j / (m + 1 : ℕ) := by ring
  rw [this]; linarith

theorem ratio_le {M : ℕ} {p₁ : ℝ} (hp : 0 < p₁) (h : (A : ℝ) + B + p₁ * M ≤ M) (hA : A < M) : (B : ℝ) / (M - A : ℕ) ≤ 1 - p₁ := by
  have h1 : ((M - A : ℕ) : ℝ) = M - A := Nat.cast_sub hA.le
  have h2 : (0 : ℝ) < (M - A : ℕ) := by exact_mod_cast (by omega : 0 < M - A)
  rw [div_le_iff₀ h2, h1]
  have : 0 ≤ p₁ * A := by positivity
  linarith

/-- Lemma 24 (d): `E (P_{A+1} g - P_A g)² ≤ (C / M) Var g`; the mean over `X = X_A` and the next label `x` -/
theorem prefix_incr {p₁ : ℝ} (hp : 0 < p₁) (hA : p₁ * I.card ≤ (A : ℝ) + 1) (hI : 0 < I.card)
    (h : (A : ℝ) + 1 + B + p₁ * I.card ≤ I.card) (g : Finset α → ℝ) (a : ℝ) :
    𝔼 X ∈ powersetCard A I, 𝔼 x ∈ I \ X, (dis I B g (insert x X) - dis I B g X) ^ 2 ≤
      2 / (p₁ ^ 2 * I.card) * 𝔼 Y ∈ powersetCard B I, (g Y - a) ^ 2 := by
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast hI
  have pM : 0 < p₁ * I.card := by positivity
  have hAB : A + 1 + B < I.card := by
    have : ((A + 1 + B : ℕ) : ℝ) < I.card := by push_cast; linarith
    exact_mod_cast this
  have shift : ∀ X ∈ powersetCard A I, ∀ x ∈ I \ X, dis I B g (insert x X) - dis I B g X =
      dis I B (fun Y => g Y - a) (insert x X) - dis I B (fun Y => g Y - a) X := fun X hX x hx => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
    have e : (fun Y => g Y - a) = g - a • (fun _ => (1 : ℝ)) := by funext Y; simp
    have hx' : insert x X ∈ powersetCard (A + 1) I := mem_powersetCard.mpr
      ⟨insert_subset (mem_sdiff.mp hx).1 h1, by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, h2]⟩
    rw [e, map_sub, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [dis_one (by omega) hX, dis_one (by omega) hx']; ring
  rw [expect_congr rfl fun X hX => expect_congr rfl fun x hx => by rw [shift X hX x hx], incr_eq (by omega)]
  set g' := fun Y => g Y - a
  change _ ≤ _ * ms I B g'
  rw [ms_dis (by omega), ms_dis (by omega), ms_split g', ← sub_div, ← sum_sub_distrib, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by positivity)
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ((tsq_step (by omega)).trans ?_) (by positivity)
  have p1 : p₁ < 1 := by
    have h0 : (0 : ℝ) ≤ A := by positivity
    have h0' : (0 : ℝ) ≤ B := by positivity
    have : p₁ * I.card < 1 * I.card := by linarith
    exact lt_of_mul_lt_mul_right this M0.le
  have q1 : tsq B (A + 1) I.card j ≤ (1 - p₁) ^ j := by
    have r1 := cf_le (A := A + 1) (B := B) (j := j) (M := I.card) (by omega) (by omega)
    have r2 := cf_le (A := B) (B := A + 1) (j := j) (M := I.card) (by omega) (by omega)
    have s1 := ratio_le (A := A + 1) (B := B) hp (by push_cast; linarith) (by omega : A + 1 < I.card)
    have s2 := ratio_le (A := B) (B := A + 1) hp (by push_cast; linarith) (by omega : B < I.card)
    unfold tsq
    calc _ ≤ 1 * (1 - p₁) ^ j := mul_le_mul (r2.trans (pow_le_one₀ (by positivity) (s2.trans (by linarith)))) (r1.trans (by gcongr))
            (cf_nonneg _ _ _ _) zero_le_one
      _ = _ := one_mul _
  have q2 := mul_pow_le (q := 1 - p₁) (by linarith) (by linarith) j
  have q3 : 1 / ((A + 1 : ℕ) : ℝ) + 1 / (I.card - A : ℕ) ≤ 2 / (p₁ * I.card) := by
    have u1 : 1 / ((A + 1 : ℕ) : ℝ) ≤ 1 / (p₁ * I.card) := by gcongr; push_cast; exact hA
    have u2 : 1 / ((I.card - A : ℕ) : ℝ) ≤ 1 / (p₁ * I.card) := by
      gcongr; rw [Nat.cast_sub (by omega)]
      have : (0 : ℝ) ≤ B := by positivity
      linarith
    have : 2 / (p₁ * I.card) = 1 / (p₁ * I.card) + 1 / (p₁ * I.card) := by ring
    linarith
  calc _ = (1 / ((A + 1 : ℕ) : ℝ) + 1 / (I.card - A : ℕ)) * (j * tsq B (A + 1) I.card j) := by ring
    _ ≤ 2 / (p₁ * I.card) * (1 / (1 - (1 - p₁))) := by
      gcongr
      · exact mul_nonneg (by positivity) (tsq_nonneg _ _ _ _)
      · exact (by gcongr : (j : ℝ) * tsq B (A + 1) I.card j ≤ j * (1 - p₁) ^ j).trans q2
    _ = _ := by rw [sub_sub_cancel]; field_simp

end Last.Lev
