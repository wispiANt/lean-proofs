module

public import FixedProof.Locate.PerDesign

@[expose] public section

/-! One good design, averaged over the words: the packet comparison for the family itself. -/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- all rows of a design that share the scores `v`. `G i` is the row test, `Δ i` the shift of the score. -/
structure Rows {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (v : ι → Fin r → ℝ) (G : Fin r → Finset (ι → Fin r)) : Prop where
  zero : ∀ p, ∑ j, v p j = 0
  up : ∃ o : ι → Fin r → ℕ, (∀ p, Function.Injective (o p)) ∧ (∀ p j j', o p j ≤ o p j' → v p j ≤ v p j') ∧
    ∀ i, ∀ ω ∈ G i, ∀ p j, o p (ω p) ≤ o p j → Function.update ω p j ∈ G i
  free : ∀ X : Fin r → ι → Fin r, (∀ p, Function.Bijective fun i => X i p) → ¬ ∀ i, X i ∈ G i

lemma sum_expect_div {r : ℕ} [NeZero r] {ι : Type*} [Fintype ι] (f : ι → Fin r → ℝ) : ∑ p, 𝔼 j, f p j = ∑ p, (∑ j, f p j) / r := by
  refine sum_congr rfl fun p _ => ?_
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]

lemma score_update {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (v : ι → Fin r → ℝ) (ω : ι → Fin r) (p : ι) (j : Fin r) :
    score v (Function.update ω p j) = score v ω - v p (ω p) + v p j := by
  unfold score
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ (fun q => v q (ω q)) (mem_univ p), Function.update_self]
  have : ∑ q ∈ univ.erase p, v q (Function.update ω p j q) = ∑ q ∈ univ.erase p, v q (ω q) :=
    sum_congr rfl fun q hq => by rw [Function.update_of_ne (ne_of_mem_erase hq)]
  rw [this]; ring

lemma score_smul {ι : Type} [Fintype ι] {r : ℕ} (v : ι → Fin r → ℝ) (a : ℝ) (ω : ι → Fin r) :
    score (fun p j => a * v p j) ω = a * score v ω := by unfold score; rw [mul_sum]

lemma score_rows {ι : Type} [Fintype ι] {r : ℕ} {v : ι → Fin r → ℝ} (h0 : ∀ p, ∑ j, v p j = 0) {X : Fin r → ι → Fin r}
    (hX : ∀ p, Function.Bijective fun i => X i p) : ∑ i, score v (X i) = 0 := by
  unfold score; rw [sum_comm]
  exact sum_eq_zero fun p _ => by rw [← h0 p]; exact (Equiv.ofBijective _ (hX p)).sum_comp (v p)

/-- the modified test is closed upwards and free -/
lemma Rows.modify {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 2 ≤ r) {v : ι → Fin r → ℝ} {G : Fin r → Finset (ι → Fin r)} (h : Rows v G)
    {δ : ℝ} (hδ : 0 < δ) :
    Rows v fun i => univ.filter fun ω => -δ ≤ score v ω ∧ (ω ∈ G i ∨ ((r : ℝ) - 1) * δ < score v ω) := by
  obtain ⟨z, ⟨o, o1, o2, o3⟩, fr⟩ := h
  refine ⟨z, ⟨o, o1, o2, fun i ω hω p j hj => ?_⟩, fun X hX hall => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hω ⊢
    have := o2 p _ _ hj
    rw [score_update]
    exact ⟨by linarith [hω.1], hω.2.imp (fun h => o3 i ω h p j hj) fun h => by linarith⟩
  · simp only [mem_filter, mem_univ, true_and] at hall
    have s0 := score_rows z hX
    by_cases hc : ∀ i, X i ∈ G i
    · exact fr X hX hc
    · push Not at hc
      obtain ⟨i, hi⟩ := hc
      have h1 := (hall i).2.resolve_left hi
      rw [← add_sum_erase _ _ (mem_univ i)] at s0
      have h2 : ∑ l ∈ univ.erase i, -δ ≤ ∑ l ∈ univ.erase i, score v (X l) := sum_le_sum fun l _ => (hall l).1
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at h2
      push_cast at h2; linarith

set_option maxHeartbeats 800000 in
/-- **the inequality on one good design.** `S` is the variance of the score, `c₁ ≤ S ≤ 1`. -/
theorem per_design {r : ℕ} (hr : 3 ≤ r) (hP : PacketComparison r) {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ 1 ∧ ∀ κ₁ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ → ∃ c0 C : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → Fin r → ℝ) (G : Fin r → Finset (ι → Fin r)) (Δ : Fin r → ℝ) (τ : ℝ),
      Rows v G → c₁ ≤ ∑ p, (∑ j, v p j ^ 2) / r → ∑ p, (∑ j, v p j ^ 2) / r ≤ 1 → (∀ p j, |v p j| ≤ τ) → 0 ≤ τ →
      (∀ i, |Δ i| ≤ κ₁ / 2) →
      𝔼 i, 𝔼 ω, (test (G i) ω + c0 * (evB κ₁ (test (G i) ω) (score v ω + Δ i) +
          |test (G i) ω - hv (score v ω + Δ i)| * min |score v ω + Δ i| 1)) ≤
        1 / 2 + C * τ + C * 𝔼 i, (wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) +
          pw (𝔼 ω, (evA κ₂ (test (G i) ω) (score v ω + Δ i) + evB κ₂ (test (G i) ω) (score v ω + Δ i)))) +
        2 * 𝔼 i, 𝔼 ω, evA κ₂ (test (G i) ω) (score v ω + Δ i) := by
  haveI : NeZero r := ⟨by omega⟩
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δr, hδr, hP⟩ := hP
  set δ := min δr 1 with hδ
  have δ0 : 0 < δ := lt_min hδr one_pos
  have δ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨CP, c', CP0, c'0, hP⟩ := hP δ δ0 (min_le_left _ _)
  set σ := √c₁ with hσ
  have σ0 : 0 < σ := Real.sqrt_pos.2 hc₁
  have σ1 : σ ≤ 1 := Real.sqrt_le_one.2 hc₁'
  refine ⟨δ * σ / 2, by positivity, by nlinarith, fun κ₁ hκ1 hκ12 => ?_⟩
  set κ₂ := δ * σ / 2 with hκ2
  have κ21 : κ₁ ≤ 1 := hκ12.trans (by rw [hκ2]; nlinarith)
  set c0 := min (1 / 2) (c' * κ₁ / 4) with hc0
  have c00 : 0 < c0 := lt_min (by norm_num) (by positivity)
  have c01 : c0 ≤ 1 / 2 := min_le_left _ _
  have c02 : 4 * c0 ≤ c' * κ₁ := by have := min_le_right (1 / 2) (c' * κ₁ / 4); linarith
  have c03 : 4 * c0 ≤ c' := c02.trans (by nlinarith)
  set K := 3 / σ with hK
  have K3 : 3 ≤ K := by rw [hK, le_div_iff₀ σ0]; linarith
  set R := √(3 * (r : ℝ)) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have pK0 : 0 ≤ pw K := pw_nonneg (by linarith)
  refine ⟨c0, (CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) + 2 * K, c00, c01, ?_, fun ι _ _ v G Δ τ hRow hS hS1 hτ τ0 hΔ => ?_⟩
  · have : 0 ≤ (CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) := by positivity
    linarith
  set S := ∑ p, (∑ j, v p j ^ 2) / r with hSd
  set β := √S with hβ
  have S0 : 0 < S := hc₁.trans_le hS
  have β0 : 0 < β := Real.sqrt_pos.2 S0
  have β1 : β ≤ 1 := Real.sqrt_le_one.2 hS1
  have βσ : σ ≤ β := Real.sqrt_le_sqrt hS
  have β2 : β ^ 2 = S := Real.sq_sqrt S0.le
  set v' : ι → Fin r → ℝ := fun p j => β⁻¹ * v p j with hv'
  have sv : ∀ ω, β * score v' ω = score v ω := fun ω => by rw [hv', score_smul]; field_simp
  have z' : ∀ p, ∑ j, v' p j = 0 := fun p => by simp only [hv', ← mul_sum, hRow.zero, mul_zero]
  have n' : ∑ p, (∑ j, v' p j ^ 2) / r = 1 := by
    have : ∀ p, (∑ j, v' p j ^ 2) / r = (β ^ 2)⁻¹ * ((∑ j, v p j ^ 2) / r) := fun p => by
      simp only [hv', mul_pow, ← mul_sum, inv_pow]; ring
    simp only [this, ← mul_sum]; rw [← hSd, β2, inv_mul_cancel₀ S0.ne']
  have t' : ∀ p j, |v' p j| ≤ τ / σ := fun p j => by
    simp only [hv']; rw [abs_mul, abs_of_pos (inv_pos.2 β0), inv_mul_eq_div]
    exact div_le_div₀ τ0 (hτ p j) σ0 βσ
  have row' : Rows v' G := by
    obtain ⟨o, o1, o2, o3⟩ := hRow.up
    exact ⟨z', ⟨o, o1, fun p j j' h => mul_le_mul_of_nonneg_left (o2 p j j' h) (inv_pos.2 β0).le, o3⟩, hRow.free⟩
  have rowf := row'.modify (by omega) δ0
  set f : Fin r → Finset (ι → Fin r) := fun i => univ.filter fun ω => -δ ≤ score v' ω ∧ (ω ∈ G i ∨ ((r : ℝ) - 1) * δ < score v' ω) with hf
  obtain ⟨o, o1, o2, o3⟩ := rowf.up
  have main := hP ι v' o (τ / σ) f z' n' t' o1 o2 o3 (fun i ω => by
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · simp only [hf, mem_filter, mem_univ, true_and] at h2; linarith [h2.1]
    · simp only [hf, mem_filter, mem_univ, true_and]
      have : 0 < ((r : ℝ) - 1) * δ := mul_pos (by linarith) δ0
      exact ⟨by linarith, Or.inr h1⟩) rowf.free
  have bδ : δ ≤ ((r : ℝ) - 1) * δ := by nlinarith
  have hκδ : κ₁ / 2 ≤ δ * σ / 4 := by linarith
  -- pointwise
  have ft : ∀ i ω, test (f i) ω = if -δ ≤ score v' ω ∧ (test (G i) ω = 1 ∨ ((r : ℝ) - 1) * δ < score v' ω) then 1 else 0 := fun i ω => by
    unfold test
    by_cases h : ω ∈ G i <;> simp [hf, h]
  have g01 : ∀ i ω, test (G i) ω = 0 ∨ test (G i) ω = 1 := fun i ω => by unfold test; split <;> simp
  set L : Fin r → (ι → Fin r) → ℝ := fun i ω => if |β * score v' ω| ≤ 3 * |Δ i| then 1 else 0 with hL
  have pt : ∀ i ω, test (G i) ω + c0 * (evB κ₁ (test (G i) ω) (score v ω + Δ i) +
      |test (G i) ω - hv (score v ω + Δ i)| * min |score v ω + Δ i| 1) ≤
      (test (f i) ω - sgn v' ω) + sgn v' ω + c' * (|test (f i) ω - sgn v' ω| * |score v' ω|) +
        2 * evA κ₂ (test (G i) ω) (score v ω + Δ i) + 2 * (|Δ i| * L i ω) := fun i ω => by
    have := pointwise (κ₂ := κ₂) (g01 i ω) β0 β1 hκ1 (ft i ω) (s := sgn v' ω) rfl δ0 (by linarith : 0 < ((r : ℝ) - 1) * δ) c00 c01 c03 c02 (hΔ i)
      (fun h => by
        have h1 : β * score v' ω ≤ σ * -δ := by nlinarith
        have := le_abs_self (Δ i); have := hΔ i
        rw [hκ2]; linarith)
    rw [sv] at this
    have A0 := (evA_mem κ₂ (test (G i) ω) (score v ω + Δ i)).1
    have L0 : 0 ≤ |Δ i| * L i ω := mul_nonneg (abs_nonneg _) (by simp only [hL]; split <;> norm_num)
    have h1 : (1 + 2 * c0) * evA κ₂ (test (G i) ω) (score v ω + Δ i) ≤ 2 * evA κ₂ (test (G i) ω) (score v ω + Δ i) := by nlinarith
    have h2 : 4 * c0 * (|Δ i| * L i ω) ≤ 2 * (|Δ i| * L i ω) := by nlinarith
    simp only [hL, sv] at h2 L0 ⊢
    linarith
  -- small ball
  have ball : ∀ i, 𝔼 ω, L i ω ≤ K * (|Δ i| + τ) := fun i => by
    have h1 := score_ball z' n' t' (a := 3 * |Δ i| / β) (by positivity)
    have h2 : ∀ ω, L i ω = if |score v' ω| ≤ 3 * |Δ i| / β then 1 else 0 := fun ω => by
      simp only [hL, abs_mul, abs_of_pos β0, le_div_iff₀ β0, mul_comm β]
    simp only [h2]
    refine h1.trans ?_
    have h3 : 3 * |Δ i| / β ≤ 3 * |Δ i| / σ := by gcongr
    have : K * (|Δ i| + τ) = 3 * |Δ i| / σ + 3 * (τ / σ) := by rw [hK]; ring
    have : 0 ≤ τ / σ := by positivity
    linarith
  have L01 : ∀ i ω, 0 ≤ L i ω ∧ L i ω ≤ 1 := fun i ω => by simp only [hL]; split <;> norm_num
  have Lm : ∀ i, 0 ≤ 𝔼 ω, L i ω := fun i => ex_nonneg fun ω => (L01 i ω).1
  -- the word projections
  set ev : Fin r → (ι → Fin r) → ℝ := fun i ω => evA κ₂ (test (G i) ω) (score v ω + Δ i) + evB κ₂ (test (G i) ω) (score v ω + Δ i) with hev
  have ev01 : ∀ i ω, 0 ≤ ev i ω ∧ ev i ω ≤ 1 := fun i ω =>
    ⟨add_nonneg (evA_mem _ _ _).1 (evB_mem _ _ _).1, evAB _ _ _⟩
  have evt : ∀ {e g : (ι → Fin r) → ℝ}, (∀ ω, 0 ≤ e ω ∧ e ω ≤ 1) → (∀ ω, |g ω| ≤ e ω) → wordSq g ≤ R * pw (𝔼 ω, e ω) := fun {e g} he hg => by
    have e0 : 0 ≤ 𝔼 ω, e ω := ex_nonneg fun ω => (he ω).1
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg R0 (pw_nonneg e0)) |>.2
    rw [mul_pow, pw_sq e0, hR, Real.sq_sqrt (by positivity)]; exact wordSq_event hr he hg
  have ws : ∀ i, wordSq (fun ω => test (f i) ω - sgn v' ω) ≤
      2 * wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + 4 * R * pw K * pw (|Δ i| + τ) + 4 * R * pw (𝔼 ω, ev i ω) := fun i => by
    have e : (fun ω => test (f i) ω - sgn v' ω) = fun ω => (test (G i) ω - hv (score v ω + Δ i)) +
        ((hv (score v ω + Δ i) - sgn v' ω) + (test (f i) ω - test (G i) ω)) := by ext ω; ring
    rw [e]
    have h1 := wordSq_add_le (fun ω => test (G i) ω - hv (score v ω + Δ i))
      fun ω => (hv (score v ω + Δ i) - sgn v' ω) + (test (f i) ω - test (G i) ω)
    have h2 := wordSq_add_le (fun ω => hv (score v ω + Δ i) - sgn v' ω) fun ω => test (f i) ω - test (G i) ω
    have h3 : wordSq (fun ω => hv (score v ω + Δ i) - sgn v' ω) ≤ R * pw (𝔼 ω, L i ω) := evt (L01 i) fun ω => by
      have hs : sgn v' ω = hv (score v ω) := by
        unfold sgn hv; rw [← sv ω]
        have : 0 ≤ β * score v' ω ↔ 0 ≤ score v' ω := mul_nonneg_iff_of_pos_left β0
        simp only [this]
      rw [hs]; simp only [hL, sv]
      unfold hv
      have b1 := le_abs_self (Δ i); have b2 := neg_abs_le (Δ i)
      by_cases x1 : 0 ≤ score v ω + Δ i <;> by_cases x2 : 0 ≤ score v ω
      · simp only [x1, x2, ite_true, sub_self, abs_zero]; split <;> norm_num
      · have : |score v ω| ≤ 3 * |Δ i| := by rw [abs_of_neg (not_le.1 x2)]; linarith
        simp [x1, x2, this]
      · have : |score v ω| ≤ 3 * |Δ i| := by rw [abs_of_nonneg x2]; linarith [not_le.1 x1]
        simp [x1, x2, this]
      · simp only [x1, x2, ite_false, sub_self, abs_zero]; split <;> norm_num
    have h4 : wordSq (fun ω => test (f i) ω - test (G i) ω) ≤ R * pw (𝔼 ω, ev i ω) := evt (ev01 i) fun ω => by
      rw [ft]
      have b1 := le_abs_self (Δ i); have b2 := neg_abs_le (Δ i); have b3 := hΔ i
      have e01 := (ev01 i ω).1
      have svω := sv ω
      rcases g01 i ω with h | h
      · rw [h]
        by_cases x : ((r : ℝ) - 1) * δ < score v' ω
        · have x1 : -δ ≤ score v' ω := by linarith
          have x2 : κ₂ ≤ score v ω + Δ i := by
            have : σ * δ ≤ β * score v' ω := mul_le_mul βσ (by linarith) δ0.le β0.le
            rw [← svω]; linarith
          simp only [x, x1, or_true, and_true, ite_true, hev, h, evA, evB, x2]; norm_num
        · simp only [x, or_false, zero_ne_one, and_false, ite_false, sub_self, abs_zero]; exact e01
      · rw [h]
        by_cases x : -δ ≤ score v' ω
        · simp only [x, true_or, and_true, ite_true, sub_self, abs_zero]; exact e01
        · have x2 : score v ω + Δ i ≤ -κ₂ := by
            have : β * score v' ω ≤ σ * -δ := by nlinarith [not_le.1 x]
            rw [← svω]; linarith
          simp only [x, false_and, ite_false, hev, h, evA, evB, x2]; norm_num
    have h5 : pw (𝔼 ω, L i ω) ≤ pw K * pw (|Δ i| + τ) := (pw_mono (Lm i) (ball i)).trans_eq (pw_mul (by linarith))
    have h6 := mul_le_mul_of_nonneg_left h5 R0
    linarith
  -- averages
  have avg1 := ex_mono (Ω := Fin r) fun i => ex_mono (pt i)
  refine avg1.trans ?_
  have half := score_half z' n' t'
  have split1 : 𝔼 i : Fin r, 𝔼 ω, ((test (f i) ω - sgn v' ω) + sgn v' ω + c' * (|test (f i) ω - sgn v' ω| * |score v' ω|) +
        2 * evA κ₂ (test (G i) ω) (score v ω + Δ i) + 2 * (|Δ i| * L i ω)) =
      (𝔼 i, 𝔼 ω, (test (f i) ω - sgn v' ω)) + 𝔼 ω, sgn v' ω + c' * 𝔼 i, 𝔼 ω, |test (f i) ω - sgn v' ω| * |score v' ω| +
        2 * 𝔼 i, 𝔼 ω, evA κ₂ (test (G i) ω) (score v ω + Δ i) + 2 * 𝔼 i, |Δ i| * 𝔼 ω, L i ω := by
    have h : ∀ i : Fin r, 𝔼 ω, ((test (f i) ω - sgn v' ω) + sgn v' ω + c' * (|test (f i) ω - sgn v' ω| * |score v' ω|) +
        2 * evA κ₂ (test (G i) ω) (score v ω + Δ i) + 2 * (|Δ i| * L i ω)) =
        (𝔼 ω, (test (f i) ω - sgn v' ω)) + 𝔼 ω, sgn v' ω + c' * (𝔼 ω, |test (f i) ω - sgn v' ω| * |score v' ω|) +
        2 * (𝔼 ω, evA κ₂ (test (G i) ω) (score v ω + Δ i)) + 2 * (|Δ i| * 𝔼 ω, L i ω) := fun i => by
      rw [ex_add, ex_add, ex_add, ex_add, ex_mul, ex_mul, ex_mul, ex_mul]
    rw [expect_congr rfl fun i _ => h i]
    rw [ex_add, ex_add, ex_add, ex_add, ex_mul, ex_mul, ex_mul, Fintype.expect_const]
  rw [split1]
  have w1 : 𝔼 i, wordSq (fun ω => test (f i) ω - sgn v' ω) ≤ (2 + 4 * R * pw K + 4 * R) *
      𝔼 i, (wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) := by
    rw [← ex_mul]
    refine ex_mono fun i => (ws i).trans ?_
    have a1 := wordSq_nonneg fun ω => test (G i) ω - hv (score v ω + Δ i)
    have a2 : 0 ≤ pw (|Δ i| + τ) := pw_nonneg (by positivity)
    have a3 : 0 ≤ pw (𝔼 ω, ev i ω) := pw_nonneg (ex_nonneg fun ω => (ev01 i ω).1)
    have a4 : 0 ≤ R * pw K := mul_nonneg R0 pK0
    nlinarith [mul_nonneg R0 a1, mul_nonneg R0 a2, mul_nonneg R0 a3, mul_nonneg a4 a1, mul_nonneg a4 a3]
  have w2 : 𝔼 i, |Δ i| * 𝔼 ω, L i ω ≤ K * (𝔼 i, (wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) + τ) := by
    have eq : K * (𝔼 i, (wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) + τ) =
        𝔼 i, K * ((wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) + τ) := by
      have h1 := ex_add (Ω := Fin r) (fun i => wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) fun _ => τ
      rw [Fintype.expect_const] at h1
      rw [ex_mul, h1]
    rw [eq]
    refine ex_mono fun i => ?_
    have a1 := wordSq_nonneg fun ω => test (G i) ω - hv (score v ω + Δ i)
    have a3 : 0 ≤ pw (𝔼 ω, ev i ω) := pw_nonneg (ex_nonneg fun ω => (ev01 i ω).1)
    have d0 := abs_nonneg (Δ i)
    have a5 : |Δ i| * 𝔼 ω, L i ω ≤ K * (|Δ i| * (|Δ i| + τ)) := by
      calc _ ≤ |Δ i| * (K * (|Δ i| + τ)) := by gcongr; exact ball i
        _ = _ := by ring
    have a6 : |Δ i| * (|Δ i| + τ) ≤ pw (|Δ i| + τ) + τ := by
      have d1 : |Δ i| ≤ 1 / 2 := (hΔ i).trans (by linarith)
      by_cases h : |Δ i| + τ ≤ 1
      · have := sq_le_pw (x := |Δ i| + τ) (by positivity) h; nlinarith
      · have : |Δ i| + τ ≤ pw (|Δ i| + τ) := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 (not_le.1 h).le)
        nlinarith
    refine a5.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    generalize wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) = A1 at a1 ⊢
    generalize pw (𝔼 ω, ev i ω) = A3 at a3 ⊢
    linarith
  set W := 𝔼 i, (wordSq (fun ω => test (G i) ω - hv (score v ω + Δ i)) + pw (|Δ i| + τ) + pw (𝔼 ω, ev i ω)) with hW
  have w3 := mul_le_mul_of_nonneg_left w1 CP0.le
  have e1 : ((CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) + 2 * K) * τ = CP * (τ / σ) + 8 * (τ / σ) +
      CP * (2 + 4 * R * pw K + 4 * R) * τ + 2 * K * τ := by ring
  have e2 : 0 ≤ CP * (2 + 4 * R * pw K + 4 * R) * τ := by positivity
  have W0 : 0 ≤ W := ex_nonneg fun i => by
    have a1 := wordSq_nonneg fun ω => test (G i) ω - hv (score v ω + Δ i)
    have a2 : 0 ≤ pw (|Δ i| + τ) := pw_nonneg (by positivity)
    have a3 : 0 ≤ pw (𝔼 ω, ev i ω) := pw_nonneg (ex_nonneg fun ω => (ev01 i ω).1)
    positivity
  have e3 : 0 ≤ (CP + 8) / σ * W := by positivity
  change _ ≤ 1 / 2 + ((CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) + 2 * K) * τ +
    ((CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) + 2 * K) * W + 2 * _
  rw [e1]
  have e4 : ((CP + 8) / σ + CP * (2 + 4 * R * pw K + 4 * R) + 2 * K) * W = (CP + 8) / σ * W + CP * ((2 + 4 * R * pw K + 4 * R) * W) + 2 * K * W := by ring
  rw [e4]
  have w4 := mul_le_mul_of_nonneg_left w2 (by norm_num : (0 : ℝ) ≤ 2)
  have e5 : 2 * (K * (W + τ)) = 2 * K * W + 2 * K * τ := by ring
  rw [e5] at w4
  linarith only [main, half, w3, w4, e2, e3]

end Locate
