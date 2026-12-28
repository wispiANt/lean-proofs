module

public import Joined.Short.LowerFinite
public import Joined.Short.LowerSizes
public import Joined.Short.WeightExpansion

@[expose] public section

/-! **Lemma 30.2**, the lower bound for the cutoff of the modified test. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

/-- The summed error of the weight expansion. -/
noncomputable def summedError {a : Parameters} (b : Split a) (x : ℝ) : ℝ :=
  x^2 / b.K + x^4 / (b.K : ℝ)^2 + (b.α + b.β) * x^3 / b.K + (b.α + b.β)^2 * x^3 +
    (b.α + b.β) * x^4 / b.K

theorem signed_weight_le {a : Parameters} {b : Split a} {Ω F : ℝ} (hW : 0 < b.W 0) (hP : 0 < b.P)
    (hc : 0 ≤ b.cStar) (hl : 0 ≤ b.ell) (hr : 0 ≤ b.α + b.β) (hF : 0 ≤ F)
    (h : ∀ j : ℤ, |(j : ℝ)| ≤ Ω →
      |b.W j / b.W 0 - Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) - b.ell * j| ≤
        F * weightError b |(j : ℝ)|) {T : ℤ} (hT : |(T : ℝ)| ≤ Ω) :
    signedSum b.W T ≤ b.W 0 * (b.P * psi b.cStar (T / b.P) +
      b.ell / 2 * ((T : ℝ)^2 + |(T : ℝ)|) + F * summedError b |(T : ℝ)|) := by
  let φ (j : ℤ) := Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2)))
  let R (j : ℤ) := b.W j / b.W 0 - φ j - b.ell * j
  have he : b.W = fun j => b.W 0 * ((φ j + b.ell * (j : ℝ)) + R j) := by
    funext j
    dsimp only [R]
    field_simp
    ring
  have h₁ : signedSum b.W T = b.W 0 * (signedSum φ T + b.ell * signedSum (fun j => (j : ℝ)) T +
      signedSum R T) := by
    conv_lhs => rw [he]
    rw [signedSum_mul, signedSum_add, signedSum_add, signedSum_mul]
  rw [h₁, signedSum_id]
  refine mul_le_mul_of_nonneg_left ?_ hW.le
  have h₂ := signedSum_gaussian_le hc hP T
  have h₃ : signedSum R T ≤ |(T : ℝ)| * (F * weightError b |(T : ℝ)|) := by
    refine signedSum_le fun j hj => (h j (hj.trans hT)).trans (mul_le_mul_of_nonneg_left ?_ hF)
    unfold weightError
    have := abs_nonneg (j : ℝ)
    gcongr
  have h₄ : |(T : ℝ)| * (F * weightError b |(T : ℝ)|) = F * summedError b |(T : ℝ)| := by
    unfold weightError summedError; ring
  have h₅ : b.ell * (((T : ℝ)^2 + T) / 2) ≤ b.ell / 2 * ((T : ℝ)^2 + |(T : ℝ)|) := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (T : ℝ)) hl
    linarith
  change signedSum φ T ≤ _ at h₂
  linarith

/-- Arithmetic of the error terms. All sizes are on the scale `η`. -/
theorem error_arithmetic {k ρ S H C B η : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ) (hS : 1 ≤ S)
    (hH : 0 ≤ H) (hη : 0 < η) (hη' : η ≤ 1) (hB : 1 ≤ B) (hC : 0 < C)
    (h₁ : S^2 ≤ η * k) (h₂ : ρ * S^2 ≤ C * B) (h₃ : ρ * S ≤ η) :
    H * S^2 / k + H * S^4 / k^2 + ρ * (H * S^3) / k + ρ^2 * (H * S^3) + ρ * (H * S^4) / k ≤
      H * (2 + 3 * C) * (η * B) := by
  have hq : S^2 / k ≤ η := (div_le_iff₀ hk).mpr h₁
  have hq₀ : 0 ≤ S^2 / k := by positivity
  have hq₁ : S / k ≤ η := le_trans (div_le_div_of_nonneg_right (by nlinarith) hk.le) hq
  have hCB : 0 ≤ C * B := by positivity
  have t₁ : S^2 / k ≤ η * B := hq.trans (le_mul_of_one_le_right hη.le hB)
  have t₂ : (S^2 / k)^2 ≤ η * B := by
    have : (S^2 / k)^2 ≤ η * 1 := by
      rw [sq]; exact mul_le_mul hq (hq.trans hη') hq₀ hη.le
    nlinarith
  have t₃ : (ρ * S^2) * (S / k) ≤ C * B * η := mul_le_mul h₂ hq₁ (by positivity) hCB
  have t₄ : (ρ * S^2) * (ρ * S) ≤ C * B * η := mul_le_mul h₂ h₃ (by positivity) hCB
  have t₅ : (ρ * S^2) * (S^2 / k) ≤ C * B * η := mul_le_mul h₂ hq hq₀ hCB
  have e : H * S^2 / k + H * S^4 / k^2 + ρ * (H * S^3) / k + ρ^2 * (H * S^3) +
      ρ * (H * S^4) / k = H * (S^2 / k + (S^2 / k)^2 + (ρ * S^2) * (S / k) +
        (ρ * S^2) * (ρ * S) + (ρ * S^2) * (S^2 / k)) := by field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left (show _ ≤ (2 + 3 * C) * (η * B) by linarith) hH).trans (le_of_eq (by ring))

/-- The main term `ell E T² / 2`. -/
theorem main_arithmetic {α β l S m C B η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ' : β ≤ η)
    (hη : 0 < η) (hη' : η ≤ 1) (hl : l ≤ (1 + η) * (α + β)) (hl₀ : 0 ≤ l)
    (hm : m ≤ (1 + η) * ((1 + β) * S^2) + 2 * η * S^2)
    (h₂ : (α + β) * S^2 ≤ C * B) (hd : |β - α| * S^2 ≤ η * B) :
    l / 2 * m ≤ α * S^2 + (1 + 6 * C) * (η * B) := by
  have hS := sq_nonneg S
  have hm' : m ≤ (1 + 5 * η) * S^2 := by
    refine hm.trans ?_
    have : (1 + η) * (1 + β) + 2 * η ≤ 1 + 5 * η := by nlinarith
    have := mul_le_mul_of_nonneg_right this hS
    linarith
  have h₁ : l / 2 * m ≤ l / 2 * ((1 + 5 * η) * S^2) :=
    mul_le_mul_of_nonneg_left hm' (by linarith)
  have h₃ : l / 2 * ((1 + 5 * η) * S^2) ≤ (1 + η) * (α + β) / 2 * ((1 + 5 * η) * S^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₄ : (1 + η) * (α + β) / 2 * ((1 + 5 * η) * S^2) ≤
      (1 + 11 * η) * ((α + β) * S^2) / 2 := by
    have : (1 + η) * (1 + 5 * η) ≤ 1 + 11 * η := by nlinarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ (α + β) * S^2 / 2 by positivity)
    linarith
  have h₅ : (β - α) * S^2 ≤ η * B :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hS).trans hd
  have h₆ := mul_le_mul_of_nonneg_left h₂ hη.le
  have h₇ : 0 ≤ η * (C * B) := le_trans (by positivity) h₆
  have h₈ : 0 ≤ η * B := le_trans (mul_nonneg (abs_nonneg _) hS) hd
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 30.2.** `P E ψ(T/P) ≥ -α S² - o(𝖡)` for fixed `Q`, `δ`. -/
theorem lemma_30_2 {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    (hS : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ) ≤ (q i).scale)
    {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i);
      -(b.α * (q i).scale^2) - ε * (q i).budget b ≤
        b.P * expectation (univ : Finset (ChainOrders b)) (fun o =>
          psi b.cStar ((recoveryCutoff b (q i) (s.family i) Q δ o : ℝ) / b.P)) := by
  classical
  intro ε hε
  obtain ⟨C, c, E, hC, hc, hE, hF⟩ := recovery_facts hs hCase hLoc hq
  obtain ⟨C₁, hC₁, hSl⟩ := slope_sizes hs hCase hLoc hq
  obtain ⟨F, hF₀, hW⟩ := location_weight_expansion hs hCase hLoc
  obtain ⟨c₀, hc₀, hAt⟩ := location_atoms_sharp hs hCase hLoc
  obtain ⟨H₁, hH₁, hT₁⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 1) le_rfl (by norm_num)
  obtain ⟨H₂, hH₂, hT₂⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 2) (by norm_num) (by norm_num)
  obtain ⟨H₃, hH₃, hT₃⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 3) (by norm_num) (by norm_num)
  obtain ⟨H₄, hH₄, hT₄⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 4) (by norm_num) (by norm_num)
  let H := H₁ + H₂ + H₃ + H₄
  have hH : 0 < H := by positivity
  let Y := (1 + 6 * C₁) + H + F * (H * (2 + 3 * C₁)) + 2 / c₀
  have hY : 0 < Y := by positivity
  let η := min 1 (ε / Y)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηY : Y * η ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / Y)) hY.le
    refine this.trans (le_of_eq (by field_simp))
  have hPT := location_scale_tendsto hs hCase hLoc
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  filter_upwards [hF Q hQ, hSl η hη, hW, hAt, hT₁ Q hQ δ hδ hδ', hT₂ Q hQ δ hδ hδ',
    hT₃ Q hQ δ hδ hδ', hT₄ Q hQ δ hδ hδ', hS, lemma_30_1_b hs hCase hLoc hq hQ hδ hδ',
    bad_negligible hs hCase hLoc hq hQ 2, hq.2.1 η hη,
    hq.2.2.2 (δ / (100 * Q)) (by positivity) η hη, hPT.eventually_ge_atTop (1 / η),
    eventually_power_gap hPT (show (8/5 : ℝ) < 99/50 by norm_num) (1 / η^2),
    location_fractions hs hCase hLoc, hs.2.1.eventually_ge_atTop 1]
    with i h hSl hW hAt hT₁ hT₂ hT₃ hT₄ hS he hbad hSK htrim hPη hgap hFr hr
  let b := Split.pure (s.params i) (K i)
  change RecoveryFacts b (q i) (s.family i) (clipM b Q) (clipL b) (b.P ^ (23/20 : ℝ)) C c E at h
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  have hP₂ : b.P^2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK₀ : (0 : ℝ) < b.K := Real.sqrt_pos.mp hP
  obtain ⟨hα, hβ, hβη, hl₀, hl, hρS, hρP, hdiff⟩ := hSl
  change 0 < b.α at hα
  change 0 < b.β at hβ
  change b.β ≤ η at hβη
  change 0 ≤ b.ell at hl₀
  change b.ell ≤ (1 + η) * (b.α + b.β) at hl
  change (b.α + b.β) * (q i).scale^2 ≤ C₁ * (q i).budget b at hρS
  change (b.α + b.β) * b.P ≤ η at hρP
  change |b.β - b.α| * (q i).scale^2 ≤ η * (q i).budget b at hdiff
  change b.P ^ (99/100 : ℝ) ≤ (q i).scale at hS
  let S := (q i).scale
  let B := (q i).budget b
  have hB : 1 ≤ B := h.budget
  have hS₁ : 1 ≤ S := (Real.one_le_rpow hP₁ (by norm_num)).trans hS
  let T : ChainOrders b → ℤ := recoveryCutoff b (q i) (s.family i) Q δ
  let X : Finset (ChainOrders b) := univ
  change expectation X (fun o => |(T o : ℝ)|^1) ≤ H₁ * S^1 at hT₁
  change expectation X (fun o => |(T o : ℝ)|^2) ≤ H₂ * S^2 at hT₂
  change expectation X (fun o => |(T o : ℝ)|^3) ≤ H₃ * S^3 at hT₃
  change expectation X (fun o => |(T o : ℝ)|^4) ≤ H₄ * S^4 at hT₄
  have hSK' : S^2 ≤ η * b.K := by
    rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hSK
  have hSP : S ≤ b.P := by
    refine (abs_le_of_sq_le_sq' ?_ hP.le).2
    rw [hP₂]; nlinarith
  have hW₀ := hW 0 (by simp; positivity)
  have hw0 : 0 < b.W 0 := hW₀.1
  have hwP : c₀ / b.P ≤ b.W 0 := by
    have := hAt 0 (by simp; positivity)
    simpa using this
  -- comparison with the block
  have hsub : s.family i ⊆ slice (s.params i).n (s.params i).d := fun Z hZ =>
    mem_slice.mpr ((hs.1 i).2.2.2.2.2.1.1 Z hZ)
  have hblock : ((slice (s.params i).n (s.params i).d).filter fun Z => b.offset Z ≤ 0).card ≤
      (s.family i).card := by
    refine le_trans (le_of_eq ?_) ((hs.1 i).2.2.2.2.2.2 (K i) h.hm)
    unfold block
    congr 1
    refine filter_congr fun Z _ => ?_
    change (prefixCount (width (s.params i) (K i)) Z : ℤ) - (K i : ℕ) ≤ 0 ↔ _
    omega
  obtain ⟨t₁, t₂, t₃, t₄⟩ := thresholds hP hQ hδ hδ'
  have hcmp := block_comparison h hsub hblock t₁ (show 0 < δ / ((100 * Q : ℕ) : ℝ) * b.P by positivity)
    (t₄.trans t₂)
  rw [show δ / ((100 * Q : ℕ) : ℝ) * b.P / b.P = δ / (100 * Q) by push_cast; field_simp] at hcmp
  let tr := expectation (slice (s.params i).n (s.params i).d)
    (fun Z => if (q i).normalized b Z < -(δ / (100 * Q)) then familyTest (s.family i) Z else 0)
  let pb := expectation X (fun o => if Good b (q i) (clipM b Q) (clipL b) o then (0 : ℝ) else 1)
  change 0 ≤ expectation X (fun o => signedSum b.W (T o)) + tr + pb at hcmp
  change pb * b.P^2 ≤ 1 at hbad
  have htr : tr ≤ η * (B / b.P) := by
    have h₁ : |tr| ≤ η * |B / b.P| := htrim
    rw [abs_of_nonneg (show 0 ≤ B / b.P by positivity)] at h₁
    exact (le_abs_self _).trans h₁
  have hpb : pb ≤ η * (B / b.P) := by
    have h₁ : pb ≤ 1 / b.P^2 := (le_div_iff₀ (by positivity)).mpr hbad
    refine h₁.trans ?_
    have h₂ : 1 ≤ η * b.P := by rwa [div_le_iff₀ hη, mul_comm] at hPη
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hP]
    have h₃ : 1 ≤ η * b.P * B := one_le_mul_of_one_le_of_one_le h₂ hB
    nlinarith
  -- the pointwise upper bound
  let ψ (o : ChainOrders b) := psi b.cStar ((T o : ℝ) / b.P)
  have hup : expectation X (fun o => signedSum b.W (T o)) ≤ b.W 0 *
      (b.P * expectation X ψ + b.ell / 2 * (expectation X (fun o => |(T o : ℝ)|^2) +
        expectation X (fun o => |(T o : ℝ)|^1)) + F * (expectation X fun o =>
          summedError b |(T o : ℝ)|)) := by
    rw [← expectation_add, ← expectation_const_mul, ← expectation_const_mul,
      ← expectation_const_mul, ← expectation_add, ← expectation_add, ← expectation_const_mul]
    refine expectation_mono _ fun o _ => ?_
    have := signed_weight_le hw0 hP (by linarith [h.star.1]) hl₀ (add_pos hα hβ).le hF₀.le
      (fun j hj => (hW j hj).2) (T := T o) ((abs_recoveryCutoff_le h o).trans h.clip_M)
    rw [← sq_abs (T o : ℝ)] at this
    rwa [pow_one]
  have herr : (expectation X fun o => summedError b |(T o : ℝ)|) ≤
      H * (2 + 3 * C₁) * (η * B) := by
    have e : (expectation X fun o => summedError b |(T o : ℝ)|) =
        1 / b.K * expectation X (fun o => |(T o : ℝ)|^2) +
        1 / (b.K : ℝ)^2 * expectation X (fun o => |(T o : ℝ)|^4) +
        (b.α + b.β) / b.K * expectation X (fun o => |(T o : ℝ)|^3) +
        (b.α + b.β)^2 * expectation X (fun o => |(T o : ℝ)|^3) +
        (b.α + b.β) / b.K * expectation X (fun o => |(T o : ℝ)|^4) := by
      simp only [← expectation_const_mul, ← expectation_add]
      congr 1; funext o; unfold summedError; ring
    have hρ : 0 < b.α + b.β := add_pos hα hβ
    rw [e]
    refine le_trans ?_ (error_arithmetic (H := H) hK₀ hρ.le hS₁ hH.le hη hη₁ hB hC₁ hSK' hρS
      ((mul_le_mul_of_nonneg_left hSP hρ.le).trans hρP))
    have m₂ : expectation X (fun o => |(T o : ℝ)|^2) ≤ H * S^2 := hT₂.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith) (by positivity))
    have m₃ : expectation X (fun o => |(T o : ℝ)|^3) ≤ H * S^3 := hT₃.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith) (by positivity))
    have m₄ : expectation X (fun o => |(T o : ℝ)|^4) ≤ H * S^4 := hT₄.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith) (by positivity))
    calc
      _ ≤ 1 / b.K * (H * S^2) + 1 / (b.K : ℝ)^2 * (H * S^4) + (b.α + b.β) / b.K * (H * S^3) +
        (b.α + b.β)^2 * (H * S^3) + (b.α + b.β) / b.K * (H * S^4) := by gcongr
      _ = _ := by ring
  -- the second moment of the cutoff
  have hZ₂ : expectation X (fun o => (centralScore (q i) o)^2) ≤ (1 + b.β) * S^2 := by
    have hr₀ : (0 : ℝ) < (s.params i).r := by exact_mod_cast hr
    obtain ⟨r₁, r₂, _, _⟩ := h.room 0 (by simp; positivity)
    have h₁ := central_square h.hm (by omega) (by omega) hFr.2.2.2.1 hFr.2.2.2.2.1 h.score
      (ρ := (1 + b.β) / (s.params i).r) (by
        have : (b.K : ℝ) / b.m = (1 - b.α) / (s.params i).r := by
          change b.a = _
          unfold Split.α; field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hr₀.le) (by
        have : (b.g : ℝ) / b.N = (1 + b.β) / (s.params i).r := by
          change b.e = _
          unfold Split.β; field_simp; ring
        rw [this])
    refine h₁.trans (le_of_eq ?_)
    change _ = _ * (q i).scale^2
    rw [h.score.scale_sq]; ring
  have hm₂ : expectation X (fun o => |(T o : ℝ)|^2) ≤
      (1 + η) * ((1 + b.β) * S^2) + 2 * η * S^2 := by
    let e := cutoffError b (q i) (s.family i) Q δ
    change expectation X (fun o => (e o)^2) ≤ b.P ^ (-(2/5) : ℝ) at he
    have hpt (o : ChainOrders b) : |(T o : ℝ)|^2 ≤ (1 + η) * (centralScore (q i) o)^2 +
        (1 + 1 / η) * b.P^2 * (e o)^2 := by
      have : (T o : ℝ) = centralScore (q i) o + b.P * e o := by
        dsimp only [T, e, cutoffError]; field_simp; ring
      rw [sq_abs, this]
      have e₂ : (1 + η) * (centralScore (q i) o)^2 + (1 + 1 / η) * b.P^2 * (e o)^2 -
          (centralScore (q i) o + b.P * e o)^2 =
          (η * centralScore (q i) o - b.P * e o)^2 / η := by field_simp; ring
      have : 0 ≤ (η * centralScore (q i) o - b.P * e o)^2 / η := by positivity
      linarith
    have h₁ := expectation_mono X fun o _ => hpt o
    rw [expectation_add, expectation_const_mul, expectation_const_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hZ₂ (show 0 ≤ 1 + η by positivity)
    have h₃ : b.P^2 * expectation X (fun o => (e o)^2) ≤ η^2 * S^2 := by
      have k₁ : b.P^2 * b.P ^ (-(2/5) : ℝ) = b.P ^ (8/5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hP]; norm_num
      have k₂ : b.P ^ (99/50 : ℝ) ≤ S^2 := by
        have := pow_le_pow_left₀ (by positivity) hS 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le] at this
        norm_num at this ⊢
        exact this
      change 1 / η^2 * b.P ^ (8/5 : ℝ) ≤ b.P ^ (99/50 : ℝ) at hgap
      have k₃ := hgap.trans k₂
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at k₃
      refine le_trans ?_ k₃
      rw [← k₁]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 + 1 / η by positivity)
    have h₅ : (1 + 1 / η) * (η^2 * S^2) = (η^2 + η) * S^2 := by field_simp
    have h₆ : (η^2 + η) * S^2 ≤ 2 * η * S^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hmain := main_arithmetic hα hβ hβη hη hη₁ hl hl₀ hm₂ hρS hdiff
  have hfirst : b.ell / 2 * expectation X (fun o => |(T o : ℝ)|^1) ≤ H * (η * B) := by
    have k₁ : (b.α + b.β) * S ≤ η :=
      (mul_le_mul_of_nonneg_left hSP (add_pos hα hβ).le).trans hρP
    have k₂ : b.ell / 2 ≤ b.α + b.β := by
      have : (1 + η) * (b.α + b.β) ≤ 2 * (b.α + b.β) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_pos hα hβ).le
      linarith
    calc
      _ ≤ (b.α + b.β) * (H₁ * S^1) := mul_le_mul k₂ hT₁
        (div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)) (add_pos hα hβ).le
      _ = H₁ * ((b.α + b.β) * S) := by ring
      _ ≤ H * (η * B) := mul_le_mul (by dsimp only [H]; linarith)
        (k₁.trans (le_mul_of_one_le_right hη.le hB))
        (mul_nonneg (add_pos hα hβ).le (by linarith)) hH.le
  have hrest : tr + pb ≤ b.W 0 * (2 / c₀ * (η * B)) := by
    calc
      _ ≤ 2 * (η * (B / b.P)) := by linarith
      _ = c₀ / b.P * (2 / c₀ * (η * B)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hwP (by positivity)
  have hall : 0 ≤ b.W 0 * (b.P * expectation X ψ + b.ell / 2 *
      (expectation X (fun o => |(T o : ℝ)|^2) + expectation X (fun o => |(T o : ℝ)|^1)) +
      F * (expectation X fun o => summedError b |(T o : ℝ)|) + 2 / c₀ * (η * B)) := by
    linarith
  have hdiv := nonneg_of_mul_nonneg_right hall hw0
  have herr' := mul_le_mul_of_nonneg_left herr hF₀.le
  have hfin : Y * (η * B) ≤ ε * B := by
    have := mul_le_mul_of_nonneg_right hηY (show 0 ≤ B by linarith)
    linarith
  change -(b.α * S^2) - ε * B ≤ b.P * expectation X ψ
  dsimp only [Y] at hfin
  linarith

end WindowShort
