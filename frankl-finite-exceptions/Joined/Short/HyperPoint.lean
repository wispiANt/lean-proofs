module

public import Joined.Short.HyperLower

@[expose] public section

/-! Point lower bound for the hypergeometric counts just above the mean, §28.2. -/

open Finset Window
open scoped BigOperators

namespace WindowShort

/-- `hyperCount` at every count between the mean and `μ + T` is at least a multiple of
the largest count, up to one exponential factor per step. -/
theorem hyperCount_compare {M u k : ℕ} {μ T c : ℝ} (hku : k ≤ M - u)
    (hμ : (u : ℝ) * k = μ * M) (hμ₀ : 0 < μ) (hT : 0 ≤ T) (hc₀ : 0 ≤ c)
    (hu : 2 * T ≤ u - μ) (hk : 2 * T ≤ k - μ) (hD : μ ≤ (M : ℝ) - u - k + μ)
    (huμ : μ ≤ u - μ) (hkμ : μ ≤ k - μ) (hc : 6 * T ≤ c * μ)
    {x : ℕ} (hx₁ : μ ≤ x) (hx₂ : (x : ℝ) ≤ μ + T) {z : ℕ} (hzk : z ≤ k) (hzu : z ≤ u)
    {L : ℝ} (hL : (x : ℝ) ≤ z + L) (hL₀ : 0 ≤ L) :
    (hyperCount M u k z : ℝ) * Real.exp (-(c * L)) ≤ hyperCount M u k x := by
  have hM₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hxu : (x : ℝ) < u := by
    have : 0 ≤ T := hT
    linarith
  have hxk : (x : ℝ) < k := by linarith
  rcases le_total x z with hxz | hxz
  · -- decreasing part
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hxz
    have h : ∀ l : ℕ, x + l ≤ k → x + l ≤ u → hyperCount M u k (x + l) ≤ hyperCount M u k x := by
      intro l
      induction l with
      | zero => intro _ _; exact le_rfl
      | succ l ih =>
        intro h₁ h₂
        refine le_trans ?_ (ih (by omega) (by omega))
        refine hyperCount_step_le (x := x + l) (by omega) (by omega) hku ?_
        rw [hμ]
        refine mul_le_mul_of_nonneg_right ?_ hM₀
        push_cast
        have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith
    have h₁ : (hyperCount M u k (x + l) : ℝ) ≤ hyperCount M u k x := by
      exact_mod_cast h l hzk hzu
    refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_) h₁
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc₀ hL₀))
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hxz
    have h : ∀ i : ℕ, i ≤ l → (hyperCount M u k z : ℝ) * Real.exp (-(c * i)) ≤
        hyperCount M u k (z + i) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hib : ((z + i : ℕ) : ℝ) + 1 ≤ ((z + l : ℕ) : ℝ) := by
          exact_mod_cast (show z + i + 1 ≤ z + l by omega)
        have h₁ := hyperCount_step_ge (x := z + i) (c := c) (T := T)
          (by exact_mod_cast (show ((z + i : ℕ) : ℝ) < k by linarith))
          (by exact_mod_cast (show ((z + i : ℕ) : ℝ) < u by linarith)) hku hμ hμ₀ hT
          (by linarith) hu hk hD huμ hkμ hc
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (ih (by omega))
          (Real.exp_pos (-c)).le).trans h₁)
        rw [mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
      (Nat.cast_nonneg _)) (h l le_rfl)
    refine mul_le_mul_of_nonneg_left ?_ hc₀
    push_cast at hL; linarith

/-- Some count within `2 √μ` of the mean has probability at least of order `1 / √μ`. -/
theorem exists_large_count {α : Type*} [DecidableEq α] {P I : Finset α} (hI : I ⊆ P) {k : ℕ}
    (hk : 2 ≤ k) (hkP : k ≤ P.card) {R : ℝ} (hR : 0 < R)
    (hμR : 2 * ((I.card : ℝ) * k / P.card) ≤ R^2) :
    ∃ z : ℕ, |(z : ℝ) - I.card * k / P.card| ≤ R ∧ z ≤ k ∧ z ≤ I.card ∧
      ((P.powersetCard k).card : ℝ) ≤ 2 * (2 * R + 1) * hyperCount P.card I.card k z := by
  let μ := (I.card : ℝ) * k / P.card
  let S := P.powersetCard k
  let G := S.filter fun X => ¬ R ≤ |((I ∩ X).card : ℝ) - μ|
  have hSpos : (0 : ℝ) < S.card := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_pos hkP
  have hbad := (slab_deviation_count S I μ R hR.le).trans (slab_variance_le hI hk hkP)
  have hG : (S.card : ℝ) ≤ 2 * G.card := by
    have h := card_filter_add_card_filter_not (s := S) (fun X => R ≤ |((I ∩ X).card : ℝ) - μ|)
    have h' : ((S.filter fun X => R ≤ |((I ∩ X).card : ℝ) - μ|).card : ℝ) + G.card = S.card := by
      exact_mod_cast h
    have h₂ : 2 * ((S.filter fun X => R ≤ |((I ∩ X).card : ℝ) - μ|).card : ℝ) * R^2 ≤
        S.card * R^2 := by
      have := mul_le_mul_of_nonneg_left hμR hSpos.le
      change _ ≤ (S.card : ℝ) * μ at hbad
      change (S.card : ℝ) * (2 * μ) ≤ _ at this
      linarith
    have := le_of_mul_le_mul_right h₂ (by positivity)
    linarith
  -- the counts that occur
  let Z := G.image fun X => (X ∩ I).card
  have hGne : G.Nonempty := by
    rw [← card_pos]; exact_mod_cast (show (0 : ℝ) < G.card by linarith)
  have hZne : Z.Nonempty := hGne.image _
  have hZ (z : ℕ) (hz : z ∈ Z) : |(z : ℝ) - μ| ≤ R ∧ z ≤ k ∧ z ≤ I.card := by
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hz
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
    rw [inter_comm] at h₂
    refine ⟨(not_le.mp h₂).le, ?_, card_le_card inter_subset_right⟩
    exact (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp h₁).2
  have hZcard : (Z.card : ℝ) ≤ 2 * R + 1 := by
    have hsub : Z.map Nat.castEmbedding ⊆ Icc ⌈μ - R⌉ ⌊μ + R⌋ := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      have := abs_le.mp (hZ z hz).1
      refine mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · simp only [Nat.castEmbedding_apply, Int.cast_natCast]; linarith
      · simp only [Nat.castEmbedding_apply, Int.cast_natCast]; linarith
    have h₁ := card_le_card hsub
    rw [card_map, Int.card_Icc] at h₁
    have h₂ : (0 : ℤ) < Z.card := by exact_mod_cast hZne.card_pos
    have h₃ : (Z.card : ℤ) ≤ ⌊μ + R⌋ + 1 - ⌈μ - R⌉ := by omega
    have h₄ : (Z.card : ℝ) ≤ (⌊μ + R⌋ : ℝ) + 1 - ⌈μ - R⌉ := by exact_mod_cast h₃
    linarith [Int.floor_le (μ + R), Int.le_ceil (μ - R)]
  obtain ⟨z, hz, hmax⟩ := exists_max_image Z (fun z => hyperCount P.card I.card k z) hZne
  obtain ⟨h₁, h₂, h₃⟩ := hZ z hz
  refine ⟨z, h₁, h₂, h₃, ?_⟩
  have hsum : (G.card : ℝ) ≤ Z.card * hyperCount P.card I.card k z := by
    have : G.card ≤ ∑ w ∈ Z, hyperCount P.card I.card k w := by
      rw [card_eq_sum_card_image (fun X => (X ∩ I).card) G]
      refine sum_le_sum fun w hw => ?_
      rw [← card_powerset_inter hI (hZ w hw).2.1]
      refine card_le_card fun X hX => ?_
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨(mem_filter.mp h₁).1, h₂⟩
    have h := this.trans (sum_le_card_nsmul Z _ _ hmax)
    rw [smul_eq_mul] at h
    exact_mod_cast h
  have h₅ := mul_le_mul_of_nonneg_right hZcard
    (Nat.cast_nonneg (α := ℝ) (hyperCount P.card I.card k z))
  change (S.card : ℝ) ≤ _
  linarith

/-- **Point lower bound.** In the window `[μ, μ + T]` every count has probability at
least `exp (-c (T + R)) / (2 (2 R + 1))`. -/
theorem point_lower {α : Type*} [DecidableEq α] {P I : Finset α} (hI : I ⊆ P) {k : ℕ}
    {μ T c R : ℝ} (hk₂ : 2 ≤ k) (hkP : k ≤ P.card - I.card)
    (hμ : μ = (I.card : ℝ) * k / P.card) (hμ₀ : 0 < μ) (hT : 0 ≤ T) (hc₀ : 0 ≤ c) (hR : 0 < R)
    (hR₂ : 2 * μ ≤ R^2) (hu : 2 * T ≤ I.card - μ) (hk : 2 * T ≤ k - μ)
    (huμ : 2 * μ ≤ I.card) (hkμ : 2 * μ ≤ k) (hc : 6 * T ≤ c * μ)
    {x : ℕ} (hx₁ : μ ≤ x) (hx₂ : (x : ℝ) ≤ μ + T) :
    Real.exp (-(c * (T + R))) / (2 * (2 * R + 1)) * (P.powersetCard k).card ≤
      hyperCount P.card I.card k x := by
  have hPpos : (0 : ℝ) < P.card := by
    have : 0 < P.card := by omega
    exact_mod_cast this
  have hIP := card_le_card hI
  have hkP' : (k : ℝ) ≤ P.card - I.card := by
    rw [← Nat.cast_sub hIP]; exact_mod_cast hkP
  obtain ⟨z, hz₁, hz₂, hz₃, hz₄⟩ := exists_large_count hI hk₂ (by omega) hR (by rw [← hμ]; exact hR₂)
  rw [← hμ] at hz₁
  have hcmp := hyperCount_compare (M := P.card) (u := I.card) (k := k) (μ := μ) (T := T) (c := c)
    hkP (by rw [hμ]; field_simp) hμ₀ hT hc₀ hu hk (by linarith) (by linarith) (by linarith) hc
    hx₁ hx₂ hz₂ hz₃ (L := T + R) (by linarith [(abs_le.mp hz₁).1]) (by linarith)
  refine le_trans ?_ hcmp
  have hR' : 0 < 2 * (2 * R + 1) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hR']
  have := mul_le_mul_of_nonneg_left hz₄ (Real.exp_pos (-(c * (T + R)))).le
  linarith

end WindowShort
