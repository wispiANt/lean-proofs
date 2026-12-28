module

public import Joined.Last.Avg
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-! A line crossing bound for sampling without replacement. It replaces the bits, tilts and reversed bridges in the
proof of (8.2): one exponential supermartingale, exact for all cuts at once. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- Hoeffding's lemma for one bit -/
theorem bit_hoeffding {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) ≤ Real.exp (s ^ 2 / 8) := by
  open MeasureTheory ProbabilityTheory in
  let ν : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = p * f 1 + (1 - p) * f 0 := fun f => by
    have i1 : ∀ (c : ℝ) (y : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac y) := fun c y =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (i1 _ _) (i1 _ _), integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
    simp
  have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := id) (a := 0) (b := 1) aemeasurable_id (by
    rw [ae_iff]
    simp [ν, Set.indicator])
  have h2 := h.mgf_le s
  unfold mgf at h2
  rw [hint, hint] at h2
  simp only [id] at h2
  have e : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [e] at h2
  convert h2 using 2
  all_goals ring_nf

/-- the exponent -/
noncomputable def pot (M : ℕ) (ρ μ : ℝ) (y c : ℕ) : ℝ :=
  μ * ((c - ρ * y) / (M - y)) - μ ^ 2 / 8 * ∑ i ∈ range y, 1 / ((M : ℝ) - i - 1) ^ 2

theorem pot_step {M k y c x : ℕ} (hy : y + 1 < M) (hc : c + x = k) (hx : x ≤ M - y) (μ : ℝ) :
    (x : ℝ) / (M - y) * Real.exp (pot M (k / M) μ (y + 1) (c + 1)) +
      (1 - (x : ℝ) / (M - y)) * Real.exp (pot M (k / M) μ (y + 1) c) ≤ Real.exp (pot M (k / M) μ y c) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hR : (1 : ℝ) < M - y := by
    have : ((y + 1 : ℕ) : ℝ) < M := by exact_mod_cast hy
    push_cast at this; linarith
  have hx' : (x : ℝ) ≤ M - y := by rw [← Nat.cast_sub (by omega)]; exact_mod_cast hx
  have hk : (k : ℝ) = c + x := by exact_mod_cast hc.symm
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = x / (M - y) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; exact div_nonneg (by positivity) (by linarith)
  have p1 : p ≤ 1 := by rw [hp, div_le_one (by linarith)]; exact hx'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = μ / (M - y - 1) := ⟨_, rfl⟩
  have hb := bit_hoeffding p0 p1 s
  have hR1 : (M : ℝ) - y - 1 ≠ 0 := by linarith
  have hR0 : (M : ℝ) - y ≠ 0 := by linarith
  have hR2 : (M : ℝ) - (y + 1) ≠ 0 := by linarith
  have key : ∀ ξ : ℕ, pot M (k / M) μ (y + 1) (c + ξ) = pot M (k / M) μ y c - s ^ 2 / 8 + s * (ξ - p) := fun ξ => by
    unfold pot
    rw [sum_range_succ, hs, hp, hk]
    push_cast
    field_simp
    ring
  have k1 := key 1
  have k0 := key 0
  rw [add_zero] at k0
  rw [← hp, k1, k0, Real.exp_add, Real.exp_add]
  push_cast
  have he : Real.exp (pot M (k / M) μ y c) = Real.exp (pot M (k / M) μ y c - s ^ 2 / 8) * Real.exp (s ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  calc _ = Real.exp (pot M (k / M) μ y c - s ^ 2 / 8) *
        (p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p))) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- the subsets of `[y, M)` whose count, started at `c`, meets the event -/
noncomputable def hits (M : ℕ) (E : ℕ → ℕ → Prop) (y c x : ℕ) : Finset (Finset ℕ) :=
  (powersetCard x (Ico y M)).filter fun X => ∃ y' ∈ Ico y M, E y' (c + (X ∩ Ico y y').card)

theorem mem_hits {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} {X : Finset ℕ} : X ∈ hits M E y c x ↔
    X ∈ powersetCard x (Ico y M) ∧ ∃ y' ∈ Ico y M, E y' (c + (X ∩ Ico y y').card) := by
  classical
  unfold hits; exact mem_filter

theorem hits_card {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} : ((hits M E y c x).card : ℝ) ≤ (M - y).choose x := by
  have : (hits M E y c x).card ≤ (powersetCard x (Ico y M)).card := card_le_card fun X h => (mem_hits.mp h).1
  rw [card_powersetCard, Nat.card_Ico] at this; exact_mod_cast this

theorem hits_empty {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} (h : M - y < x) : hits M E y c x = ∅ :=
  eq_empty_of_forall_notMem fun X hX => by
    have := (mem_hits.mp hX).1
    rw [powersetCard_eq_empty.mpr (by rw [Nat.card_Ico]; omega)] at this; simp at this

theorem hits_step {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} (hy : y < M) (h : ¬ E y c) :
    (hits M E y c x).card ≤ (hits M E (y + 1) c x).card + if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).card else 0 := by
  classical
  have hI : Ico y M = insert y (Ico (y + 1) M) := by ext z; simp only [mem_Ico, mem_insert]; omega
  have hsub : hits M E y c x ⊆ hits M E (y + 1) c x ∪
      if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).image (insert y) else ∅ := by
    intro X hX
    obtain ⟨h1, y', h2, h3⟩ := mem_hits.mp hX
    obtain ⟨h4, h5⟩ := mem_powersetCard.mp h1
    have hne : y' ≠ y := by rintro rfl; exact h (by simpa using h3)
    rw [mem_Ico] at h2
    have h6 : y' ∈ Ico (y + 1) M := mem_Ico.mpr (by omega)
    by_cases hyX : y ∈ X
    · have hx : 0 < x := h5 ▸ card_pos.mpr ⟨y, hyX⟩
      refine mem_union_right _ ?_
      rw [ite_eq_left hx]
      refine mem_image.mpr ⟨X.erase y, mem_hits.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, ?_⟩, y', h6, ?_⟩,
        insert_erase hyX⟩
      · have := h4 (mem_of_mem_erase hz)
        rw [hI, mem_insert] at this; exact this.resolve_left (ne_of_mem_erase hz)
      · rw [card_erase_of_mem hyX, h5]
      · have e : X ∩ Ico y y' = insert y (X.erase y ∩ Ico (y + 1) y') := by
          ext z; simp only [mem_inter, mem_Ico, mem_insert, mem_erase]
          constructor
          · rintro ⟨a, b⟩; by_cases hz : z = y
            · exact .inl hz
            · exact .inr ⟨⟨hz, a⟩, by omega⟩
          · rintro (rfl | ⟨⟨a, b⟩, c⟩)
            · exact ⟨hyX, by omega⟩
            · exact ⟨b, by omega⟩
        rw [e, card_insert_of_notMem (by simp)] at h3
        convert h3 using 1; omega
    · refine mem_union_left _ (mem_hits.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, h5⟩, y', h6, ?_⟩)
      · have := h4 hz
        rw [hI, mem_insert] at this; exact this.resolve_left fun e => hyX (e ▸ hz)
      · have e : X ∩ Ico y y' = X ∩ Ico (y + 1) y' := by
          ext z; simp only [mem_inter, mem_Ico]
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, by have : z ≠ y := fun e => hyX (e ▸ a)
                                        omega⟩
          · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
        rwa [e] at h3
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  split
  · exact card_image_le
  · simp

theorem hits_le {M k : ℕ} {E : ℕ → ℕ → Prop} {μ lam : ℝ}
    (hE : ∀ y c, y < M → c ≤ k → k - c ≤ M - y → E y c → lam ≤ pot M (k / M) μ y c) :
    ∀ (R y c x : ℕ), y + (R + 1) = M → c + x = k →
      ((hits M E y c x).card : ℝ) ≤ ((M - y).choose x : ℝ) * Real.exp (pot M (k / M) μ y c - lam) := by
  intro R
  induction R with
  | zero =>
    intro y c x hy hc
    by_cases h : E y c
    · by_cases hx : x ≤ M - y
      · have h1 := hE y c (by omega) (by omega) (by omega) h
        exact hits_card.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
      · rw [hits_empty (by omega), card_empty]; push_cast; positivity
    · have := hits_step (x := x) (by omega : y < M) h
      have e : ∀ c x, hits M E (y + 1) c x = ∅ := fun c x => eq_empty_of_forall_notMem fun X hX => by
        obtain ⟨_, y', h1, _⟩ := mem_hits.mp hX; rw [mem_Ico] at h1; omega
      rw [e, e, card_empty] at this
      have h0 : (hits M E y c x).card = 0 := by split at this <;> omega
      rw [h0]; push_cast; positivity
  | succ R ih =>
    intro y c x hy hc
    by_cases hx : x ≤ M - y
    swap
    · rw [hits_empty (by omega), card_empty]; push_cast; positivity
    by_cases h : E y c
    · have h1 := hE y c (by omega) (by omega) (by omega) h
      exact hits_card.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
    · have h1 := hits_step (x := x) (by omega : y < M) h
      have h2 := ih (y + 1) c x (by omega) hc
      have hp := pot_step (M := M) (k := k) (y := y) (c := c) (x := x) (by omega) hc hx μ
      obtain ⟨Q, hQ⟩ : ∃ Q, M - y = Q + 1 := ⟨M - y - 1, by omega⟩
      have hQ' : M - (y + 1) = Q := by omega
      have hQr : (M : ℝ) - y = Q + 1 := by rw [← Nat.cast_sub (by omega), hQ]; push_cast; ring
      have hQp : (0 : ℝ) < Q + 1 := by positivity
      rw [hQ'] at h2
      rw [hQ, Real.exp_sub]
      rw [Real.exp_sub] at h2
      rw [hQr] at hp
      have hel := Real.exp_pos lam
      have hch : ((Q + 1).choose x : ℝ) * (1 - x / (Q + 1)) = Q.choose x := by
        rw [hQ] at hx
        have := Nat.choose_mul_succ_eq Q x
        have h3 : (Q.choose x : ℝ) * (Q + 1) = (Q + 1).choose x * (Q + 1 - x) := by
          have : ((Q.choose x * (Q + 1) : ℕ) : ℝ) = ((Q + 1).choose x * (Q + 1 - x) : ℕ) := by exact_mod_cast this
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx] at this; push_cast at this; exact this
        field_simp; linarith
      have h1' : ((hits M E y c x).card : ℝ) ≤ (hits M E (y + 1) c x).card +
          if 0 < x then ((hits M E (y + 1) (c + 1) (x - 1)).card : ℝ) else 0 := by
        have : ((hits M E y c x).card : ℝ) ≤ (((hits M E (y + 1) c x).card +
          if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).card else 0 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; exact this
      have h3 : (if 0 < x then ((hits M E (y + 1) (c + 1) (x - 1)).card : ℝ) else 0) ≤
          ((Q + 1).choose x : ℝ) * (x / (Q + 1)) * (Real.exp (pot M (k / M) μ (y + 1) (c + 1)) / Real.exp lam) := by
        split
        · next hx0 =>
          have h4 := ih (y + 1) (c + 1) (x - 1) (by omega) (by omega)
          rw [hQ', Real.exp_sub] at h4
          obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          have h5 : ((Q + 1).choose (x' + 1) : ℝ) * (((x' + 1 : ℕ) : ℝ) / (Q + 1)) = Q.choose x' := by
            have : ((Q + 1 : ℕ) * Q.choose x' : ℝ) = (Q + 1).choose (x' + 1) * (x' + 1 : ℕ) := by
              exact_mod_cast Nat.add_one_mul_choose_eq Q x'
            push_cast at this ⊢; field_simp; linarith
          rw [h5]; exact h4
        · positivity
      calc _ ≤ _ := h1'
        _ ≤ Q.choose x * (Real.exp (pot M (k / M) μ (y + 1) c) / Real.exp lam) + _ := add_le_add h2 h3
        _ = ((Q + 1).choose x : ℝ) * ((x / (Q + 1)) * Real.exp (pot M (k / M) μ (y + 1) (c + 1)) +
            (1 - x / (Q + 1)) * Real.exp (pot M (k / M) μ (y + 1) c)) / Real.exp lam := by rw [← hch]; ring
        _ ≤ ((Q + 1).choose x : ℝ) * Real.exp (pot M (k / M) μ y c) / Real.exp lam := by gcongr
        _ = _ := by ring

/-- the exponent at a crossing of the line `a (1 - y/M) + α y` -/
theorem pot_cross {M k y c : ℕ} {a α θ s : ℝ} (hs : s = 1 ∨ s = -1) (hkM' : k ≤ M) (hy : y < M) (hc : c ≤ k)
    (hx : k - c ≤ M - y) (ha : 0 ≤ a) (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ * (1 + 6 / (α * M)) ≤ 1)
    (h : a * (1 - y / M) + α * y ≤ s * (c - k / M * y)) :
    8 * θ * α * a ≤ pot M (k / M) (s * (8 * α * M * θ)) y c := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = M - y := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : ((y + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hy
    push_cast at this; linarith
  have hyM : (y : ℝ) = M - R := by linarith
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hcr : (c : ℝ) ≤ k := by exact_mod_cast hc
  have hxr : (k : ℝ) - c ≤ R := by
    rw [hR, ← Nat.cast_sub hc, ← Nat.cast_sub hy.le]; exact_mod_cast hx
  have hkM : (k : ℝ) / M * y = k - k / M * R := by rw [hyM]; field_simp
  have hk0 : 0 ≤ (k : ℝ) / M * R := by positivity
  -- the number of labels left is large at a crossing
  have hk1 : (k : ℝ) / M * R ≤ R := by
    have : (k : ℝ) ≤ M := by exact_mod_cast hkM'
    calc _ ≤ 1 * R := by gcongr; rwa [div_le_one hM]
      _ = R := one_mul R
  have hle : s * (c - k / M * y) ≤ R := by
    rw [hkM]; rcases hs with rfl | rfl <;> linarith
  have e1 : a * (1 - y / M) = a * R / M := by rw [hyM]; field_simp; ring
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hαy : α * y ≤ R := by
    have : 0 ≤ a * (1 - y / M) := by rw [e1]; positivity
    linarith
  have hRα : α * M ≤ 2 * R := by rw [hyM] at hαy; nlinarith
  -- the variance term
  have hV : ∀ z : ℕ, z ≤ y → ∑ i ∈ range z, 1 / ((M : ℝ) - i - 1) ^ 2 ≤
      1 / ((M : ℝ) - z - 1 / 2) - 1 / ((M : ℝ) - 1 / 2) := by
    intro z
    induction z with
    | zero => intro _; simp
    | succ z ih =>
      intro hz
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 : ((z + 1 : ℕ) : ℝ) ≤ y := by exact_mod_cast hz
      push_cast at h2 ⊢
      have h3 : 1 ≤ (M : ℝ) - z - 1 := by linarith
      have h4 : 1 / ((M : ℝ) - z - 1) ^ 2 ≤ 1 / (M - (z + 1) - 1 / 2) - 1 / (M - z - 1 / 2) := by
        have h5 : (0 : ℝ) < M - (z + 1) - 1 / 2 := by linarith
        have h6 : (0 : ℝ) < M - z - 1 / 2 := by linarith
        rw [div_sub_div _ _ h5.ne' h6.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hV2 := hV y le_rfl
  have hV3 : 1 / ((M : ℝ) - y - 1 / 2) - 1 / (M - 1 / 2) ≤ (1 + 3 / R) * (y / (M * R)) := by
    rw [← hR]
    have hRM : R ≤ M := by linarith
    have h5 : 0 < R - 1 / 2 := by linarith
    have h6 : (0 : ℝ) < M - 1 / 2 := by linarith
    have hR0 : 0 < R := by linarith
    rw [div_sub_div _ _ h5.ne' h6.ne']
    have h7 : R * M ≤ (1 + 3 / R) * ((R - 1 / 2) * (M - 1 / 2)) := by
      have h8 : R ≤ (1 + 3 / R) * ((R - 1 / 2) * (1 - 1 / (2 * R))) := by
        have : 0 ≤ (R - 1) * (2 * R - 3 / 4) / R ^ 2 := by
          have : 0 ≤ 2 * R - 3 / 4 := by linarith
          have : 0 ≤ R - 1 := by linarith
          positivity
        have e : (1 + 3 / R) * ((R - 1 / 2) * (1 - 1 / (2 * R))) - R = (R - 1) * (2 * R - 3 / 4) / R ^ 2 := by
          field_simp; ring
        linarith
      have h9 : M * (1 - 1 / (2 * R)) ≤ (M : ℝ) - 1 / 2 := by
        have : 1 / 2 ≤ M * (1 / (2 * R)) := by rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      calc R * M ≤ (1 + 3 / R) * ((R - 1 / 2) * (1 - 1 / (2 * R))) * M := by gcongr
        _ = (1 + 3 / R) * ((R - 1 / 2) * (M * (1 - 1 / (2 * R)))) := by ring
        _ ≤ _ := by gcongr
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 * ((M : ℝ) - 1 / 2) - (R - 1 / 2) * 1) * (M * R) = y * (R * M) := by rw [hyM]; ring
      _ ≤ y * ((1 + 3 / R) * ((R - 1 / 2) * (M - 1 / 2))) := by gcongr
      _ = _ := by ring
  have hR0 : 0 < R := by linarith
  have hV4 := hV2.trans hV3
  have h2R : 3 / R ≤ 6 / (α * M) := by rw [div_le_div_iff₀ hR0 (by positivity)]; linarith
  have hθ2 : θ * (1 + 3 / R) ≤ 1 := le_trans (by gcongr) hθ1
  unfold pot
  rw [← hR]
  rw [e1] at h
  have hμ : 0 ≤ 8 * α * M * θ := by positivity
  have h10 : 8 * α * M * θ * ((a * R / M + α * y) / R) ≤ s * (8 * α * M * θ) * ((c - k / M * y) / R) := by
    calc _ ≤ 8 * α * M * θ * ((s * (c - k / M * y)) / R) := by gcongr
      _ = _ := by ring
  have h11 : (s * (8 * α * M * θ)) ^ 2 / 8 * ∑ i ∈ range y, 1 / ((M : ℝ) - i - 1) ^ 2 ≤
      (8 * α * M * θ) * (α * y / R) := by
    calc _ = 8 * (α * M * θ) ^ 2 * ∑ i ∈ range y, 1 / ((M : ℝ) - i - 1) ^ 2 := by rw [mul_pow, hs2]; ring
      _ ≤ 8 * (α * M * θ) ^ 2 * ((1 + 3 / R) * (y / (M * R))) := by gcongr
      _ = 8 * α * M * θ * (α * y / R) * (θ * (1 + 3 / R)) := by field_simp
      _ ≤ 8 * α * M * θ * (α * y / R) * 1 := by gcongr
      _ = _ := by ring
  have h12 : 8 * α * M * θ * ((a * R / M + α * y) / R) = 8 * θ * α * a + (8 * α * M * θ) * (α * y / R) := by
    field_simp
  linarith

/-- **Crossing bound.** The proportion of the `k`-subsets of `[0, M)` whose count in some `[0, y)` differs from the
mean `k y / M`, in the direction `s = ±1`, by at least `a (1 - y/M) + α y`. -/
theorem crossing {M k : ℕ} {a α θ s : ℝ} (hs : s = 1 ∨ s = -1) (ha : 0 ≤ a) (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ)
    (hθ1 : θ * (1 + 6 / (α * M)) ≤ 1) (hM : 0 < M) :
    ((hits M (fun y c => a * (1 - y / M) + α * y ≤ s * (c - k / M * y)) 0 0 k).card : ℝ) ≤
      M.choose k * Real.exp (-(8 * θ * α * a)) := by
  by_cases hk : k ≤ M
  swap
  · rw [hits_empty (by omega), card_empty]; push_cast; positivity
  obtain ⟨R, rfl⟩ : ∃ R, M = R + 1 := ⟨M - 1, by omega⟩
  have := hits_le (M := R + 1) (k := k) (μ := s * (8 * α * (R + 1 : ℕ) * θ)) (lam := 8 * θ * α * a)
    (E := fun y c => a * (1 - y / (R + 1 : ℕ)) + α * y ≤ s * (c - k / (R + 1 : ℕ) * y))
    (fun y c h1 h2 h3 h4 => pot_cross hs hk h1 h2 h3 ha hα hα1 hθ hθ1 h4) R 0 0 k (by omega) (by omega)
  simpa [pot] using this

end Last
