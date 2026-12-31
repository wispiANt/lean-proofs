module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Eventual numerical bounds for the record tester and sparse layouts

All thresholds are taken before choosing the descent parameter τ, so the
same lower bound on the scale works for every allowed τ.
-/

namespace AlonThree.ScaleBounds
open Filter

/-- A fixed monomial in the scale is eventually smaller than 2^v. -/
theorem eventual_monomial (a k : ℕ) : ∀ᶠ v : ℕ in atTop, a * v^k < 2^v := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul
    (a : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv
  change (a : ℝ) * ((v : ℝ)^k / 2^v) < 1 at hv
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hv
  exact_mod_cast hv

/-- Bound an arbitrary positive power of a linear function of the
logarithmic size, uniformly in its polynomial range. -/
theorem eventual_polylog (F a b k : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ τ : ℕ, 0 < τ → τ ≤ v^F → a * (b*τ)^k < 2^v := by
  filter_upwards [eventual_monomial (a * b^k) (F*k)] with v h τ _ ht
  refine lt_of_le_of_lt ?_ h
  rw [mul_pow, ← mul_assoc, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

/-- The parameter Q for a universe of size n = (2^τ)^6. -/
def decoderCost (τ : ℕ) := (Nat.log 2 (((2^τ)^6)^24) + 2)^451

theorem decoderCost_eq (τ : ℕ) : decoderCost τ = (144 * τ + 2)^451 := by
  rw [decoderCost, ← pow_mul, ← pow_mul, Nat.log_pow (by decide)]
  rw [show τ * (6 * 24) = 144 * τ by omega]

set_option exponentiation.threshold 500 in
theorem eventual_decoderCost (F : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ τ : ℕ, v ≤ τ → τ ≤ v^F → 4 * decoderCost τ < 2^v := by
  filter_upwards [eventually_ge_atTop 1, eventual_polylog F 4 146 451] with v hv h τ hl hu
  rw [decoderCost_eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show 144*τ+2 ≤ 146*τ by omega) 451)) (h τ (by omega) hu)

set_option exponentiation.threshold 420000 in
/-- The exponent 6·69360 + 1 is covered by the chosen B. -/
theorem tester_room {v τ B D : ℕ} (hl : v ≤ τ) (hb : 500000 ≤ B)
    (hd : (2^τ)^B ≤ D) (hq : 4 * decoderCost τ < 2^v) :
    2 * decoderCost τ * ((2^τ)^6)^69360 < D := by
  have cost : 2 * decoderCost τ < 2^τ := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
      (hq.trans_le (Nat.pow_le_pow_right (by decide) hl))
  calc
    _ < 2^τ * ((2^τ)^6)^69360 := Nat.mul_lt_mul_of_pos_right cost (by positivity)
    _ = (2^τ)^(6*69360+1) := by rw [pow_succ' (2^τ) (6*69360), pow_mul]
    _ ≤ (2^τ)^B := Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) ((by decide : 6*69360+1 ≤ 500000).trans hb)
    _ ≤ D := hd

/-- With x ≤ D the charge costs at most 4Q per block. -/
theorem tester_pay {v τ D x loss : ℕ} (hx : x ≤ D) (hloss : 2^v ≤ loss)
    (hq : 4 * decoderCost τ < 2^v) :
    2 * decoderCost τ * (x + D) ≤ D * loss := by
  calc
    _ ≤ 2 * decoderCost τ * (D + D) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hx D)
    _ = D * (4 * decoderCost τ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hq.le.trans hloss)

/-- Both numerical hypotheses of record_tester, with a uniform scale
threshold. This also covers the rise τ = 16v for any F ≥ 2 at large v. -/
theorem eventual_tester (F : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ τ B D x : ℕ, v ≤ τ → τ ≤ v^F → 500000 ≤ B →
      (2^τ)^B ≤ D → x ≤ D →
      let n : ℕ := (2^τ)^6
      let Q := (Nat.log 2 (n^24)+2)^451
      2 ≤ n ∧ 2 * Q * n^69360 < D ∧ 2 * Q * (x + D) ≤ D * 2^(16*v) := by
  filter_upwards [eventually_ge_atTop 1, eventual_decoderCost F] with v hv h τ B D x hl hu hb hd hx
  have hq := h τ hl hu
  refine ⟨?_, tester_room hl hb hd hq, tester_pay hx ?_ hq⟩
  · exact (Nat.le_self_pow (by omega : τ ≠ 0) 2).trans (Nat.le_self_pow (by decide) _)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The simultaneous conclusions support the geometry lemma,
the block and list bounds, and the row budget for sparse allocation. -/
theorem eventual_layout (F : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ τ f : ℕ, v^8 ≤ τ → τ ≤ v^F → 1 ≤ f → 500*f ≤ v →
      let W : ℕ := 2^(10*f*v)
      let H : ℕ := 2^(τ-500*f*v)
      τ ≤ 2^v ∧ 500*(3*τ)^2 ≤ 2^(8*v)/4 ∧
        2000*(3*τ)^2 * 2^(8*f*v) ≤ W ∧
        20000*(3*τ)^2 * (8*H) * W^4 ≤ 2^(τ-10*v) := by
  filter_upwards [eventual_monomial 1 F, eventual_polylog F 160000 3 2,
      eventually_ge_atTop 1] with v he h hv τ f hl hu hf hfv0
  have hvt := (Nat.le_self_pow (by decide : 8 ≠ 0) v).trans hl
  have hc := (h τ (by omega) hu).le
  have hc' := (Nat.mul_le_mul_right _ (by decide : 2000 ≤ 160000)).trans hc
  have hfv : v ≤ f*v := Nat.le_mul_of_pos_left v hf
  have upper : τ ≤ 2^v := hu.trans (by simpa using he.le)
  refine ⟨upper, Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr ?_, ?_, ?_⟩
  · exact le_trans (by omega : 500*(3*τ)^2 * 4 ≤ 2^v) (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.mul_le_mul_right _ hc').trans ?_
    rw [← pow_add, mul_assoc, mul_assoc 10]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have fits := (Nat.mul_le_mul_right v hfv0).trans
      ((show v*v ≤ v^8 by rw [← sq]; exact Nat.pow_le_pow_right hv (by decide)).trans hl)
    change 20000*(3*τ)^2 * (8*2^(τ-500*f*v)) * (2^(10*f*v))^4 ≤ _
    rw [show 20000*(3*τ)^2 * (8*2^(τ-500*f*v)) =
      160000*(3*τ)^2 * 2^(τ-500*f*v) by ring]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← pow_add, ← pow_mul, ← pow_add, mul_assoc 10, mul_assoc 500]
    rw [mul_assoc 500] at fits
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The row supply and next reservation in a rise. Even a block of size
2^v would fit the allocation budget. -/
theorem eventual_rise (C : ℕ) :
    ∀ᶠ v : ℕ in atTop, 10^7 * (C*v)^2 ≤ 2^(8*v)/4 ∧
      ∀ a : ℕ, a ≤ 2^v → 20000*(48*v)^2 * 2^(8*v) * a^4 ≤ 2^(15*v) := by
  filter_upwards [eventual_monomial (4*10^7*C^2) 2, eventual_monomial (20000*48^2) 2]
      with v h h'
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show 10^7 * (C*v)^2 * 4 = 4*10^7*C^2*v^2 by ring]
    exact h.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro a ha
    rw [mul_pow, ← mul_assoc 20000]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h'.le) (Nat.pow_le_pow_left ha _)).trans ?_
    rw [← pow_add, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- At the next rise, the available loss is determined by the previous
scale v, even though the tester uses the new scale C·v. -/
theorem eventual_rise_tester (C : ℕ) (hc : 1 ≤ C) :
    ∀ᶠ v : ℕ in atTop, ∀ B : ℕ, 500000 ≤ B →
      let T : ℕ := 2^(16*(C*v))
      let n := T^6
      let Q := (Nat.log 2 (n^24)+2)^451
      2 ≤ n ∧ 2 * Q * n^69360 < T^B ∧ 2 * Q * (0 + T^B) ≤ T^B * 2^(16*v) := by
  filter_upwards [eventually_ge_atTop (16*C), eventual_tester 2] with v hv h B hb
  have hl : v ≤ 16*(C*v) := (Nat.le_mul_of_pos_left _ hc).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have hu : 16*(C*v) ≤ v^2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ hv
  exact h _ B _ 0 hl hu hb le_rfl (Nat.zero_le _)

set_option exponentiation.threshold 70000 in
/-- A rise can also start with a separately supplied polylogarithmic
loss bound, without referring to a preceding scale. -/
theorem eventual_rise_from_loss :
    ∀ᶠ v : ℕ in atTop, ∀ B D loss : ℕ, 500000 ≤ B →
      let T : ℕ := 2^(16*v)
      let n := T^6
      let Q := (Nat.log 2 (n^24)+2)^451
      T^B ≤ D → 4*Q ≤ loss →
      2 ≤ n ∧ 2 * Q * n^69360 < D ∧ 2 * Q * (0 + D) ≤ D * loss := by
  filter_upwards [eventually_ge_atTop 16, eventual_tester 2] with v hv h B D loss hb T n Q hd hl
  have hu : 16*v ≤ v^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hv
  obtain ⟨hn, room, _⟩ := h (16*v) B D 0 (by omega) hu hb hd (Nat.zero_le _)
  refine ⟨hn, room, ?_⟩
  rw [Nat.zero_add, mul_comm _ D]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans hl)

/-- The loss of the raised block can be T. We only need D ≥ 4, a
positive previous loss and the weaker size bound s ≤ 2^v. -/
theorem rise_loss_budget {v D s loss : ℕ} (hv : 1 ≤ v) (hd : 4 ≤ D)
    (hs : s ≤ 2^v) (hl : 1 ≤ loss) :
    2^(16*v) + 2^(8*v) * D * s ≤ (2^(16*v) - 2^(15*v)) * D * loss := by
  have small : 4 * (2^(8*v) * s) ≤ 2^(16*v) := by
    refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hs)).trans ?_
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have half : 2 * 2^(15*v) ≤ 2^(16*v) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let gap := 2^(16*v) - 2^(15*v)
  have step : 2^(16*v) + 4 * (2^(8*v) * s) ≤ 4 * gap := by unfold gap; omega
  have big := Nat.mul_le_mul_right D step
  rw [add_mul, mul_assoc 4, mul_assoc 4] at big
  have first := Nat.mul_le_mul_left (2^(16*v)) hd
  rw [mul_comm (2^(16*v)) 4] at first
  refine le_trans ?_ (Nat.le_mul_of_pos_right (gap*D) hl)
  rw [mul_right_comm _ D s]
  omega

end AlonThree.ScaleBounds
