module

public import Joined.FirstCrossingCounts

@[expose] public section

open Finset

namespace WindowRanks

open WindowSlices.Prefix in
/-- The finite Bernoulli crossing estimate used in §22.3(3). Multiplying each
first-crossing probability by the bound on the remaining endpoint atom retains
that atom in the estimate. The same calculation applies to the reversed law. -/
theorem crossing_atom {M limit : ℕ} {crosses : ℕ → ℕ → Prop}
    (rate atom level : ℝ) (potential : ℕ → ℕ → ℝ)
    (hrate : rate ∈ Set.Icc 0 1) (hatom : 0 ≤ atom)
    (hlimit : limit < M) (hcutoff : ∀ y c, limit < y → ¬crosses y c)
    (hcross : ∀ y c, crosses y c → level ≤ potential y c)
    (hbound : ∀ y x : ℕ, y ≤ limit →
      ((M - y).choose x : ℝ) * rate^x * (1 - rate)^(M - y - x) ≤ atom)
    (hstep : ∀ y c : ℕ, y < limit →
      (1 - rate) * Real.exp (potential (y + 1) c - level) +
        rate * Real.exp (potential (y + 1) (c + 1) - level) ≤
      Real.exp (potential y c - level)) :
    ∀ remaining y c x : ℕ, y + remaining = limit →
      ((hits M crosses y c x).card : ℝ) * rate^x * (1 - rate)^(M - y - x) ≤
        atom * Real.exp (potential y c - level) := by
  intro remaining
  induction remaining with
  | zero =>
    intro y c x hy
    by_cases hc : crosses y c
    · have hfirst := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hits_card (M := M) (E := crosses) (y := y) (c := c) (x := x))
          (pow_nonneg hrate.1 x)) (pow_nonneg (sub_nonneg.mpr hrate.2) (M - y - x))
      exact (hfirst.trans (hbound y x (by omega))).trans
        (le_mul_of_one_le_right hatom (Real.one_le_exp (sub_nonneg.mpr (hcross y c hc))))
    · have hempty : hits M crosses y c x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro X hX
        obtain ⟨_, z, hz, hp⟩ := mem_hits.mp hX
        rw [mem_Ico] at hz
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · exact hc (by simpa using hp)
        · exact hcutoff z _ (by omega) hp
      rw [hempty]
      simp [mul_nonneg, hatom, Real.exp_nonneg]
  | succ remaining ih =>
    intro y c x hy
    by_cases hx : x ≤ M - y
    swap
    · rw [hits_empty (by omega : M - y < x)]
      simp [mul_nonneg, hatom, Real.exp_nonneg]
    by_cases hc : crosses y c
    · have hfirst := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hits_card (M := M) (E := crosses) (y := y) (c := c) (x := x))
          (pow_nonneg hrate.1 x)) (pow_nonneg (sub_nonneg.mpr hrate.2) (M - y - x))
      exact (hfirst.trans (hbound y x (by omega))).trans
        (le_mul_of_one_le_right hatom (Real.one_le_exp (sub_nonneg.mpr (hcross y c hc))))
    · have hsplit := hits_step (x := x) (by omega : y < M) hc
      have hcast : ((hits M crosses y c x).card : ℝ) ≤
          (hits M crosses (y + 1) c x).card +
            if 0 < x then ((hits M crosses (y + 1) (c + 1) (x - 1)).card : ℝ) else 0 := by
        by_cases hxpos : 0 < x <;> simp only [hxpos, ite_true, ite_false] at hsplit ⊢ <;> exact_mod_cast hsplit
      have hzero : ((hits M crosses (y + 1) c x).card : ℝ) * rate^x *
            (1 - rate)^(M - y - x) ≤
          (1 - rate) * (atom * Real.exp (potential (y + 1) c - level)) := by
        by_cases hz : x ≤ M - (y + 1)
        · have hi := ih (y + 1) c x (by omega)
          rw [show M - y - x = M - (y + 1) - x + 1 by omega, pow_succ]
          calc
            _ = (1 - rate) * (((hits M crosses (y + 1) c x).card : ℝ) * rate^x *
                (1 - rate)^(M - (y + 1) - x)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hrate.2)
        · rw [hits_empty (by omega : M - (y + 1) < x)]
          simp [mul_nonneg, hatom, Real.exp_nonneg, sub_nonneg.mpr hrate.2]
      have hone : (if 0 < x then ((hits M crosses (y + 1) (c + 1) (x - 1)).card : ℝ) else 0) *
          rate^x * (1 - rate)^(M - y - x) ≤
          rate * (atom * Real.exp (potential (y + 1) (c + 1) - level)) := by
        split
        · rename_i hp
          have hi := ih (y + 1) (c + 1) (x - 1) (by omega)
          have heq : M - y - x = M - (y + 1) - (x - 1) := by omega
          conv_lhs => rw [show x = x - 1 + 1 by omega, pow_succ, ← show x = x - 1 + 1 by omega]
          rw [heq]
          calc
            _ = rate * (((hits M crosses (y + 1) (c + 1) (x - 1)).card : ℝ) *
                rate^(x - 1) * (1 - rate)^(M - (y + 1) - (x - 1))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hi hrate.1
        · simp [mul_nonneg, hatom, Real.exp_nonneg, hrate.1]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcast (pow_nonneg hrate.1 _))
          (pow_nonneg (sub_nonneg.mpr hrate.2) _)
        _ = _ := by rw [add_mul, add_mul]
        _ ≤ _ := add_le_add hzero hone
        _ = atom * ((1 - rate) * Real.exp (potential (y + 1) c - level) +
              rate * Real.exp (potential (y + 1) (c + 1) - level)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hstep y c (by omega)) hatom

end WindowRanks

namespace WindowRanks

/-- The exponential potential for a Bernoulli count. Choosing the sign of
`tilt` handles counts and their negatives in the two crossing estimates. -/
noncomputable def bernoulliLogMGF (rate tilt : ℝ) : ℝ :=
  Real.log ((1 - rate) * Real.exp (-tilt * rate) +
    rate * Real.exp (tilt * (1 - rate)))

theorem bernoulli_potential_step (rate tilt level : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (y c : ℕ) :
    let p := fun y c : ℕ => tilt * ((c : ℝ) - rate * y) - y * bernoulliLogMGF rate tilt
    (1 - rate) * Real.exp (p (y + 1) c - level) +
      rate * Real.exp (p (y + 1) (c + 1) - level) = Real.exp (p y c - level) := by
  simp only [Nat.cast_add, Nat.cast_one]
  let B := (1 - rate) * Real.exp (-tilt * rate) + rate * Real.exp (tilt * (1 - rate))
  have hB : 0 < B := by
    dsimp [B]
    by_cases h : rate = 1
    · subst rate
      simp
    · have hfirst := mul_pos (sub_pos.mpr (lt_of_le_of_ne hrate.2 h)) (Real.exp_pos (-tilt * rate))
      have hsecond := mul_nonneg hrate.1 (Real.exp_nonneg (tilt * (1 - rate)))
      linarith
  let exponent := tilt * ((c : ℝ) - rate * y) - y * bernoulliLogMGF rate tilt - level
  have hzero : tilt * ((c : ℝ) - rate * (↑y + 1)) -
        (↑y + 1) * bernoulliLogMGF rate tilt - level =
      exponent + (-tilt * rate) - bernoulliLogMGF rate tilt := by dsimp [exponent]; ring
  have hone : tilt * ((↑c + 1 : ℝ) - rate * (↑y + 1)) -
        (↑y + 1) * bernoulliLogMGF rate tilt - level =
      exponent + tilt * (1 - rate) - bernoulliLogMGF rate tilt := by dsimp [exponent]; ring
  rw [hzero, hone, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add]
  change (1 - rate) * (Real.exp exponent * Real.exp (-tilt * rate) / Real.exp (Real.log B)) +
    rate * (Real.exp exponent * Real.exp (tilt * (1 - rate)) / Real.exp (Real.log B)) =
      Real.exp exponent
  rw [Real.exp_log hB]
  calc
    _ = Real.exp exponent * B / B := by dsimp [B]; ring
    _ = _ := mul_div_cancel_right₀ _ hB.ne'

end WindowRanks

namespace WindowRanks

/-- Stop at the first crossing through the supplied cutoff, with `none` if
there is no crossing. In §22.3(3) the cutoff is `M / 2`. -/
def firstCrossing (limit : ℕ) (crosses : ℕ → Bool) : Option ℕ :=
  (List.range (limit + 1)).find? crosses

example : firstCrossing 7 (fun j => decide (3 ≤ j)) = some 3 := by decide
example : firstCrossing 2 (fun j => decide (3 ≤ j)) = none := by decide

theorem firstCrossing_isSome (limit : ℕ) (crosses : ℕ → Bool) :
    (firstCrossing limit crosses).isSome ↔ ∃ y ≤ limit, crosses y := by
  simp only [firstCrossing, List.find?_isSome, List.mem_range, Nat.lt_succ_iff]

open WindowSlices.Prefix in
theorem mem_hits_iff_firstCrossing {M limit x : ℕ} {X : Finset ℕ}
    (hlimit : limit < M) (crosses : ℕ → ℕ → Bool) :
    X ∈ hits M (fun y c => y ≤ limit ∧ crosses y c) 0 0 x ↔
      X ∈ powersetCard x (Ico 0 M) ∧
        (firstCrossing limit (fun y => crosses y (X ∩ Ico 0 y).card)).isSome := by
  rw [mem_hits, firstCrossing_isSome]
  simp only [zero_add, mem_Ico, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hx, y, _, hy, hc⟩
    exact ⟨hx, y, hy, hc⟩
  · rintro ⟨hx, y, hy, hc⟩
    exact ⟨hx, y, hy.trans_lt hlimit, hy, hc⟩

end WindowRanks

namespace WindowRanks

/-- The tilted Bernoulli parameter used for the reversed half of §22.3(3). -/
noncomputable def tiltedRate (rate tilt : ℝ) : ℝ :=
  rate * Real.exp (tilt * (1 - rate)) / Real.exp (bernoulliLogMGF rate tilt)

theorem tiltedRate_complement (rate tilt : ℝ) (hrate : rate ∈ Set.Icc 0 1) :
    1 - tiltedRate rate tilt =
      (1 - rate) * Real.exp (-tilt * rate) / Real.exp (bernoulliLogMGF rate tilt) := by
  let B := (1 - rate) * Real.exp (-tilt * rate) + rate * Real.exp (tilt * (1 - rate))
  have hB : 0 < B := by
    dsimp [B]
    by_cases h : rate = 1
    · subst rate
      simp
    · have hfirst := mul_pos (sub_pos.mpr (lt_of_le_of_ne hrate.2 h)) (Real.exp_pos (-tilt * rate))
      have hsecond := mul_nonneg hrate.1 (Real.exp_nonneg (tilt * (1 - rate)))
      linarith
  unfold tiltedRate bernoulliLogMGF
  rw [Real.exp_log hB]
  calc
    _ = (B - rate * Real.exp (tilt * (1 - rate))) / B := by
      rw [sub_div, div_self hB.ne']
    _ = _ := by dsimp [B]; ring

/-- Change of measure at a specified endpoint. The multiplier applies equally
to all paths ending at that count, including paths selected by a crossing. -/
theorem bernoulli_endpoint_tilt (rate tilt : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (M x : ℕ) (hx : x ≤ M) :
    (tiltedRate rate tilt)^x * (1 - tiltedRate rate tilt)^(M - x) =
      (rate^x * (1 - rate)^(M - x)) *
        Real.exp (tilt * ((x : ℝ) - rate * M) - M * bernoulliLogMGF rate tilt) := by
  rw [tiltedRate_complement rate tilt hrate, tiltedRate, div_pow, div_pow, mul_pow, mul_pow,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [show tilt * ((x : ℝ) - rate * M) - M * bernoulliLogMGF rate tilt =
      (x : ℝ) * (tilt * (1 - rate)) + ((M - x : ℕ) : ℝ) * (-tilt * rate) -
        ((x : ℝ) * bernoulliLogMGF rate tilt +
          ((M - x : ℕ) : ℝ) * bernoulliLogMGF rate tilt) by rw [Nat.cast_sub hx]; ring]
  rw [Real.exp_sub, Real.exp_add, Real.exp_add]
  ring

end WindowRanks

namespace WindowRanks

/-- The tilted law has inverse exponential moment `exp (-ψ)` when the
increments are centred at the original rate. This is the reversed potential. -/
theorem tilted_inverse_moment (rate tilt : ℝ) (hrate : rate ∈ Set.Icc 0 1) :
    (1 - tiltedRate rate tilt) * Real.exp (tilt * rate) +
      tiltedRate rate tilt * Real.exp (-tilt * (1 - rate)) =
      Real.exp (-bernoulliLogMGF rate tilt) := by
  rw [tiltedRate_complement rate tilt hrate, tiltedRate, Real.exp_neg,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

open WindowSlices.Prefix in
/-- The forward half of the Bernoulli bridge calculation in §22.3(3).
`atom` bounds every possible remaining endpoint atom. -/
theorem early_crossing_atom {M x : ℕ} (hM : 0 < M)
    (rate tilt threshold slope : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (hslope : bernoulliLogMGF rate tilt ≤ slope) {atom : ℝ} (hatom : 0 ≤ atom)
    (hbound : ∀ y k : ℕ, y ≤ M / 2 →
      ((M - y).choose k : ℝ) * rate^k * (1 - rate)^(M - y - k) ≤ atom) :
    ((hits M (fun y c => y ≤ M / 2 ∧
      threshold + slope * y ≤ tilt * ((c : ℝ) - rate * y)) 0 0 x).card : ℝ) *
      rate^x * (1 - rate)^(M - x) ≤ atom * Real.exp (-threshold) := by
  let p := fun y c : ℕ => tilt * ((c : ℝ) - rate * y) - y * bernoulliLogMGF rate tilt
  have hpass (y c : ℕ) (h : y ≤ M / 2 ∧
      threshold + slope * y ≤ tilt * ((c : ℝ) - rate * y)) : threshold ≤ p y c := by
    dsimp [p]
    have hterm := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg (α := ℝ) y)
    nlinarith [h.2]
  have h := crossing_atom rate atom threshold p hrate hatom (by omega : M / 2 < M)
    (fun y _ hy hc => (not_le_of_gt hy) hc.1) hpass hbound
    (fun y c _ => (bernoulli_potential_step rate tilt threshold hrate y c).le)
    (M / 2) 0 0 x (Nat.zero_add _)
  simpa [p] using h

end WindowRanks

namespace WindowRanks

/-- One step of the reversed martingale, still centred at the original rate. -/
theorem reverse_potential_step (rate tilt level : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (y c : ℕ) :
    let p := fun y c : ℕ => -tilt * ((c : ℝ) - rate * y) + y * bernoulliLogMGF rate tilt
    (1 - tiltedRate rate tilt) * Real.exp (p (y + 1) c - level) +
      tiltedRate rate tilt * Real.exp (p (y + 1) (c + 1) - level) =
      Real.exp (p y c - level) := by
  simp only [Nat.cast_add, Nat.cast_one]
  let ψ := bernoulliLogMGF rate tilt
  let exponent := -tilt * ((c : ℝ) - rate * y) + y * ψ - level
  have hzero : -tilt * ((c : ℝ) - rate * (↑y + 1)) + (↑y + 1) * ψ - level =
      exponent + ψ + tilt * rate := by dsimp [exponent]; ring
  have hone : -tilt * ((↑c + 1 : ℝ) - rate * (↑y + 1)) + (↑y + 1) * ψ - level =
      exponent + ψ + -tilt * (1 - rate) := by dsimp [exponent]; ring
  change (1 - tiltedRate rate tilt) *
      Real.exp (-tilt * ((c : ℝ) - rate * (↑y + 1)) + (↑y + 1) * ψ - level) +
    tiltedRate rate tilt *
      Real.exp (-tilt * ((↑c + 1 : ℝ) - rate * (↑y + 1)) + (↑y + 1) * ψ - level) =
    Real.exp exponent
  rw [hzero, hone]
  calc
    _ = Real.exp (exponent + ψ) *
        ((1 - tiltedRate rate tilt) * Real.exp (tilt * rate) +
          tiltedRate rate tilt * Real.exp (-tilt * (1 - rate))) := by
      simp only [Real.exp_add]
      ring
    _ = _ := by
      rw [tilted_inverse_moment rate tilt hrate, ← Real.exp_add]
      congr 1
      change exponent + ψ + -ψ = exponent
      ring

open WindowSlices.Prefix in
/-- The late crossing, counted from the endpoint. The assumption on remaining
atoms is taken under the tilted law. Changing measure cancels the factor
`exp (M * ψ)`, giving the same exponential loss as for an early crossing. -/
theorem late_crossing_atom {M x : ℕ} (hM : 0 < M) (hx : x ≤ M)
    (rate tilt slack slope : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (hslope : bernoulliLogMGF rate tilt ≤ slope) {atom : ℝ} (hatom : 0 ≤ atom)
    (hbound : ∀ y k : ℕ, y ≤ M / 2 →
      ((M - y).choose k : ℝ) * (tiltedRate rate tilt)^k *
        (1 - tiltedRate rate tilt)^(M - y - k) ≤ atom) :
    ((hits M (fun y c => y ≤ M / 2 ∧
      (M - (y : ℝ)) * slope - slack ≤ -tilt * ((c : ℝ) - rate * y)) 0 0 x).card : ℝ) *
      rate^x * (1 - rate)^(M - x) ≤
        atom * Real.exp (-tilt * ((x : ℝ) - rate * M) + slack) := by
  let ψ := bernoulliLogMGF rate tilt
  let q := tiltedRate rate tilt
  let p := fun y c : ℕ => -tilt * ((c : ℝ) - rate * y) + y * ψ
  let level := M * ψ - slack
  have hq : q ∈ Set.Icc 0 1 := by
    constructor
    · exact div_nonneg (mul_nonneg hrate.1 (Real.exp_nonneg _)) (Real.exp_nonneg _)
    · apply sub_nonneg.mp
      change 0 ≤ 1 - tiltedRate rate tilt
      rw [tiltedRate_complement rate tilt hrate]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hrate.2) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  let late := fun y c : ℕ => y ≤ M / 2 ∧
      (M - (y : ℝ)) * slope - slack ≤ -tilt * ((c : ℝ) - rate * y)
  have hpass (y c : ℕ) (h : late y c) : level ≤ p y c := by
    have hy : (y : ℝ) ≤ M := by exact_mod_cast (h.1.trans (Nat.div_le_self ..))
    have hscale := mul_le_mul_of_nonneg_left hslope (sub_nonneg.mpr hy)
    dsimp [p, level]
    have hz := h.2
    nlinarith [hz]
  have h := crossing_atom q atom level p hq hatom (by omega : M / 2 < M)
    (fun y _ hy hc => (not_le_of_gt hy) hc.1) hpass hbound
    (fun y c _ => (reverse_potential_step rate tilt level hrate y c).le)
    (M / 2) 0 0 x (Nat.zero_add _)
  let changeLaw := Real.exp (tilt * ((x : ℝ) - rate * M) - M * ψ)
  have hchange : q^x * (1 - q)^(M - x) = (rate^x * (1 - rate)^(M - x)) * changeLaw :=
    bernoulli_endpoint_tilt rate tilt hrate M x hx
  rw [Nat.sub_zero, mul_assoc, hchange, ← mul_assoc, ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ (show 0 < changeLaw from Real.exp_pos _)
  calc
    _ ≤ atom * Real.exp (-level) := by simpa only [p, late, Nat.cast_zero, mul_zero, sub_zero, zero_mul, zero_add, zero_sub] using h
    _ = _ := by
      unfold changeLaw
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [level]
      ring

end WindowRanks
