module

public import FixedProof.Scores.MaxC

@[expose] public section

/-! The Bessel estimate for the addition step of Lemma 40(iii).
The membership indicators of a uniform slice have a common mean and a common
off-diagonal second moment. Using the deterministic number of present labels
centres the covariances even if the tested function depends on the full order. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Bessel's inequality for the covariances with exchangeable membership
indicators whose sum is deterministic. Here the indicators mark absence,
and conditioning on a fixed label being absent divides its covariance by p. -/
theorem addition_bessel [Nonempty Ω] [Nonempty I]
    (bit : I → Ω → ℝ) (T : Ω → ℝ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hc : ∀ i j, EE (fun w => bit i w * bit j w) = if i = j then p else q)
    (hs : ∀ w, ∑ i, bit i w = (Fintype.card I : ℝ) * p) :
    (𝔼 i, (EE (fun w => T w * bit i w) / p - EE T) ^ 2) ≤
      EE (fun w => T w ^ 2) / ((Fintype.card I : ℝ) * p ^ 2) := by
  let z : I → ℝ := fun i => EE (fun w => T w * bit i w) - p * EE T
  let u : Ω → ℝ := fun w => ∑ i, z i * bit i w
  let S : ℝ := ∑ i, z i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have zsum : ∑ i, z i = 0 := by
    dsimp [z]
    rw [sum_sub_distrib, ← EE_sum]
    have e : (fun w => ∑ i, T w * bit i w) = fun w =>
        ((Fintype.card I : ℝ) * p) * T w := by
      funext w
      rw [← mul_sum, hs, mul_comm]
    rw [e, EE_mul]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  have cross : EE (fun w => T w * u w) = S := by
    have e : (fun w => T w * u w) = fun w => ∑ i, z i * (T w * bit i w) := by
      funext w
      rw [show u w = ∑ i, z i * bit i w from rfl, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hi (i : I) : EE (fun w => z i * (T w * bit i w)) =
        z i ^ 2 + (p * EE T) * z i := by
      rw [EE_mul]
      dsimp [z]
      ring
    rw [e, EE_sum]
    simp only [hi, sum_add_distrib, ← mul_sum, zsum, mul_zero, add_zero, S]
  have uu : EE (fun w => u w ^ 2) = (p - q) * S := by
    have ex : (fun w => u w ^ 2) =
        (fun w => ∑ i, ∑ j, (z i * z j) * (bit i w * bit j w)) := by
      funext w
      simp only [u, pow_two, sum_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [ex, EE_sum]
    simp only [EE_sum, EE_mul, hc]
    have mat (i j : I) :
        (z i * z j) * (if i = j then p else q) =
          q * (z i * z j) + (if i = j then (p - q) * z i ^ 2 else 0) := by
      split_ifs with e
      · subst j
        ring
      · ring
    have row (i : I) : (∑ j, (z i * z j) * (if i = j then p else q)) = (p - q) * z i ^ 2 := by
      simp only [mat, sum_add_distrib, ← mul_sum, zsum, mul_zero, zero_add]
      rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    simp only [row, ← mul_sum, S]
  have tu := EΩ_cs T u
  rw [show EΩ (fun w => T w * u w) = S from cross,
      show EΩ (fun w => u w ^ 2) = (p - q) * S from uu] at tu
  have uu0 : 0 ≤ (p - q) * S := uu ▸ EE_nonneg (fun _ => sq_nonneg _)
  have T0 : 0 ≤ EΩ (fun w => T w ^ 2) := EE_nonneg fun _ => sq_nonneg _
  have hSq := pow_le_pow_left₀ hS tu 2
  rw [mul_pow, Real.sq_sqrt T0, Real.sq_sqrt uu0] at hSq
  have bound : S ≤ EE (fun w => T w ^ 2) := by
    rcases eq_or_lt_of_le hS with hz | hz
    · rw [← hz]; exact T0
    · rw [pow_two] at hSq
      exact le_of_mul_le_mul_right
        (hSq.trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hS (by linarith : p - q ≤ 1)) T0)) hz
  have summation : (∑ i, (EE (fun w => T w * bit i w) / p - EE T) ^ 2) = S / p ^ 2 := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by dsimp [z]; field_simp
  rw [Fintype.expect_eq_sum_div_card, summation, div_div, mul_comm (p ^ 2)]
  exact div_le_div_of_nonneg_right bound (by positivity)

/-- Conditional first and second moments of adding a uniformly chosen forbidden
label. The experiment on partners is already restricted by the current set.
A fixed number of labels must be absent in every outcome. -/
theorem addition_moments [Nonempty Ω] [Nonempty I]
    (absent : I → Ω → Bool) (T : Ω → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q)
    (hm : ∀ i, EE (fun w => if absent i w then (1 : ℝ) else 0) = p)
    (hc : ∀ i j, EE (fun w =>
      (if absent i w then (1 : ℝ) else 0) * (if absent j w then 1 else 0)) =
        if i = j then p else q)
    (hs : ∀ w, ∑ i, (if absent i w then (1 : ℝ) else 0) = (Fintype.card I : ℝ) * p) :
    let step := fun i => (𝔼 w ∈ univ.filter (fun w => absent i w), T w) - EE T
    (𝔼 i, step i) = 0 ∧
      (𝔼 i, (step i) ^ 2) ≤ EE (fun w => T w ^ 2) /
        ((Fintype.card I : ℝ) * p ^ 2) := by
  let bit := fun i w => if absent i w then (1 : ℝ) else 0
  have bit1 : ∀ i w, bit i w ≤ 1 := fun i w => by dsimp [bit]; split <;> norm_num
  let i₀ : I := Classical.choice inferInstance
  have hp1 : p ≤ 1 := by
    rw [← hm i₀]
    calc
      _ ≤ EE (fun _ : Ω => (1 : ℝ)) := EE_mono (bit1 i₀)
      _ = _ := EE_const 1
  have after (i : I) :
      (𝔼 w ∈ univ.filter (fun w => absent i w), T w) =
          EE (fun w => T w * bit i w) / p := by
    let U := (univ : Finset Ω).filter (fun w => absent i w)
    have num : ∑ w, T w * bit i w = ∑ w ∈ U, T w := by
      change (∑ w, T w * bit i w) = ∑ w ∈ (univ : Finset Ω).filter (fun w => absent i w), T w
      rw [sum_filter]
      apply sum_congr rfl
      intro w _
      dsimp [bit]
      split <;> simp_all
    have den : (U.card : ℝ) / Fintype.card Ω = p := by
      rw [← hm i, show EE (bit i) = 𝔼 w, bit i w from rfl,
        Fintype.expect_eq_sum_div_card]
      congr 1
      rw [show (U.card : ℝ) = ∑ w ∈ U, (1 : ℝ) by simp, sum_filter]
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have den' : (U.card : ℝ) = p * Fintype.card Ω := (div_eq_iff hΩ.ne').1 den
    rw [expect_eq_sum_div_card, show EE (fun w => T w * bit i w) =
      𝔼 w, T w * bit i w from rfl, Fintype.expect_eq_sum_div_card, num, den']
    rw [div_div, mul_comm p]
  have cancels : (∑ i, EE (fun w => T w * bit i w)) = (Fintype.card I : ℝ) * p * EE T := by
    rw [← EE_sum]
    have e : (fun w => ∑ i, T w * bit i w) = fun w =>
        ((Fintype.card I : ℝ) * p) * T w := by
      funext w
      rw [← mul_sum, hs, mul_comm]
    rw [e, EE_mul]
  simp only [after]
  constructor
  · rw [Fintype.expect_eq_sum_div_card, sum_sub_distrib, ← sum_div, cancels]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · exact addition_bessel bit T hp hp1 hq hc hs

/-- Symmetry suffices for the moment hypotheses of the addition bound.
Here a relabelling of the available labels preserves the partner sample
space, and the number of available labels absent from a partner is fixed. -/
theorem addition_from_symmetry [Nonempty Ω] [Nonempty I]
    (absent : I → Ω → Bool) (T : Ω → ℝ) {k : ℝ} (hk : 0 < k)
    (hsum : ∀ w, ∑ i, (if absent i w then (1 : ℝ) else 0) = k)
    (relabel : ∀ s : Equiv.Perm I, ∃ e : Equiv.Perm Ω,
      ∀ i w, absent (s i) (e w) = absent i w) :
    let p := k / Fintype.card I
    let step := fun i => (𝔼 w ∈ univ.filter (fun w => absent i w), T w) - EE T
    (𝔼 i, step i) = 0 ∧
      (𝔼 i, (step i) ^ 2) ≤ EE (fun w => T w ^ 2) /
        ((Fintype.card I : ℝ) * p ^ 2) := by
  let bit := fun i w => if absent i w then (1 : ℝ) else 0
  let p := k / Fintype.card I
  have card0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp : 0 < p := div_pos hk card0
  have sym1 (s : Equiv.Perm I) (i : I) : EE (bit (s i)) = EE (bit i) := by
    obtain ⟨e, he⟩ := relabel s
    exact Fintype.expect_equiv e.symm _ _ fun w => by
      dsimp [bit]
      rw [← he i (e.symm w), e.apply_symm_apply]
  let i₀ : I := Classical.choice inferInstance
  have same (i : I) : EE (bit i) = EE (bit i₀) := by
    simpa only [Equiv.swap_apply_left] using (sym1 (Equiv.swap i i₀) i).symm
  have calcMean : (Fintype.card I : ℝ) * EE (bit i₀) = k := calc
    _ = ∑ i : I, EE (bit i) := by rw [sum_congr rfl fun i _ => same i]; simp
    _ = k := by rw [← EE_sum, show (fun w => ∑ i, bit i w) = fun _ => k from funext hsum, EE_const]
  have hm (i : I) : EE (bit i) = p := by
    rw [same, show p = k / Fintype.card I from rfl, eq_div_iff card0.ne', mul_comm]
    exact calcMean
  have hsum' (w : Ω) : ∑ i, bit i w = (Fintype.card I : ℝ) * p := by
    rw [hsum w]
    dsimp [p]
    field_simp
  have sym2 (s : Equiv.Perm I) (i j : I) :
      EE (fun w => bit (s i) w * bit (s j) w) = EE (fun w => bit i w * bit j w) := by
    obtain ⟨e, he⟩ := relabel s
    exact Fintype.expect_equiv e.symm _ _ fun w => by
      dsimp [bit]
      rw [← he i (e.symm w), ← he j (e.symm w), e.apply_symm_apply]
  have diag (i : I) : EE (fun w => bit i w * bit i w) = p := by
    refine (congrArg EE (funext fun w => ?_)).trans (hm i)
    dsimp [bit]
    split <;> norm_num
  have result (q : ℝ) (hq : 0 ≤ q)
      (off : ∀ i j, i ≠ j → EE (fun w => bit i w * bit j w) = q) := by
    have hc (i j : I) :
        EE (fun w => bit i w * bit j w) = if i = j then p else q := by
      split_ifs with h
      · subst j
        exact diag i
      · exact off i j h
    exact addition_moments absent T hp hq hm hc hsum'
  by_cases many : ∃ i j : I, i ≠ j
  · obtain ⟨i₁, j₁, hne⟩ := many
    let q := EE (fun w => bit i₁ w * bit j₁ w)
    have hq : 0 ≤ q := by
      apply EE_nonneg
      intro w
      dsimp [bit]
      split <;> split <;> norm_num
    apply result q hq
    intro i j hij
    let s := Equiv.swap i i₁
    have hi : s i = i₁ := Equiv.swap_apply_left _ _
    have hj : s j ≠ i₁ := fun h => hij (s.injective (hi.trans h.symm))
    let t := Equiv.swap (s j) j₁
    have e₁ : (s.trans t) i = i₁ := by
      rw [Equiv.trans_apply, hi]
      exact Equiv.swap_apply_of_ne_of_ne hj.symm hne
    have e₂ : (s.trans t) j = j₁ := Equiv.swap_apply_left _ _
    simpa only [e₁, e₂] using (sym2 (s.trans t) i j).symm
  · exact result 0 le_rfl fun i j hij => (many ⟨i, j, hij⟩).elim

end Exchange
