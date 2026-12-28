module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.EntropyPairCost

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Entropy integrand for a nonnegative density relative to a uniform law. -/
noncomputable def entropyDensity (x : ℝ) : ℝ := x * Real.log x

theorem offDiag_eq_filter {α : Type*} [DecidableEq α] (S : Finset α) :
    S.offDiag = (S ×ˢ S).filter (fun z => z.1 ≠ z.2) := by
  ext z
  simp [mem_offDiag, and_assoc]

theorem sum_offDiag_erase {α : Type*} [DecidableEq α] (S : Finset α) (f : α × α → ℝ) :
    (∑ z ∈ S.offDiag, f z) = ∑ x ∈ S, ∑ y ∈ S.erase x, f (x,y) := by
  rw [offDiag_eq_filter, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  congr 1
  ext y
  simp [ne_comm, and_comm]

private theorem sum_offDiag_fiber₁ {α : Type*} [DecidableEq α] {S : Finset α}
    {x : α} (hx : x ∈ S) (f : α × α → ℝ) :
    (∑ z ∈ S.offDiag.filter (fun z => z.1 = x), f z) = ∑ y ∈ S.erase x, f (x,y) := by
  rw [sum_filter, sum_offDiag_erase]
  have hh (z : α) : (∑ y ∈ S.erase z, if (z,y).1 = x then f (z,y) else 0) =
      if z = x then (∑ y ∈ S.erase z, f (z,y)) else 0 := by
    by_cases h : z = x <;> simp [h]
  simp only [hh]
  rw [sum_ite_eq', ite_eq_left hx]

private theorem sum_offDiag_fiber₂ {α : Type*} [DecidableEq α] {S : Finset α}
    {x : α} (hx : x ∈ S) (f : α × α → ℝ) :
    (∑ z ∈ S.offDiag.filter (fun z => z.2 = x), f z) = ∑ y ∈ S.erase x, f (y,x) := by
  have h := sum_offDiag_fiber₁ hx (fun z => f z.swap)
  change _ = ∑ y ∈ S.erase x, f (y,x) at h
  rw [← h]
  refine sum_bij (fun z _ => z.swap) ?_ (fun z _ w _ h => Prod.swap_injective h)
    ?_ (fun z _ => by simp)
  · intro z hz
    obtain ⟨hD, ht⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp hD
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₂,h₁,hn.symm⟩, ht⟩
  · intro z hz
    obtain ⟨hD, ht⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp hD
    exact ⟨z.swap, mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₂,h₁,hn.symm⟩, ht⟩, by simp⟩

private theorem entropy_density_rescale {m : ℝ} (hm : 0 < m) {β : Type*} (T : Finset β) (a : β → ℝ)
    (hT : 0 < (T.card : ℝ)) (ha : ∀ x ∈ T, 0 ≤ a x) (hmT : (𝔼 x ∈ T, a x) = m) :
    m * (∑ x ∈ T, (a x / (T.card * m)) *
        Real.log ((a x / (T.card * m)) * T.card)) =
      (𝔼 x ∈ T, entropyDensity (a x)) - entropyDensity m := by
  have he : (𝔼 x ∈ T, entropyDensity (a x)) - entropyDensity m =
      𝔼 x ∈ T, (entropyDensity (a x) - a x * Real.log m) := by
    rw [expect_sub_distrib, ← expect_mul, hmT]
    rfl
  rw [he, expect_eq_sum_div_card, sum_div, mul_sum]
  apply sum_congr rfl
  intro x hx
  rcases (ha x hx).eq_or_lt with h | h
  · simp [← h, entropyDensity]
  rw [show a x / (T.card * m) * T.card = a x / m by field_simp,
    Real.log_div h.ne' hm.ne']
  unfold entropyDensity
  field_simp
  <;> ring

set_option maxHeartbeats 200000 in
/-- The conditional inequality before normalizing a symmetric density on the
ordered distinct pairs. Its one-coordinate marginal has average `m`. -/
theorem entropy_density_distinct_pair {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : 2 ≤ S.card) (f : α × α → ℝ)
    (hf : ∀ z ∈ S.offDiag, 0 ≤ f z) (hsymm : ∀ z ∈ S.offDiag, f z.swap = f z) :
    let g (x : α) := 𝔼 y ∈ S.erase x, f (x,y)
    let m := 𝔼 z ∈ S.offDiag, f z
    2 * (𝔼 x ∈ S, entropyDensity (g x)) ≤
      (𝔼 z ∈ S.offDiag, entropyDensity (f z)) + entropyDensity m := by
  classical
  let g (x : α) := 𝔼 y ∈ S.erase x, f (x,y)
  let D := S.offDiag
  let m := 𝔼 z ∈ D, f z
  let N : ℝ := S.card
  have hn : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < S.card by omega)
  have hN₁ : 0 < N - 1 := by
    have : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hS
    linarith
  have hD : (D.card : ℝ) = N * (N - 1) := by
    change (S.offDiag.card : ℝ) = _
    rw [offDiag_card, Nat.cast_sub (by nlinarith : S.card ≤ S.card * S.card), Nat.cast_mul]
    dsimp [N]
    ring
  have hd : 0 < (D.card : ℝ) := hD ▸ mul_pos hn hN₁
  have hrow (x : α) (hx : x ∈ S) : ((S.erase x).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]
  have hrows : (∑ x ∈ S, g x) = N * m := by
    simp only [g, m, expect_eq_sum_div_card]
    rw [sum_congr rfl (fun x hx => by rw [hrow x hx]), ← sum_div, ← sum_offDiag_erase,
      hD]
    change (∑ z ∈ D, f z) / (N - 1) = N * ((∑ z ∈ D, f z) / (N * (N - 1)))
    field_simp
  have hgf (x : α) (hx : x ∈ S) : 0 ≤ g x :=
    expect_nonneg fun y hy => hf _ (mem_offDiag.mpr
      ⟨hx, (mem_erase.mp hy).2, (mem_erase.mp hy).1.symm⟩)
  have hm : 0 ≤ m := expect_nonneg hf
  change 2 * (𝔼 x ∈ S, entropyDensity (g x)) ≤
    (𝔼 z ∈ D, entropyDensity (f z)) + entropyDensity m
  rcases hm.eq_or_lt with he | hm
  · have hs : ∑ z ∈ D, f z = 0 := by
      have h := he.symm
      rw [show m = (∑ z ∈ D, f z) / D.card from expect_eq_sum_div_card _ _, div_eq_zero_iff] at h
      exact h.resolve_right hd.ne'
    have hz (z : α × α) (hz : z ∈ D) : f z = 0 :=
      le_antisymm ((single_le_sum hf hz).trans (le_of_eq hs)) (hf z hz)
    have hg (x : α) (hx : x ∈ S) : g x = 0 :=
      (expect_congr rfl (fun y hy => hz _ (mem_offDiag.mpr
        ⟨hx, (mem_erase.mp hy).2, (mem_erase.mp hy).1.symm⟩))).trans (expect_const_zero _)
    have hg₀ : (𝔼 x ∈ S, entropyDensity (g x)) = 0 := by
      rw [expect_congr rfl (g := fun _ => 0) (fun x hx => by simp [hg x hx, entropyDensity]),
        expect_const_zero]
    have hf₀ : (𝔼 z ∈ D, entropyDensity (f z)) = 0 := by
      rw [expect_congr rfl (g := fun _ => 0) (fun z hz' => by simp [hz z hz', entropyDensity]),
        expect_const_zero]
    rw [hg₀, hf₀, ← he]
    simp [entropyDensity]
  · let μ (z : α × α) := f z / (D.card * m)
    let π (x : α) := g x / (N * m)
    have hmarg₁ (x : α) (hx : x ∈ S) :
        (∑ z ∈ D.filter (fun z => z.1 = x), μ z) = π x := by
      rw [sum_offDiag_fiber₁ hx]
      simp only [μ, π, g, ← sum_div, expect_eq_sum_div_card, hrow x hx, hD]
      field_simp
    have hmarg₂ (x : α) (hx : x ∈ S) :
        (∑ z ∈ D.filter (fun z => z.2 = x), μ z) = π x := by
      rw [sum_offDiag_fiber₂ hx, ← hmarg₁ x hx, sum_offDiag_fiber₁ hx]
      exact sum_congr rfl fun y hy => by
        have hh := hsymm (x,y) (mem_offDiag.mpr
          ⟨hx, (mem_erase.mp hy).2, (mem_erase.mp hy).1.symm⟩)
        simp only [μ, ← hh]
        rfl
    have hpsum : ∑ x ∈ S, π x = 1 := by
      simp only [π, ← sum_div, hrows]
      exact div_self (mul_pos hn hm).ne'
    have hmsum : ∑ z ∈ D, μ z = 1 := by
      have hh : (∑ z ∈ D, f z) = (D.card : ℝ) * m := by
        rw [show m = (∑ z ∈ D, f z) / D.card from expect_eq_sum_div_card _ _]
        field_simp
      simp only [μ, ← sum_div, hh]
      exact div_self (mul_pos hd hm).ne'
    have hi := entropy_distinct_pair_cost S hS μ π
      (fun x hx => div_nonneg (hgf x hx) (by positivity)) hpsum
      (by simpa only [← offDiag_eq_filter] using (show ∀ z ∈ D, 0 ≤ μ z from
        fun z hz => div_nonneg (hf z hz) (by positivity)))
      (by simpa only [← offDiag_eq_filter] using hmsum)
      (by simpa only [← offDiag_eq_filter] using hmarg₁)
      (by simpa only [← offDiag_eq_filter] using hmarg₂)
    simp only [← offDiag_eq_filter] at hi
    have hav : (𝔼 x ∈ S, g x) = m := by rw [expect_eq_sum_div_card, hrows]; dsimp [N]; field_simp
    change 2 * (∑ x ∈ S, π x * Real.log (π x * S.card)) ≤
      ∑ z ∈ D, μ z * Real.log (μ z * D.card) at hi
    have hL : m * (∑ x ∈ S, π x * Real.log (π x * S.card)) =
        (𝔼 x ∈ S, entropyDensity (g x)) - entropyDensity m := by
      unfold π N
      exact entropy_density_rescale hm S g hn hgf hav
    have hR : m * (∑ z ∈ D, μ z * Real.log (μ z * D.card)) =
        (𝔼 z ∈ D, entropyDensity (f z)) - entropyDensity m := by
      unfold μ
      exact entropy_density_rescale hm D f hd hf rfl
    have hi' : 2 * ((𝔼 x ∈ S, entropyDensity (g x)) - entropyDensity m) ≤
        (𝔼 z ∈ D, entropyDensity (f z)) - entropyDensity m := by
      rw [← hL, ← hR, ← mul_assoc, mul_comm 2 m, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi hm.le
    linarith only [hi']

end WindowCompare
