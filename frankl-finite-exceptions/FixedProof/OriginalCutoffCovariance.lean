module

public import FixedProof.OriginalInWindow
public import FixedProof.ClippedRankPairing
public import FixedProof.OuterWindowEstimate

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1200000 in
/-- The quantitative covariance estimate relating the actual original cutoff
to the normalized first-level direction, with both rank errors included. -/
theorem original_cutoff_covariance {r : ℕ} (hr : 3 ≤ r) {A : ℝ} (hA : 1 ≤ A) (N : ℕ) :
    ∃ δ₁ C₁ C₂ C₃ : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ η₀ > 0,
      ∀ {n m d K t u L y : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ →
      1 < m → 1 < n - m → ((r - 1) * L : ℕ) * HH h m ≤ A →
      y ≤ L → (r - 1) * y ≤ L → (y : ℝ) * HH h m ≤ A →
      ∀ {c : Fin n → ℝ}, Centred m c →
      let S : ℝ := transition r m d K F δ₀
      let W := weight n d m K
      let a := Locate.dir d (ind F)
      let e₁ := C₁ * S * (C₂ * (S * HH h m) + √((1 / (m : ℝ) + 1 / (n - m : ℕ)) * S))
      let e₂ := √(2 * C₃ * (y + S) / ((1 + y / S) ^ N * W))
      |avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * lin c (chain m d σ K)) -
        Locate.knorm d (ind F) * (∑ x, c x * a x) / W| ≤ (e₁ + e₂) * √(normSq c) := by
  obtain ⟨δi, C₁, C₂, δi0, C10, C20, insideBound⟩ := original_in_window hr hA
  obtain ⟨δo, C₃, δo0, C30, outsideBound⟩ := outer_window_estimate hr hA N
  refine ⟨min δi δo, C₁, C₂, C₃, lt_min δi0 δo0, C10, C20, C30, ?_⟩
  intro δ₀ δ0 hδ
  obtain ⟨ηi, ηi0, insideWindow⟩ := insideBound δ₀ δ0 (hδ.trans (min_le_left _ _))
  obtain ⟨ηo, ηo0, outsideWindow⟩ := outsideBound δ₀ δ0 (hδ.trans (min_le_right _ _))
  let ηA := 1 / (32 * (r : ℝ) * A)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have A0 : 0 < A := by linarith
  refine ⟨min ηi (min ηo ηA), lt_min ηi0 (lt_min ηo0 (by dsimp [ηA]; positivity)), ?_⟩
  intro n m d K t u L y h η F cut hη hm hN hL hy hyb hyA c hc
  let B : ℕ := (r - 1) * L
  let W := weight n d m K
  let g (a : ℕ) (σ : Equiv.Perm (Fin n)) := lin c (chain m d σ a)
  let term (a : ℕ) := weight n d m a * avg n m (fun σ =>
    (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * g a σ)
  let outer := (range (d + 1)).filter (fun a => a + B ≤ K ∨ K + L < a)
  let wide := (range (d + 1)).filter (fun a => a + L ≤ K ∨ K + L < a)
  let S : ℝ := transition r m d K F δ₀
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have W0 : 0 < W := cut.W0
  have hc0 : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have hηi := hη.trans (min_le_left _ _)
  have hηo := (hη.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ηsmall : 32 * (r : ℝ) * A * η ≤ 1 := by
    have ee : η ≤ ηA := (hη.trans (min_le_right _ _)).trans (min_le_right _ _)
    simpa only [mul_comm η] using (le_div_iff₀ (by positivity : 0 < 32 * (r : ℝ) * A)).mp ee
  have LB : L ≤ B := by
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have ⟨_, dB, KB, _⟩ := cut.log_near hA ηsmall hL
  have pair := direction_chain_pairing (m := m) cut.hdm (ind F) c hc (fun a => if a ≤ K then 1 else 0)
  change _ = ∑ a ∈ range (d + 1), term a at pair
  have split := clipped_rank_pairing (m := m) (r := r) F g KB (show K + L ≤ d by omega)
  change (∑ a ∈ range (d + 1), term a) = _ + ∑ a ∈ outer, term a at split
  have out := outsideWindow cut hηo hy hyb hyA g hc0 (fun a => chain_score_variance hm hN hc a)
  have sub : outer ⊆ wide := by
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨ha, ?_⟩
    rcases h with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  have absTerm (a : ℕ) : |term a| = weight n d m a * |avg n m (fun σ =>
      (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * g a σ)| := by
    dsimp only [term]
    rw [abs_mul, abs_of_nonneg (weight_nonneg _ _ _ _)]
  have extend := sum_le_sum_of_subset_of_nonneg sub (f := fun a => |term a|)
    (fun a _ _ => abs_nonneg (term a))
  have out' : |∑ a ∈ outer, term a| ≤
      √((2 * C₃ * (y + S) * W / (1 + y / S) ^ N) * normSq c) := by
    have h := (abs_sum_le_sum_abs _ _).trans extend
    simp_rw [absTerm] at h
    exact h.trans out
  have divOut : |(∑ a ∈ outer, term a) / W| ≤
      √(2 * C₃ * (y + S) / ((1 + y / S) ^ N * W)) * √(normSq c) := by
    rw [abs_div, abs_of_pos W0]
    apply (div_le_iff₀ W0).mpr
    refine out'.trans_eq ?_
    have v : 0 ≤ 2 * C₃ * ((y : ℝ) + S) / ((1 + y / S) ^ N * W) := by positivity
    have base : 0 < 1 + (y : ℝ) / S := by positivity
    have eq : 2 * C₃ * (y + S) * W / (1 + y / S) ^ N =
        (2 * C₃ * (y + S) / ((1 + y / S) ^ N * W)) * W ^ 2 := by
      field_simp
    rw [eq, Real.sqrt_mul (mul_nonneg v (sq_nonneg _)), Real.sqrt_mul v, Real.sqrt_sq W0.le]
    ring
  have inp := insideWindow cut hηi hm hN hL hc
  dsimp only at inp
  dsimp only
  rw [pair, split, add_div, sum_div]
  simp_rw [mul_div_right_comm]
  let inner := ∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), (weight n d m (rank K j) / W) * avg n m (fun σ =>
    (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * g (rank K j) σ)
  let T := avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * g K σ)
  change |T - (inner + (∑ a ∈ outer, term a) / W)| ≤ _
  rw [sub_add_eq_sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_sub_comm T inner]
  exact (add_le_add inp divOut).trans_eq (by dsimp only [S, W]; ring)

end Last
