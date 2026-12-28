module

public import FixedProof.CutoffErrorScale
public import FixedProof.OriginalCutoffCovariance
public import FixedProof.ShortWindow

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1500000 in
/-- The original square-root cutoff has an arbitrarily small normalized
covariance error per transition width, at cuts with the atom lower bound. -/
theorem original_cutoff_covariance_small {r : ℕ} (hr : 3 ≤ r) {a : ℝ}
    (ha : 0 < a) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε → ∃ η₀ > 0,
      ∀ {n m d K t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ →
      h * √(m : ℝ) ≤ 1 →
      a / √(m : ℝ) ≤ weight n d m K →
      ∀ {c : Fin n → ℝ}, Centred m c →
      let L := ⌊√(m : ℝ)⌋₊
      let S : ℝ := transition r m d K F δ₀
      |avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * lin c (chain m d σ K)) -
        Locate.knorm d (ind F) * (∑ x, c x * Locate.dir d (ind F) x) / weight n d m K| ≤
      ε * S * √(normSq c) := by
  let b : ℝ := ((r - 1 : ℕ) : ℝ)
  have b2 : 2 ≤ b := by dsimp [b]; exact_mod_cast (show 2 ≤ r - 1 by omega)
  have b0 : 0 < b := by linarith
  obtain ⟨δ₁, C₁, C₂, C₃, δ1, C10, C20, C30, H⟩ :=
    original_cutoff_covariance hr (A := 2 * b) (by linarith) 4
  let E := C₁ * (C₂ + 2) + √(2 * C₃ * (4 * b) ^ 3 / a)
  have E0 : 0 < E := by dsimp [E]; positivity
  refine ⟨δ₁, δ1, ?_⟩
  intro δ₀ δ0 hδ ε hε
  let κ := min 1 (ε / E)
  have κ0 : 0 < κ := lt_min one_pos (by positivity)
  have κ1 : κ ≤ 1 := min_le_left _ _
  obtain ⟨η₁, η1, bound⟩ := H δ₀ δ0 hδ
  obtain ⟨η₂, η2, trans⟩ := Cut.trans_spec hr δ0 κ0 κ1
  let η₃ := 1 / (4 * b)
  have η3 : 0 < η₃ := by dsimp [η₃]; positivity
  refine ⟨min η₁ (min η₂ η₃), lt_min η1 (lt_min η2 η3), ?_⟩
  intro n m d K t u h η F cut hη hP haW c hc
  let P := √(m : ℝ)
  let L := ⌊P⌋₊
  let S : ℝ := transition r m d K F δ₀
  let W := weight n d m K
  have P0 : 0 < P := cut.P0
  have Sspec := trans cut ((hη.trans (min_le_right _ _)).trans (min_le_left _ _))
  have S1 : 1 ≤ S := by dsimp [S]; exact_mod_cast Sspec.1
  have S0 : 0 < S := by linarith
  have scale : S * HH h m ≤ κ := Sspec.2.2.1
  have width : S / P ≤ κ := by
    rw [div_eq_mul_one_div]
    unfold HH at scale
    change S * (h + 1 / P) ≤ κ at scale
    have h0 := mul_nonneg S0.le cut.hh.le
    rw [mul_add] at scale
    linarith only [scale, h0]
  have big : 4 * b ≤ P := by
    have hinv := cut.P_inv_le.trans
      ((hη.trans (min_le_right _ _)).trans (min_le_right _ _))
    change 1 / P ≤ 1 / (4 * b) at hinv
    exact (one_div_le_one_div P0 (by positivity)).mp hinv
  obtain ⟨y, _, _, _, low, ywidth⟩ :=
    short_window (m := m) (D := 0) (S := 0) hr cut.hh.le hP big (by simp [P0.le])
  have yP : ((r - 1) * y : ℕ) ≤ L := by
    apply (Nat.le_floor_iff P0.le).mpr
    have e : ((r - 1) * y : ℕ) * (1 / P) ≤ 1 :=
      (mul_le_mul_of_nonneg_left cut.P_le_HH (Nat.cast_nonneg _)).trans ywidth
    rw [mul_one_div, div_le_one P0] at e
    exact e
  have yB : y ≤ (r - 1) * y := by
    simpa using Nat.mul_le_mul_right y (show 1 ≤ r - 1 by omega)
  have ysmall : (y : ℝ) * HH h m ≤ 2 * b := by
    refine le_trans (le_trans ?_ ywidth) (by linarith)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast yB) cut.HH0.le
  have long : ((r - 1) * L : ℕ) * HH h m ≤ 2 * b := by
    rw [Nat.cast_mul]
    change b * (L : ℝ) * HH h m ≤ _
    have ll : (L : ℝ) ≤ P := Nat.floor_le P0.le
    have q : P * HH h m ≤ 2 := by
      change P * (h + 1 / P) ≤ 2
      rw [mul_add, mul_one_div, div_self P0.ne', mul_comm P h]
      linarith only [hP]
    calc
      _ ≤ b * P * HH h m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ll b0.le) cut.HH0.le
      _ = b * (P * HH h m) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left q b0.le]
  obtain ⟨hm, hN, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have Nratio : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    have eq := Nat.cast_sub (R := ℝ) cut.mn
    have half := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - η by
      linarith only [cut.η1]) cut.m0'.le
    rw [eq]
    linarith only [cut.hN, half]
  have inverse : 1 / (m : ℝ) + 1 / (n - m : ℕ) ≤ 3 / P ^ 2 := by
    have N0 : (0 : ℝ) < ↑(n - m) := by exact_mod_cast (by omega : 0 < n - m)
    have invert : 1 / (n - m : ℕ) ≤ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ N0 cut.m0', one_mul]
      exact Nratio
    rw [Real.sq_sqrt cut.m0'.le]
    linarith only [invert, show (3 : ℝ) / m = 1 / m + 2 / m by ring]
  have inner := in_window_error_scale P0 S1 C20.le κ0.le (by positivity : 0 ≤ 1 / (m : ℝ))
    (by positivity : (0 : ℝ) ≤ 1 / (n - m : ℕ)) inverse scale width
  have outer := outer_window_error_scale P0 S0 (show 0 < 4 * b by positivity) ha C30.le
    low haW
  have cov := bound cut (hη.trans (min_le_left _ _)) hm hN long (yB.trans yP) yP ysmall hc
  dsimp only at cov ⊢
  refine cov.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  change C₁ * S * (C₂ * (S * HH h m) + √((1 / (m : ℝ) + 1 / (n - m : ℕ)) * S)) +
    √(2 * C₃ * (y + S) / ((1 + y / S) ^ 4 * W)) ≤ ε * S
  have outer' := outer.trans (mul_le_mul_of_nonneg_left width (by positivity))
  have inner' := mul_le_mul_of_nonneg_left inner (show 0 ≤ C₁ * S by positivity)
  have threshold : E * κ ≤ ε := by
    have e : κ ≤ ε / E := min_le_right _ _
    simpa only [mul_comm E κ] using (le_div_iff₀ E0).mp e
  calc
    _ ≤ (C₁ * S) * ((C₂ + 2) * κ) + (√(2 * C₃ * (4 * b) ^ 3 / a) * S) * κ :=
      add_le_add inner' outer'
    _ = (E * κ) * S := by dsimp [E]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right threshold S0.le

end Last
