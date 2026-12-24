module

public import OddHulls.C.Claw

/-! `n = 4`, two-sided paths: a hub of two units and one group. `E₁`, `E₂` bound two segments of lengths 1, 1 and 2, 1. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang rad)
open EvenHulls (det dot)
variable {k : ℕ} {A B : ℝ}

theorem wt_cos (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) (y : ℤ) : wt A B y * |cos (y * (ang k / 2))| ≤ B := by
  unfold wt; split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (abs_cos_odd hk (Int.odd_iff.2 h)) hA).trans hAB
  · exact mul_le_of_le_one_right hB (abs_cos_le_one _)

theorem row_zero (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) {a : ℝ} (ha : 0 ≤ a) (d : ℤ) : RowLe k A B 0 a d (a * B) := fun y => by
  have := mul_le_mul_of_nonneg_left (wt_cos hk hA hB hAB (y + 2 * d)) ha
  rw [show wt A B (y + 2 * d) = wt A B y from wt_congr (by omega),
    show ((y + 2 * d : ℤ) : ℝ) * (ang k / 2) = d * ang k + y * (ang k / 2) by push_cast; ring] at this
  linarith

theorem path_four [NeZero k] (hk : 5 ≤ k) (ho : Odd k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) {E₁ E₂ X : ℝ} {p : ℤ} {one : Prop}
    (h1 : one) (S : Star k 0 (wnorm k A B) (AddSubgroup.zmultiples 1) 2 0 (ray k 0 p) one X)
    (R₁ : ∀ d, RowLe k A B 1 1 d E₁) (R₂ : ∀ d, RowLe k A B 2 1 d E₂) : X ≤ max (2 * E₁ + 2 * B) (E₂ + 3 * B) := by
  obtain ⟨W, z, i, j, a, b, S⟩ := data_of_star S
  obtain rfl := S.one h1
  have hN := gauge_wnorm (A := A) (B := B) hk
  have unit : ∀ {p : ℤ} {i j : Fin k}, Data k 0 (wnorm k A B) (AddSubgroup.zmultiples 1) 2 0 (ray k 0 p) one X W z i j 1 0 → X ≤ 2 * E₁ + 2 * B := by
    intro p i j S
    obtain ⟨l, hl⟩ := S.exact hk ho hA hB hAB (ρ := 1) le_rfl (by norm_num)
    have := hl E₁ E₁ (1 * B) (fun y => by have := (R₁ (l - i.val)).turn y; push_cast at this ⊢; linarith) (R₁ _) (row_zero hk hA hB hAB zero_le_one _)
    push_cast at this; linarith
  obtain ⟨n, rfl⟩ := Check.nat_of_mem S.mem.2.1 S.a0
  have hn : n ≤ 2 := by have := S.le_sum; rw [add_zero] at this; exact_mod_cast this
  interval_cases n
  · -- without a group the vector may as well lie on a line of the hub
    refine le_max_of_le_left ?_
    obtain ⟨i₀, h0⟩ : ∃ i₀, 1 ≤ W i₀ := by
      by_contra! hc
      have : ∀ l, W l = 0 := fun l => by
        obtain ⟨n, hn⟩ := Check.nat_of_mem (S.mem.1 l) (S.nonneg l)
        have := hc l; rw [hn] at this ⊢; have : n < 1 := by exact_mod_cast this
        exact_mod_cast Nat.lt_one_iff.1 this
      have hs := S.sum; simp [this] at hs
    have c0 : ∀ q r : ℤ, corr (wnorm k A B) 0 (ray k 0 q) (ray k 0 r) = B := fun q r => by
      simp [corr, det, Gauge.neg hN, wnorm_ray hk hA hB hAB]
    have c1 : corr (wnorm k A B) 1 (ray k 0 i₀.val) (ray k 0 i₀.val) = B := by
      have : ray k 0 i₀.val + ray k 0 i₀.val = (2 : ℝ) • ray k 0 i₀.val := (two_smul ℝ _).symm
      rw [corr, one_smul, det_self, abs_zero, sub_self, Gauge.zero hN, this, hN.2, wnorm_ray hk hA hB hAB, max_eq_left (by positivity)]
      norm_num; ring
    refine unit (p := i₀.val) (i := i₀) (j := i₀) ⟨⟨S.mem.1, AddSubgroup.mem_zmultiples 1, S.mem.2.2⟩, S.abs, S.sum, zero_le_one, le_rfl, fun _ => rfl, h0,
      S.nonneg _, fun _ => by linarith, S.le.trans (le_of_eq ?_)⟩
    rw [c1, c0, Nat.cast_zero, c0, c0]
  · exact le_max_of_le_left (unit (by simpa using S))
  · refine le_max_of_le_right ?_
    obtain ⟨l, hl⟩ := S.exact hk ho hA hB hAB (ρ := 0) zero_le_one (by norm_num)
    have := hl (2 * B) E₂ (1 * B) (fun y => ?_) (by exact_mod_cast R₂ _) (row_zero hk hA hB hAB zero_le_one _)
    · push_cast at this; linarith
    · have := row_zero hk hA hB hAB (a := 2) zero_le_two i.val y
      push_cast at this ⊢; linarith

/-- Rows for a norm of at most `β` times the length: two numbers `S = |sin|`, `C = |cos|` and the longer diagonal `L`. -/
theorem row_len (hBA : B ≤ A) (hA : 0 ≤ A) {a b E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ S C L : ℝ, 0 ≤ L → S ^ 2 + C ^ 2 = 1 → L ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b * C → a * b * S + A * L ≤ E) (d : ℤ) :
    RowLe k A B a b d E := fun y => by
  set φ := (y : ℝ) * (ang k / 2); set θ := (d : ℝ) * ang k
  have hL : 0 ≤ a * |cos φ| + b * |cos (θ + φ)| := by positivity
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hL)) (h |sin θ| |cos θ| _ hL (by rw [sq_abs, sq_abs]; exact sin_sq_add_cos_sq θ) ?_)
  · unfold wt; split_ifs <;> linarith
  · have e : |cos φ| * |cos (θ + φ)| ≤ |cos θ| + |sin φ| * |sin (θ + φ)| := by
      have : cos φ * cos (θ + φ) = cos θ - sin φ * sin (θ + φ) := by
        rw [show cos θ = cos (θ + φ - φ) by congr 1; ring, cos_sub]; ring
      rw [← abs_mul, ← abs_mul, this]; exact abs_sub _ _
    have h1 := sin_sq_add_cos_sq φ; have h2 := sin_sq_add_cos_sq (θ + φ)
    rw [← sq_abs (sin φ), ← sq_abs (cos φ)] at h1; rw [← sq_abs (sin (θ + φ)), ← sq_abs (cos (θ + φ))] at h2
    have h3 := mul_le_mul_of_nonneg_left e (mul_nonneg ha hb)
    nlinarith only [h1, h2, h3, sq_nonneg (a * |sin φ| - b * |sin (θ + φ)|)]

/-- `S + γ C` for a point of the unit circle. -/
theorem circle_le {S C γ E : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hE : 0 ≤ E) (hγ : 1 + γ ^ 2 ≤ E ^ 2) : S + γ * C ≤ E :=
  abs_le_of_sq_le_sq' (by nlinarith only [h, hγ, sq_nonneg (γ * S - C)]) hE |>.2

/-- Two unit segments. -/
theorem pair_one {S C L β E : ℝ} (hβ : 0 ≤ β) (h : S ^ 2 + C ^ 2 = 1) (hL : L ^ 2 ≤ 2 + 2 * C)
    (hE : 0 ≤ E - β * (4999824 / 3464000)) (hE' : 1 + (2 * β / (3464 / 1000)) ^ 2 ≤ (E - β * (4999824 / 3464000)) ^ 2) : S + β * L ≤ E := by
  have h1 := circle_le h hE hE'
  have h2 : L ≤ (4999824 / 1000000 + 2 * C) / (3464 / 1000) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [hL, sq_nonneg (L - 1732 / 1000)]
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

end OddHulls.C
