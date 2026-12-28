module

public import FixedProof.LargeT.Fiber

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m v j : ℕ} {ρ a b w : ℝ}

theorem Par.room2 (P : Par r c n t d ρ a b w) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ c / 4) (hv : (v:ℝ) ≤ w + 2 * ε * t) :
    (v:ℝ) ≤ n ∧ c / 2 * n ≤ n - v ∧ (n:ℝ) + 1 ≤ 2 / c * (n - v + 1) := by
  have hc := P.c0; have h1 := P.nw; have h2 := P.tn; have h3 := P.c1
  have hn : (0:ℝ) ≤ n := by positivity
  have h4 : ε * t ≤ c / 4 * n := by gcongr
  have h5 : c / 2 * n ≤ n - v := by linarith
  have h6 : 0 ≤ c / 2 * n := by positivity
  refine ⟨by linarith, h5, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

theorem ceil_mul {ε : ℝ} (hε : 0 < ε) {t : ℕ} (h : ⌈1 / ε⌉₊ ≤ t) : 1 ≤ ε * t := by
  have e1 := Nat.le_ceil (1 / ε)
  have e2 : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ t := by exact_mod_cast h
  have : 1 / ε ≤ t := e1.trans e2
  rwa [div_le_iff₀ hε, mul_comm] at this

theorem low_small (r : ℕ) {c ε₁ ε : ℝ} (hc : 0 < c) (hε₁ : 0 < ε₁) (hε : 0 < ε) (hε1 : ε ≤ c / 4)
    (hε2 : 10 * r * ε ≤ ε₁) : ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t →
    ∀ m : ℕ, |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (Om r n t d : ℝ) ≤ 2 * ∏ i, ((D i).card : ℝ) → ∀ i,
    (((Cn n d).filter fun A => (sz m A : ℝ) < a * w - ε₁ * t).card : ℝ) ≤ ε / t * (D i).card := by
  by_cases hrc : 3 ≤ r ∧ c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd ⟨P.r3, P.c1⟩ hrc⟩
  obtain ⟨hr3, hc1⟩ := hrc
  have hr : (3:ℝ) ≤ r := by exact_mod_cast hr3
  obtain ⟨T₁, h1⟩ := loc r hc hε (by linarith)
  obtain ⟨C, hC, h2⟩ := count_tilt r hc
  obtain ⟨T₂, h3⟩ := Om_pos r hc
  obtain ⟨K, hK⟩ : ∃ K, K = C * √(2 / c) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨T₃, h4⟩ := small_part r hc (show 0 < c / 2 * (r * ε₁ / 2) by positivity) (show 0 < ε / 2 by positivity)
    (K * (2 * K) ^ (r - 1))
  refine ⟨T₁ + T₂ + T₃ + ⌈1 / ε⌉₊ + 2, fun n t d ρ a b w P ht m hm D hD hO i => ?_⟩
  have O0 := h3 n t d ρ a b w P (by omega)
  obtain ⟨-, hB, -⟩ := h1 n t d ρ a b w P (by omega) D hD hO
  have h4 := h4 n t d ρ a b w P (by omega)
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have ht2 : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have hεt : 1 ≤ ε * t := ceil_mul hε (by omega)
  obtain ⟨g1, g2⟩ := abs_le.mp hm
  obtain ⟨r1, r2, r3⟩ := P.room2 hε hε1 (v := m + 1) (by linarith)
  have hmn : m + 1 ≤ n := by exact_mod_cast r1
  have hu := P.unit_pos
  have l0 := P.l0
  have raw := P.raw
  push_cast at g1 g2 r1 r2 r3
  -- the rows are not large
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * (unit n t d ρ b * (K * Real.exp (Real.log ρ * ((5 * r + 2) * ε * t)))) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  have hNY : ∀ l, ((D l).card : ℝ) ≤ Y := fun l => by
    classical
    have e1 : ((D l).card : ℝ) = ((D l).filter fun A => 5 * ε * t < |(sz (m+1) A : ℝ) - a * w|).card +
        ((D l).filter fun A => ¬ 5 * ε * t < |(sz (m+1) A : ℝ) - a * w|).card := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    have e2 := hB l (m+1) hm
    have e3 : ε / t * ((D l).card : ℝ) ≤ 1 / 2 * (D l).card := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ ht0]; linarith
    have e4 := h2 n t d ρ a b w P (m+1) hmn (2 / c) (by push_cast; exact r3)
      ((D l).filter fun A => ¬ 5 * ε * t < |(sz (m+1) A : ℝ) - a * w|)
      (fun A hA => hD.1 l (mem_filter.mp hA).1) ((5 * r + 2) * ε * t) fun A hA => by
        have h5 := (mem_filter.mp hA).2
        push Not at h5
        have h6 := (abs_le.mp h5).2
        have h7 : (r:ℝ) * sz (m+1) A ≤ r * (a * w + 5 * ε * t) := by gcongr; linarith
        push_cast; linarith
    rw [hY, hK]; linarith
  -- the low sets
  have hL := h2 n t d ρ a b w P m (by omega) (2 / c) (by
      have : 0 < 2 / c := by positivity
      nlinarith)
    ((Cn n d).filter fun A => (sz m A : ℝ) < a * w - ε₁ * t) (filter_subset _ _) (-(r * ε₁ * t) + 3 * ε * t)
    fun A hA => by
      have h5 := (mem_filter.mp hA).2
      have h7 : (r:ℝ) * sz m A ≤ r * (a * w - ε₁ * t) := by gcongr
      linarith
  rw [← hK] at hL
  set L := (((Cn n d).filter fun A => (sz m A : ℝ) < a * w - ε₁ * t).card : ℝ) with hLd
  have hpos : 0 < ∏ l, ((D l).card : ℝ) := by linarith
  rw [← mul_prod_erase univ _ (mem_univ i)] at hpos hO
  have hQ : 0 < ∏ l ∈ univ.erase i, ((D l).card : ℝ) :=
    pos_of_mul_pos_right hpos (by positivity)
  have hQY : ∏ l ∈ univ.erase i, ((D l).card : ℝ) ≤ Y ^ (r - 1) := by
    refine (prod_le_prod₀ (fun l _ => by positivity) fun l _ => hNY l).trans (le_of_eq ?_)
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  refine le_of_mul_le_mul_right ?_ hQ
  have key : L * Y ^ (r - 1) ≤ ε / 2 / t * Om r n t d := by
    refine le_trans ?_ h4
    calc L * Y ^ (r-1) ≤ (unit n t d ρ b * (K * Real.exp (Real.log ρ * (-(r * ε₁ * t) + 3 * ε * t)))) * Y ^ (r - 1) := by
          gcongr
      _ = unit n t d ρ b ^ (r - 1 + 1) * (K * (2 * K) ^ (r - 1) *
          (Real.exp (Real.log ρ * (-(r * ε₁ * t) + 3 * ε * t)) *
            Real.exp (((r - 1 : ℕ) : ℝ) * (Real.log ρ * ((5 * r + 2) * ε * t))))) := by
          rw [hY, Real.exp_nat_mul]; ring
      _ ≤ _ := by
          rw [Nat.sub_add_cancel (by omega), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
          rw [Nat.cast_sub (by omega)]; push_cast
          have h5 : -(r * ε₁ * t) + 3 * ε * t + (r - 1) * ((5 * r + 2) * ε * t) ≤ -(r * ε₁ / 2 * t) := by
            have h6 : (3 + (r - 1) * (5 * r + 2)) * ε ≤ r * ε₁ / 2 := by
              have : r * (10 * r * ε) ≤ r * ε₁ := by gcongr
              nlinarith
            have := mul_le_mul_of_nonneg_right h6 ht0.le
            linarith
          have h7 := P.lc
          have h8 := mul_le_mul_of_nonneg_left h5 l0.le
          have h9 : c / 2 * (r * ε₁ / 2 * t) ≤ Real.log ρ * (r * ε₁ / 2 * t) :=
            mul_le_mul_of_nonneg_right h7 (by positivity)
          linarith
  calc L * ∏ l ∈ univ.erase i, ((D l).card : ℝ) ≤ L * Y ^ (r - 1) := by gcongr
    _ ≤ ε / 2 / t * Om r n t d := key
    _ ≤ ε / 2 / t * (2 * ((D i).card * ∏ l ∈ univ.erase i, ((D l).card : ℝ))) := by gcongr
    _ = _ := by ring

end LargeT
