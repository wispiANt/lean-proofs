module

public import BoundProof.Bounded45.WindowWeights

@[expose] public section

/-! A common clipped grid for the retained ranks of Proposition 6.1. -/

namespace Bounded45

open Finset First45
open scoped BigOperators

/-- Take a uniform grid with mesh at most `r * e / 2`. The window length is
at most `r * (J + 2 * B)`, so its grid dimension is bounded independently
of the arity, even when either endpoint is clipped. -/
theorem weights_of_bounded_window {γ H e M : ℝ} (hγ : 0 < γ)
    (he : 0 < e) (hM : 0 ≤ M) (J B : ℕ) (hB : H / γ ≤ B) :
    ∃ r₀ : ℕ, ∀ {r t n N d : ℕ} {D G : Finset (Finset ℕ)}, r₀ ≤ r → 0 < r →
      N + t = n → Fam r t n d D → G ⊆ D → G.Nonempty →
      (∀ X ∈ G, ∃ j ≤ J, r * j ≤ N ∧ GoodG γ r n N (N - r * j) H X) →
      (∀ X ∈ G, ((X \ range (N - r * (J + B))).card : ℝ) ≤ M) →
      ∃ w : ℕ → ℝ, Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
        (∀ x < N - r * (J + B), w x = 0) ∧
        ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range n, w x) - t) / r + e := by
  obtain ⟨S, hS⟩ := exists_nat_gt (max 1 (2 / e))
  have hS₁ : 1 < (S : ℝ) := (le_max_left _ _).trans_lt hS
  have hS₀ : 0 < S := by exact_mod_cast (zero_lt_one.trans hS₁)
  have hSe : 2 < (S : ℝ) * e := (div_lt_iff₀ he).1 ((le_max_right _ _).trans_lt hS)
  let C := (2 * S) * (J + 2 * B) + 2
  obtain ⟨R, hR⟩ := exists_nat_gt (4 * ((C : ℝ) + 1) * (M + B + J) / e)
  refine ⟨max S R, ?_⟩
  intro r t n N d D G hr₀ hr hn hF hG hne hclass hcount
  let lo := N - r * (J + B)
  let hi := min n (N + r * B)
  let s := r / S
  have hSr := (le_max_left _ _).trans hr₀
  have hs : 0 < s := Nat.div_pos hSr hS₀
  have hhi : hi ≤ n := min_le_left _ _
  have hN : N ≤ hi := le_min (by omega) (Nat.le_add_right _ _)
  have hlo : lo ≤ hi := (Nat.sub_le _ _).trans hN
  have hSr' : S * s ≤ r := Nat.mul_div_le _ _
  have hsr : r ≤ (2 * S) * s := by
    have hmod := Nat.mod_lt r hS₀
    have hdiv := Nat.mod_add_div r S
    have hSs : S ≤ S * s := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left S hs
    rw [Nat.mul_assoc, two_mul]
    change r % S + S * s = r at hdiv
    omega
  have hlen : hi - lo ≤ r * (J + 2 * B) := by
    have h₁ : hi ≤ N + r * B := min_le_right _ _
    have h₂ : N ≤ lo + r * (J + B) := by dsimp [lo]; omega
    rw [show J + 2 * B = J + B + B by omega, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_add] at h₂
    omega
  have hgrid : (hi - lo) / s + 2 ≤ C := by
    have hv := hlen.trans (Nat.mul_le_mul_right (J + 2 * B) hsr)
    rw [mul_right_comm (2 * S) s] at hv
    rw [mul_comm ((2 * S) * (J + 2 * B)) s] at hv
    exact Nat.add_le_add_right (Nat.div_le_of_le_mul hv) 2
  have hse : (s : ℝ) ≤ (r : ℝ) * e / 2 := by
    have hSrR : (S : ℝ) * s ≤ r := by exact_mod_cast hSr'
    have hSpos : (0 : ℝ) < S := by exact_mod_cast hS₀
    have h₁ : (s : ℝ) ≤ r / (S : ℝ) := (le_div_iff₀ hSpos).2 (by linarith)
    have h₂ : (1 : ℝ) / S ≤ e / 2 := by
      rw [div_le_div_iff₀ hSpos (by norm_num)]
      linarith
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r), mul_one_div (r : ℝ) (S : ℝ)]
  have hsize : 2 * ((((hi - lo) / s + 2 : ℕ) : ℝ) + 1) * (M + (B + J : ℝ)) <
      (r : ℝ) * e / 2 := by
    have hRr : (R : ℝ) ≤ r := by exact_mod_cast (le_max_right S R).trans hr₀
    have hlim := (div_lt_iff₀ he).1 (hR.trans_le hRr)
    have hgridR : (((hi - lo) / s + 2 : ℕ) : ℝ) ≤ C := by exact_mod_cast hgrid
    have hpos : 0 ≤ M + (B + J : ℝ) := by positivity
    calc
      _ ≤ 2 * ((C : ℝ) + 1) * (M + (B + J : ℝ)) := by gcongr
      _ < _ := by linarith
  have hout (h : ℕ) (hhn : h ≤ n) (hout : h < lo ∨ hi < h) (X : Finset ℕ) (hX : X ∈ G) :
      0 < U r N X h := by
    apply error_pos_outside hγ hr hhn (hclass X hX)
    rcases hout with hh | hh
    · left
      have hhN : h + r * (J + B) < N := by dsimp [lo] at hh; omega
      have hhR : (h : ℝ) + r * (J + B) < N := by exact_mod_cast hhN
      nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg r)]
    · right
      have hhN : N + r * B < h := by dsimp [hi] at hh; omega
      have hhR : (N : ℝ) + r * B < h := by exact_mod_cast hhN
      nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg r)]
  have hclose (h : ℕ) (hlo' : lo ≤ h) (hhi' : h ≤ hi) :
      |(N : ℝ) - h| ≤ r * (B + J : ℝ) := by
    have hlow : N ≤ h + r * (J + B) := by dsimp [lo] at hlo'; omega
    have hhigh : h ≤ N + r * B := hhi'.trans (min_le_right _ _)
    have hlowR : (N : ℝ) ≤ h + r * (J + B) := by exact_mod_cast hlow
    have hhighR : (h : ℝ) ≤ N + r * B := by exact_mod_cast hhigh
    have hrJ : (0 : ℝ) ≤ r * J := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine clippedWindowWeights hF hr hn hG hne hlo hhi hs hout hclose hcount hse ?_
  simpa only [add_assoc] using hsize

end Bounded45
