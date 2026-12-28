module

public import FixedProof.Locate.Tilt3

@[expose] public section

/-!
# Row means in a tilted design: the three forms used
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ} [NeZero r]

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

section
variable (W : Wt n h g f w A z) (L : Layout r n d h g) {p₀ b : ℝ} (hp : 0 < p₀) (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀)
  (hpb : 384 * (A * z ^ 2) ≤ p₀) (bb : b ^ 2 = A * z ^ 2) (b0 : 0 ≤ b)
include W hp lo hi hpb bb b0

lemma row_err {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    |𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ - (𝔼 σ, tw L.hol L.rep f w σ) * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X))| ≤
      (𝔼 σ, tw L.hol L.rep f w σ) * (250 * (b ^ 2 / p₀)) := by
  have := W.rmean_tilt L hp lo hi hpb g0 g1
  rwa [show 250 * (A / p₀) * z ^ 2 = 250 * (b ^ 2 / p₀) by rw [bb]; ring] at this

lemma row_lin_low {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    -(E d G / 2 + 9 / (2 * p₀ ^ 2) * b ^ 2) ≤ 𝔼 i : Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) := by
  have e0 : 0 ≤ E d G := E_nonneg fun X _ => g0 X
  have h3 : ∀ i : Fin r, -(E d G / 2 + 9 / (2 * p₀ ^ 2) * b ^ 2) ≤ E d (fun X => G X * Last.lin (vrow L f w i) X) := fun i => by
    have := (abs_le.1 (W.lin_term L bb b0 hp lo hi i g0 g1)).1
    have s2 : √(E d G) ^ 2 = E d G := Real.sq_sqrt e0
    have : 3 * b / p₀ * √(E d G) ≤ E d G / 2 + 9 / (2 * p₀ ^ 2) * b ^ 2 := by
      have e1 : 9 / (2 * p₀ ^ 2) * b ^ 2 = (3 * b / p₀) ^ 2 / 2 := by field_simp; ring
      rw [e1]
      nlinarith [sq_nonneg (√(E d G) - 3 * b / p₀), s2]
    linarith
  have := ex_mono (Ω := Fin r) h3; rwa [Fintype.expect_const] at this

lemma row_lin_up {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    𝔼 i : Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) ≤ E d G + 9 / (4 * p₀ ^ 2) * b ^ 2 := by
  have e0 : 0 ≤ E d G := E_nonneg fun X _ => g0 X
  have h3 : ∀ i : Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) ≤ E d G + 9 / (4 * p₀ ^ 2) * b ^ 2 := fun i => by
    have := (abs_le.1 (W.lin_term L bb b0 hp lo hi i g0 g1)).2
    have s2 : √(E d G) ^ 2 = E d G := Real.sq_sqrt e0
    have : 3 * b / p₀ * √(E d G) ≤ E d G + 9 / (4 * p₀ ^ 2) * b ^ 2 := by
      have e1 : 9 / (4 * p₀ ^ 2) * b ^ 2 = (3 * b / (2 * p₀)) ^ 2 := by field_simp; ring
      have e2 : 3 * b / p₀ = 2 * (3 * b / (2 * p₀)) := by field_simp
      rw [e1, e2]
      nlinarith [sq_nonneg (√(E d G) - 3 * b / (2 * p₀)), s2]
    linarith
  have := ex_mono (Ω := Fin r) h3; rwa [Fintype.expect_const] at this

/-- lower bound with the linear term -/
lemma rmean_low {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    (𝔼 σ, tw L.hol L.rep f w σ) * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X) - 250 * (b ^ 2 / p₀)) ≤
      𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ := by
  have := (abs_le.1 (W.row_err L hp lo hi hpb bb b0 g0 g1)).1
  rw [mul_sub]; linarith

/-- lower bound without the linear term -/
lemma rmean_half {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    (𝔼 σ, tw L.hol L.rep f w σ) * (E d G / 2 - (9 / (2 * p₀ ^ 2) + 250 / p₀) * b ^ 2) ≤ 𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ := by
  have h1 := W.rmean_low L hp lo hi hpb bb b0 g0 g1
  have h2 := W.row_lin_low L hp lo hi hpb bb b0 g0 g1
  have Z0 : 0 ≤ 𝔼 σ, tw L.hol L.rep f w σ := ex_nonneg (tw_nonneg W.f0 W.w0)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ Z0) h1
  have : 250 * (b ^ 2 / p₀) = 250 / p₀ * b ^ 2 := by ring
  linarith

/-- upper bound without the linear term -/
lemma rmean_up {G : Finset (Fin n) → ℝ} (g0 : ∀ X, 0 ≤ G X) (g1 : ∀ X, G X ≤ 1) :
    𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ ≤ (𝔼 σ, tw L.hol L.rep f w σ) * (2 * E d G + (9 / (4 * p₀ ^ 2) + 250 / p₀) * b ^ 2) := by
  have h1 := (abs_le.1 (W.row_err L hp lo hi hpb bb b0 g0 g1)).2
  have h2 := W.row_lin_up L hp lo hi hpb bb b0 g0 g1
  have Z0 : 0 ≤ 𝔼 σ, tw L.hol L.rep f w σ := ex_nonneg (tw_nonneg W.f0 W.w0)
  have : (𝔼 σ, tw L.hol L.rep f w σ) * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X)) + (𝔼 σ, tw L.hol L.rep f w σ) * (250 * (b ^ 2 / p₀)) ≤
      (𝔼 σ, tw L.hol L.rep f w σ) * (2 * E d G + (9 / (4 * p₀ ^ 2) + 250 / p₀) * b ^ 2) := by
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ Z0
    have : 250 * (b ^ 2 / p₀) = 250 / p₀ * b ^ 2 := by ring
    linarith
  linarith

end

end Wt

end Locate
