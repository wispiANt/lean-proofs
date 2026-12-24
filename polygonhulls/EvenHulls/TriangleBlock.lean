module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle

open Real

variable {m : ℕ}

def counts (b c : Fin m → ℕ) (q : ℕ) : Fin m → ℕ := fun i => q * b i + c i

def pairScore (b c : Fin m → ℕ) : ℝ :=
  (∑ i, ∑ j, (b i : ℝ) * c j * |sin (((j.val : ℝ) - i.val) * (π / m))|) / 4

def projection (b : Fin m → ℕ) : ℝ :=
  ∑ i, (b i : ℝ) * radius m * sin ((2 * (i.val : ℝ) + 1) * alpha m)

theorem expand_score (b c : Fin m → ℕ) (q : ℕ) :
    score m (counts b c q) = (q:ℝ)^2 * pairScore b b +
      q * (pairScore b c + pairScore c b + projection b) + score m c := by
  have h : pairScore (counts b c q) (counts b c q) =
      (q:ℝ)^2 * pairScore b b + q * (pairScore b c + pairScore c b) + pairScore c c := by
    unfold pairScore
    simp only [← mul_div_assoc, ← add_div]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [counts, Nat.cast_add, Nat.cast_mul]
    ring
  have h' : projection (counts b c q) = q * projection b + projection c := by
    unfold projection
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [counts, Nat.cast_add, Nat.cast_mul]
    ring
  change pairScore _ _ + projection _ = _ + (pairScore c c + projection c)
  rw [h, h']
  ring

/-- Coefficients of the margin between a repeated path and the continuous bound. -/
def lead (b : Fin m → ℕ) : ℝ := pairScore b b - √3*25/12

def slope (b c : Fin m → ℕ) (r : ℕ) : ℝ :=
  pairScore b c + pairScore c b + projection b + 5*base m -
    √3*(10*r/12 + 5*radius m)

def constantTerm (c : Fin m → ℕ) (r : ℕ) : ℝ :=
  score m c + r*base m - √3*((r:ℝ)^2/12 + r*radius m)

def polynomial (b c : Fin m → ℕ) (r q : ℕ) : ℝ :=
  lead b * (q:ℝ)^2 + slope b c r * q + constantTerm c r

theorem margin_eq (b c : Fin m → ℕ) (r q : ℕ) :
    polynomial b c r q =
    base m * (↑(5*q+r) : ℝ) + score m (counts b c q) -
    √3 * ((↑(5*q+r) : ℝ)^2 / 12 + radius m * ↑(5*q+r)) := by
  rw [expand_score]
  simp only [polynomial, lead, slope, constantTerm, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem polynomial_nonneg {b c : Fin m → ℕ} {r q : ℕ} (hq : 1 ≤ q)
    (ha : 0 ≤ lead b) (h₁ : 0 ≤ polynomial b c r 1)
    (h₂ : polynomial b c r 1 ≤ polynomial b c r 2) : 0 ≤ polynomial b c r q := by
  induction q, hq using Nat.le_induction with
  | base => exact h₁
  | succ q hq ih =>
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    apply ih.trans
    simp only [polynomial, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₂ ⊢
    linarith only [h₂, mul_nonneg ha (sub_nonneg.mpr hq')]

def BlockCertificate (m : ℕ) : Prop :=
  ∃ b : Fin m → ℕ, (∑ i, b i) = 5 ∧ 0 ≤ lead b ∧
    ∀ r : ℕ, r < 5 → ∃ c : Fin m → ℕ, (∑ i, c i) = r ∧
      0 ≤ polynomial b c r 1 ∧ polynomial b c r 1 ≤ polynomial b c r 2

theorem block_bound {s : ℕ} (hs : 5 ≤ s) (h : BlockCertificate m) :
    ∃ t ∈ scores m s, √3*((s:ℝ)^2/12 + radius m*s) ≤ base m*s + t := by
  obtain ⟨b, hb, ha, hc⟩ := h
  obtain ⟨c, hc, h₁, h₂⟩ := hc (s%5) (by omega)
  have hp := polynomial_nonneg (q := s/5) (by omega) ha h₁ h₂
  rw [margin_eq, Nat.div_add_mod] at hp
  refine ⟨_, ⟨counts b c (s/5), ?_, rfl⟩, sub_nonneg.mp hp⟩
  simp only [counts, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hc]
  omega

end EvenHulls.Triangle
