module

public import EK.TransLower
public import EK.TransUpper
public import EK.LocalSpec

@[expose] public section


open Finset EMC EMC.Spec EK.LocalSpec
noncomputable section
namespace EK.Trans
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

private lemma section_scalar {x c a b m : ℝ} (hx : 0 < x)
    (hm : m = x/(3*x+1)*a + (1-x/(3*x+1))*b)
    (hc : c = (x/(3*x+1)*a - x/(3*x+1)*m) / kap (3*x+1) x) :
    a = m + (1-x/(3*x+1))*((3*x+1)/(3*x)*c) ∧
    b = m - x/(3*x+1)*((3*x+1)/(3*x)*c) := by
  rw [hc,hm]
  unfold kap
  rw [show 3*x+1-x = 2*x+1 by ring, add_sub_cancel_right]
  constructor <;> field_simp <;> ring

/-- The coefficient recovers both conditional densities. -/
theorem sections (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (G : Finset α → ℝ) (i : α) :
    let r := (k:ℝ)/(3*k+1)
    let d := (3*(k:ℝ)+1)/(3*k) * coeff k G i
    avg (layer (k-1) (univ \ {i})) (fun A => G (insert i A)) = z k G + (1-r)*d ∧
    avg (layer k (univ \ {i})) G = z k G - r*d := by
  dsimp only
  rw [sdiff_singleton_eq_erase]
  have hk' : 0 < k := by omega
  refine section_scalar (by exact_mod_cast hk' : 0 < (k:ℝ)) (split_avg hk' hn i G) ?_
  rw [coeff, hn, split_avg hk' (α := α) (k := k) hn i]
  have hz : avg (layer k (univ.erase i)) (fun X => G X * if i ∈ X then 1 else 0) = 0 := by
    unfold avg
    rw [sum_eq_zero, zero_div]
    intro X hx
    have hi : i ∉ X := fun hi => notMem_erase _ _ ((mem_powersetCard.mp hx).1 hi)
    simp [hi]
  rw [hz]
  simp [z]

/-- Centered transposition bound in coefficient form. No ordering is needed. -/
theorem coefficient (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (i : α) :
    let u := |coeff k G i|
    (3*(k:ℝ)+1) * kap (3*k+1) k * u * (1-u) ≤ 3*k * ω k G + w k G := by
  have h := (lower (by omega : 0 < k) (by omega) i hg).trans
    (upper hk hn i (van_V hk hn G))
  dsimp only at h ⊢
  unfold ω w
  rw [hn] at h ⊢
  push_cast at h ⊢
  rw [← sq_abs (coeff k G i)] at h
  linarith only [h]

private lemma d_scalar {x p u q m : ℝ} (hx : 0 < x)
    (h : (3*x+1)*p*u*(1-u) ≤ 3*x*q + m) :
    let d := (3*x+1)/(3*x)*u
    p*(d*(1-d)+d^2/(3*x+1)) - m/(3*x) ≤ q := by
  dsimp only
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hx.le,h]

/-- Inequality (S) for every label. -/
theorem bound (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (i : α) :
    let d := (3*(k:ℝ)+1)/(3*k)*|coeff k G i|
    kap (3*k+1) k * (d*(1-d)+d^2/(3*k+1)) - w k G/(3*k) ≤ ω k G :=
  d_scalar (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ)) (coefficient hk hn hg i)

end EK.Trans
