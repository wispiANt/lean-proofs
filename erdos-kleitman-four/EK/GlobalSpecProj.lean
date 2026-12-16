module

public import EK.GlobalSpecCore
public import EK.FiniteData

@[expose] public section


/- Adapted from EMC.SpectralProj to a variable density and 4k+1 labels. -/
open Finset EMC EMC.Spec
noncomputable section
namespace EK.GlobalSpec
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {a : ℝ}

def op (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  1 - (EK.Finite.E k : ℝ) * K k univ G X

def center (k : ℕ) (a : ℝ) := 1 - (EK.Finite.E k : ℝ)*a

def res (a : ℝ) (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  G X - a - lin (coeff k G) X

theorem van_rem (hk : 3 ≤ k) (hn : Fintype.card α = 4*k+1) {G : Finset α → ℝ}
    (ha : avg (layer k univ) G = a) : Van univ k 2 (res a k G) := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  rcases Nat.eq_zero_or_pos B.card with h | h
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, res, avg_sub, ha,
      avg_const hne, avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G), sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  simpa only [dot, inc, res, singleton_subset_iff, ha] using
    avg_residual_coord (by omega : 0 < k) (by omega) G i

theorem T_rem (a : ℝ) (hk : 3 ≤ k) (hn : Fintype.card α = 4*k+1) (G : Finset α → ℝ)
    (X : Finset α) (hX : X ∈ layer k univ) :
    Tr k univ (res a k G) X = op k G X - (center k a) - lin (coeff k G) X := by
  have hc : (univ \ X).card = 3*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, (mem_powersetCard.mp hX).2]
    omega
  have h : k ≤ (univ \ X).card := by omega
  have he : k / ((univ \ X).card:ℝ) = ρ k := by rw [hc, ρ]; push_cast; rfl
  have hl : lin (coeff k G) (univ \ X) = -lin (coeff k G) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < ρ k := by unfold ρ; positivity
  unfold Tr K res
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, he, hl]
  have ee : (EK.Finite.E k : ℝ) = 1/ρ k := by
    unfold EK.Finite.E ρ
    push_cast
    field_simp
  unfold op center K
  rw [ee]
  field_simp
  ring


theorem projection (hk : 3 ≤ k) (hn : Fintype.card α = 4*k+1)
    {G : Finset α → ℝ} {w : ℝ} (hf : Van univ k 2 (res a k G))
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    avg (layer k univ) (fun X => (op k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      ((center k a) + d k * a) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hv := resQuad hk (by rw [card_univ, hn]) hf
  let L := lin (coeff k G)
  have hz := ((hv.lin_mul (coeff k G)).lin_mul (coeff k G)).mean (by decide)
  have he :
      avg (layer k univ) (fun X => (op k G X + d k * G X) * (L X)^2 -
        ((center k a) + d k * a) * (L X)^2 - (1+d k) * (L X)^3) = 0 := by
    refine Eq.trans ?_ hz
    apply avg_congr
    intro X hX
    rw [T_rem a hk hn G X hX, res]
    unfold L
    ring
  unfold L at he
  rw [avg_sub, avg_sub, avg_mul_left _ ((center k a) + d k * a), avg_mul_left _ (1+d k), hw] at he
  linarith

end EK.GlobalSpec
