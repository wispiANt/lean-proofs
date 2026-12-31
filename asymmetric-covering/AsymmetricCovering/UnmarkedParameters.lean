module
public import AsymmetricCovering.UnmarkedBalance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Parameter choice in Ye (5.13) and nested targets in (5.14). -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
noncomputable section

def density (m : ℕ) (p β : ℝ) := 1 / (1 + (m:ℝ)*p*β)
def trial (p : ℝ) (b : Bool) := if b then p else 1-p

theorem trial_sum (p : ℝ) : ∑ b, trial p b = 1 := by
  simp [trial]

theorem trial_pos {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    0 ≤ trial p b := by
  cases b
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem density_bounds (m : ℕ) {p β : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ β) :
    density m p β ∈ Set.Ioc (0:ℝ) 1 := by
  unfold density
  exact ⟨by positivity,div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))⟩

theorem density_balance (m : ℕ) {p β : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ β) :
    1 - density m p β = m * density m p β * p * β := by
  have h : 0 < 1 + (m:ℝ)*p*β := by positivity
  unfold density
  field_simp
  ring

theorem rounded_error {x : ℝ} (hx : 0 ≤ x) :
    |(⌊x⌋₊:ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one x]

theorem targets (K : Type) [Fintype K] (d : ℕ) (ρ p : ℝ)
    (hρ : ρ ∈ Set.Ioc (0:ℝ) 1) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hl : (ρ * (1-p)^d)⁻¹ ≤ Fintype.card K) :
    ∃ W W₀ : Finset K, W₀ ⊆ W ∧ W₀.Nonempty ∧ W.Nonempty ∧
      W.card = ⌊ρ * Fintype.card K⌋₊ ∧
      W₀.card = ⌊ρ * (1-p)^d * Fintype.card K⌋₊ ∧
      |(W.card:ℝ) - ρ * Fintype.card K| ≤ 1 ∧
      |(W₀.card:ℝ) - ρ * (1-p)^d * Fintype.card K| ≤ 1 := by
  let M := Fintype.card K
  let u := ρ * (1-p)^d
  have h1 : 0 < u := mul_pos hρ.1 (pow_pos (sub_pos.mpr hp.2) _)
  have h2 : u ≤ ρ := mul_le_of_le_one_right hρ.1.le
    (pow_le_one₀ (sub_nonneg.mpr hp.2.le) (sub_le_self _ hp.1))
  have h3 : ⌊ρ * M⌋₊ ≤ (univ : Finset K).card := by
    rw [card_univ]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ.2)
  obtain ⟨W,_,hW⟩ := exists_subset_card_eq h3
  have h4 : ⌊u * M⌋₊ ≤ W.card := by
    rw [hW]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  obtain ⟨V,hV,hc⟩ := exists_subset_card_eq h4
  have hv : V.Nonempty := by
    rw [← card_pos,hc]
    exact Nat.floor_pos.mpr (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ h1).mp hl)
  refine ⟨W,V,hV,hv,hv.mono hV,hW,hc,?_,?_⟩
  · rw [hW]
    exact rounded_error (mul_nonneg hρ.1.le (Nat.cast_nonneg _))
  · rw [hc]
    exact rounded_error (mul_nonneg h1.le (Nat.cast_nonneg _))

end
end AsymmetricCovering.Geometry.Tower
