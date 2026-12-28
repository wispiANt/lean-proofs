module

public import Joined.PartitionLinkCap

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

noncomputable def partitionBadLeft (V W : Finset ℕ) (k l x y : ℕ) (δ : ℝ)
    (F : Finset ℕ → Finset ℕ → ℝ) (P Q : Finset ℕ) : Prop :=
  (x ∈ P ∧ y ∈ P) ∨
    (x ∉ P ∧ δ < partitionLeftAfter V W k l F P Q x) ∨
    (y ∉ P ∧ δ < partitionLeftAfter V W k l F P Q y)

noncomputable instance (V W : Finset ℕ) (k l x y : ℕ) (δ : ℝ)
    (F : Finset ℕ → Finset ℕ → ℝ) (P Q : Finset ℕ) :
    Decidable (partitionBadLeft V W k l x y δ F P Q) := Classical.propDecidable _

theorem partition_low_bad_left {V W : Finset ℕ} {h k l x y : ℕ} {η : ℝ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (hη : 0 < η)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (hlink : ∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ η) :
    partitionMean V W k l (fun P Q => if partitionBadLeft V W k l x y (2*η) F P Q then 1 else 0) ≤
      (1+128/η)/(h : ℝ)^2 := by
  classical
  let hit (P : Finset ℕ) : ℝ := if x ∈ P ∧ y ∈ P then 1 else 0
  let r (z : ℕ) (P Q : Finset ℕ) : ℝ :=
    if z ∉ P ∧ 2*η < partitionLeftAfter V W k l F P Q z then 1 else 0
  have hv : k ≤ V.card := hV ▸ Nat.le_mul_of_pos_left k (by omega)
  have hw : l ≤ W.card := hW ▸ Nat.le_mul_of_pos_left l (by omega)
  have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hV' : (V.card : ℝ) = h*k := by exact_mod_cast hV
  have hh₀ : (0 : ℝ) < h := by linarith
  have ha : partitionMean V W k l (fun P _ => hit P) ≤ 1/(h : ℝ)^2 := by
    simp only [partitionMean,avg_const hw,hit]
    rw [partition_double_hit hx hy hxy.symm hv, hV', show (k : ℝ)/(h*k) = 1/h by field_simp]
    have hVx : ((V.erase x).card : ℝ) = (h : ℝ)*k - 1 := by
      rw [card_erase_of_mem hx, hV, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
    have hVx₀ : (0 : ℝ) < (V.erase x).card := by exact_mod_cast card_pos.mpr ⟨y,mem_erase.mpr ⟨hxy.symm,hy⟩⟩
    have hnum : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    have he : ((k-1 : ℕ) : ℝ) / (V.erase x).card ≤ 1/(h : ℝ) := by
      rw [div_le_div_iff₀ hVx₀ hh₀, hVx, hnum]
      nlinarith
    calc
      _ ≤ (1/(h : ℝ))*(1/(h : ℝ)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hb (z : ℕ) (hz : z ∈ V) : partitionMean V W k l (r z) ≤ (64/η)/(h : ℝ)^2 := by
    have hf := partition_link_bad_probability hV hW hh hk hl hz hη F hF₀ hF₁ (hlink z hz)
    dsimp only at hf
    simp_rw [← partition_left_after_eq] at hf
    change ((h : ℝ)-3)^2 * (η^2 * partitionMean V W k l (r z)) ≤ 4*η at hf
    have hμ := partitionMean_nonneg (V := V) (W := W) (k := k) (l := l)
      (F := r z) (fun P Q => by simp [r, apply_ite (fun x : ℝ => 0 ≤ x)])
    have he : ((h : ℝ)/4)^2 ≤ ((h : ℝ)-3)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hscale := (mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg η) hμ)).trans hf
    apply (le_div_iff₀ (sq_pos_of_pos hh₀)).mpr
    apply (le_div_iff₀ hη).mpr
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hscale]
  have he (P Q : Finset ℕ) :
      (if partitionBadLeft V W k l x y (2*η) F P Q then (1 : ℝ) else 0) ≤
        (hit P + r x P Q) + r y P Q := by
    by_cases h₁ : x ∈ P ∧ y ∈ P <;>
      by_cases h₂ : x ∉ P ∧ 2*η < partitionLeftAfter V W k l F P Q x <;>
      by_cases h₃ : y ∉ P ∧ 2*η < partitionLeftAfter V W k l F P Q y <;>
      norm_num [partitionBadLeft,hit,r,h₁,h₂,h₃]
  refine (partitionMean_mono he).trans ?_
  simp only [partitionMean_add]
  refine (add_le_add (add_le_add ha (hb x hx)) (hb y hy)).trans_eq ?_
  ring

end WindowCompare
