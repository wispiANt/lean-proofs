module

public import Joined.LastStretch.Mono
public import Joined.PartitionProductLinear

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

def PartitionIncreasing (V W : Finset ℕ) (F : Finset ℕ → Finset ℕ → ℝ) : Prop :=
  (∀ B, Inc V (fun A => F A B)) ∧ (∀ A, Inc W (F A))

theorem partition_assoc {V W : Finset ℕ} {k l : ℕ}
    (hk : k ≤ V.card) (hl : l ≤ W.card) (F G : Finset ℕ → Finset ℕ → ℝ)
    (hf : PartitionIncreasing V W F) (hg : PartitionIncreasing V W G) :
    partitionMean V W k l F * partitionMean V W k l G ≤
      partitionMean V W k l (fun A B => F A B * G A B) := by
  let f (A : Finset ℕ) := avg W l (F A)
  let g (A : Finset ℕ) := avg W l (G A)
  have hf' : Inc V f := fun A hA x hx y hy hyA hxy =>
    avg_mono fun B _ _ => hf.1 B A hA x hx y hy hyA hxy
  have hg' : Inc V g := fun A hA x hx y hy hyA hxy =>
    avg_mono fun B _ _ => hg.1 B A hA x hx y hy hyA hxy
  refine (association V.card V rfl k f g hk hf' hg').trans ?_
  exact avg_mono fun A _ _ => association W.card W rfl l (F A) (G A) hl (hf.2 A) (hg.2 A)

theorem partitionMean_sub (V W : Finset ℕ) (k l : ℕ)
    (F G : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l (fun A B => F A B - G A B) =
      partitionMean V W k l F - partitionMean V W k l G := by
  simp only [partitionMean, avg_sub]

theorem partition_pos_part {V W : Finset ℕ} {k l : ℕ}
    (L : Finset ℕ → Finset ℕ → ℝ) {y : ℝ} (hy : 0 < y)
    (hL : partitionMean V W k l L = 0)
    (h₄ : partitionMean V W k l (fun A B => L A B ^ 4) ≤ y^2 *
      partitionMean V W k l (fun A B => L A B ^ 2)) :
    partitionMean V W k l (fun A B => L A B ^ 2) ≤
      2*y * partitionMean V W k l (fun A B => max (L A B) 0) := by
  have h₁ : partitionMean V W k l (fun A B => |L A B|) =
      2 * partitionMean V W k l (fun A B => max (L A B) 0) := by
    have he : (fun A B => |L A B|) = fun A B => 2 * max (L A B) 0 - L A B := by
      funext A B
      rcases le_total 0 (L A B) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    rw [he, partitionMean_sub, partitionMean_mul, hL, sub_zero]
  have h₂ : partitionMean V W k l (fun A B => 3*y^2*L A B ^ 2 - L A B ^ 4) ≤
      partitionMean V W k l (fun A B => 2*y^3*|L A B|) := by
    apply partitionMean_mono
    intro A B
    rw [← sq_abs (L A B), show L A B ^ 4 = |L A B|^4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    set z := |L A B|
    have hz : 0 ≤ z := abs_nonneg _
    nlinarith only [show 0 ≤ z*(z-y)^2*(z+2*y) by positivity]
  rw [partitionMean_sub, partitionMean_mul, partitionMean_mul, h₁] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < 2*y^2 by positivity)
  linarith

/-- Tilting the accepted rows toward positive scores yields positive mean
score for the small-link deletion step. -/
theorem partition_low_link_weight {V W : Finset ℕ} {k l : ℕ} {y : ℝ}
    (hk : k ≤ V.card) (hl : l ≤ W.card) (hy : 0 < y)
    (F L : Finset ℕ → Finset ℕ → ℝ)
    (hF : PartitionIncreasing V W (fun A B => -F A B))
    (hL : PartitionIncreasing V W (fun A B => -L A B))
    (hmean : partitionMean V W k l L = 0)
    (hvar : partitionMean V W k l (fun A B => F A B * L A B) =
      partitionMean V W k l (fun A B => L A B ^ 2))
    (h₄ : partitionMean V W k l (fun A B => L A B ^ 4) ≤ y^2 *
      partitionMean V W k l (fun A B => L A B ^ 2))
    (hyb : 4*y ≤ 1-partitionMean V W k l F) :
    partitionMean V W k l (fun A B =>
      (1-F A B) * (1 + 2*(if 0 < L A B then 1 else 0)) * L A B) ≥
      partitionMean V W k l (fun A B => L A B ^ 2) := by
  let pos (A B : Finset ℕ) := max (L A B) 0
  let neg (A B : Finset ℕ) := max (-L A B) 0
  have hneg : PartitionIncreasing V W neg := by
    exact ⟨fun B A hA x hx z hz hzA hxz => max_le_max_right _ (hL.1 B A hA x hx z hz hzA hxz),
      fun A B hB x hx z hz hzB hxz => max_le_max_right _ (hL.2 A B hB x hx z hz hzB hxz)⟩
  have he (A B : Finset ℕ) : pos A B = L A B + neg A B := by
    rcases le_total 0 (L A B) with h | h
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · rw [show pos A B = 0 from max_eq_right h, show neg A B = -L A B from max_eq_left (neg_nonneg.mpr h)]
      ring
  have hpos : partitionMean V W k l pos = partitionMean V W k l neg := by
    rw [show pos = fun A B => L A B + neg A B from funext fun A => funext (he A),
      partitionMean_add, hmean, zero_add]
  have hcov := partition_assoc hk hl (fun A B => -F A B) neg hF hneg
  have hn (H : Finset ℕ → Finset ℕ → ℝ) :
      partitionMean V W k l (fun A B => -H A B) = -partitionMean V W k l H := by
    simpa only [neg_one_mul] using partitionMean_mul V W k l H (-1)
  have hcov' : partitionMean V W k l (fun A B => F A B * neg A B) ≤
      partitionMean V W k l F * partitionMean V W k l pos := by
    simp only [neg_mul, hn, ← hpos] at hcov
    linarith
  have h₂ := partition_pos_part L hy hmean h₄
  have hpos₀ := partitionMean_nonneg (V := V) (W := W) (k := k) (l := l)
    (fun A B => le_max_right (L A B) 0)
  have hbound := mul_le_mul_of_nonneg_right hyb hpos₀
  have hsplit : (fun A B => (1-F A B) * (1 + 2*(if 0 < L A B then 1 else 0)) * L A B) =
      fun A B => (L A B - F A B * L A B) +
        2 * ((pos A B - F A B * L A B) - F A B * neg A B) := by
    funext A B
    by_cases h : 0 < L A B
    · simp [h, pos, neg, max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]
      ring
    · have hle := le_of_not_gt h
      simp [h, pos, neg, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      ring
  rw [hsplit]
  simp only [partitionMean_add, partitionMean_sub, partitionMean_mul, hmean, hvar]
  change _ ≥ _
  linarith

end WindowCompare
