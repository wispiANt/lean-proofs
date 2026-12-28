module

public import Joined.PartitionProductLinear

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

noncomputable def partitionFirstMarginal (W : Finset ℕ) (l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (A : Finset ℕ) : ℝ := avg W l (F A)

noncomputable def partitionSecondMarginal (V : Finset ℕ) (k : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (B : Finset ℕ) : ℝ := avg V k (fun A => F A B)

noncomputable def partitionFirstOrder (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (A B : Finset ℕ) : ℝ :=
  lin (coef V k (partitionFirstMarginal W l F)) A +
    lin (coef W l (partitionSecondMarginal V k F)) B

noncomputable def partitionLinearRemainder (V W : Finset ℕ) (h k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (A B : Finset ℕ) : ℝ :=
  partitionMean (sdiff V A) (sdiff W B) k l F - partitionMean V W k l F +
    partitionFirstOrder V W k l F A B / ((h : ℝ)-1)

theorem partition_linear_remainder_bound {V W : Finset ℕ} {h k l : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 3 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1) :
    ((h : ℝ)-1)^4 * partitionMean V W k l (fun A B => partitionLinearRemainder V W h k l F A B ^ 2) ≤
      54 * partitionMean V W k l F := by
  let b := partitionMean V W k l F
  let f := partitionFirstMarginal W l F
  let g := partitionSecondMarginal V k F
  let J (A B : Finset ℕ) := F A B - f A - g B + b
  have hv : k+k ≤ V.card := by rw [hV]; nlinarith
  have hw : l+l ≤ W.card := by rw [hW]; nlinarith
  have hfb : avg V k f = b := rfl
  have hgb : avg W l g = b := (partition_average_commute V W k l F).symm
  have hJ₁ (B : Finset ℕ) : avg V k (fun A => J A B) = 0 := by
    simp only [J, avg_add, avg_sub, avg_const (show k ≤ V.card by omega), hfb]
    change g B - b - g B + b = 0
    ring
  have hJ₂ (A : Finset ℕ) : avg W l (J A) = 0 := by
    simp only [J, avg_add, avg_sub, avg_const (show l ≤ W.card by omega), hgb]
    change f A - f A - b + b = 0
    ring
  have hf₀ (A : Finset ℕ) : 0 ≤ f A := avg_nonneg fun B _ _ => hF₀ A B
  have hf₁ (A : Finset ℕ) : f A ≤ 1 := avg_le (by omega) fun B _ _ => hF₁ A B
  have hg₀ (B : Finset ℕ) : 0 ≤ g B := avg_nonneg fun A _ _ => hF₀ A B
  have hg₁ (B : Finset ℕ) : g B ≤ 1 := avg_le (by omega) fun A _ _ => hF₁ A B
  have hb₀ : 0 ≤ b := partitionMean_nonneg hF₀
  have hb₁ : b ≤ 1 := avg_le (by omega) fun A _ _ => hf₁ A
  have hJ : partitionMean V W k l (fun A B => J A B ^ 2) ≤ 16*b := by
    have he (A B : Finset ℕ) : J A B ^ 2 ≤ 4 * (F A B + f A + g B + b) := by
      have hsq (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : x^2 ≤ x := by nlinarith
      dsimp only [J]
      nlinarith only [hsq (F A B) (hF₀ A B) (hF₁ A B), hsq (f A) (hf₀ A) (hf₁ A),
        hsq (g B) (hg₀ B) (hg₁ B), hsq b hb₀ hb₁, sq_nonneg (F A B + f A + g B - b),
        sq_nonneg (F A B + f A - g B + b), sq_nonneg (F A B - f A + g B + b)]
    refine (partitionMean_mono he).trans_eq ?_
    rw [partitionMean_mul, partitionMean_add, partitionMean_add, partitionMean_add]
    simp only [partitionMean, avg_const (show l ≤ W.card by omega), avg_const (show k ≤ V.card by omega), hgb]
    change 4*(b+b+b+b) = _
    ring
  let r (A : Finset ℕ) := avg (sdiff V A) k (rest V k f)
  let s (B : Finset ℕ) := avg (sdiff W B) l (rest W l g)
  let j (A B : Finset ℕ) := partitionMean (sdiff V A) (sdiff W B) k l J
  have hR (A : Finset ℕ) (hA : A ⊆ V) (ha : A.card = k)
      (B : Finset ℕ) (hB : B ⊆ W) (hb : B.card = l) :
      partitionLinearRemainder V W h k l F A B = r A+s B+j A B := by
    have hv' : k ≤ (sdiff V A).card := by rw [card_sdiff_of_subset hA,ha]; omega
    have hw' : l ≤ (sdiff W B).card := by rw [card_sdiff_of_subset hB,hb]; omega
    have he : j A B = partitionMean (sdiff V A) (sdiff W B) k l F -
        avg (sdiff V A) k f - avg (sdiff W B) l g + b := by
      simp only [j, J, partitionMean, avg_add, avg_sub, avg_const hv', avg_const hw']
    have hf := disj_expand hk (by omega) hV f hA ha
    have hg := disj_expand hl (by omega) hW g hB hb
    rw [hfb] at hf
    rw [hgb] at hg
    change _ = _ + _ + _ at hf hg
    rw [he, hf, hg]
    change _ - b + (lin (coef V k f) A + lin (coef W l g) B) / ((h : ℝ)-1) = _
    dsimp only [r,s]
    ring
  let u := ((h : ℝ)-1)^4
  have hI := (partition_interaction_variance hV hW (by omega) hk hl J hJ₁ hJ₂).trans hJ
  have h₁ : u * avg V k (fun A => r A ^ 2) ≤ b :=
    (rest_small hk hh hV f).trans ((avg_mono (fun A _ _ => by
      nlinarith [mul_nonneg (hf₀ A) (sub_nonneg.mpr (hf₁ A))])).trans_eq hfb)
  have h₂ : u * avg W l (fun B => s B ^ 2) ≤ b :=
    (rest_small hl hh hW g).trans ((avg_mono (fun B _ _ => by
      nlinarith [mul_nonneg (hg₀ B) (sub_nonneg.mpr (hg₁ B))])).trans_eq hgb)
  change u * partitionMean V W k l _ ≤ 54*b
  calc
    _ ≤ u * partitionMean V W k l (fun A B => 3*(r A^2+s B^2+j A B^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [u]; positivity)
      refine avg_mono fun A hA ha => avg_mono fun B hB hb => ?_
      change partitionLinearRemainder V W h k l F A B ^ 2 ≤ 3*(r A^2+s B^2+j A B^2)
      rw [hR A hA ha B hB hb]
      nlinarith only [sq_nonneg (r A-s B), sq_nonneg (r A-j A B), sq_nonneg (s B-j A B)]
    _ ≤ _ := by
      rw [partitionMean_mul, partitionMean_add, partitionMean_add]
      simp only [partitionMean, avg_const (show l ≤ W.card by omega), avg_const (show k ≤ V.card by omega)]
      change u * (3 * (avg V k (fun A => r A^2) + avg W l (fun B => s B^2) +
        partitionMean V W k l (fun A B => j A B^2))) ≤ 54*b
      change u * partitionMean V W k l (fun A B => j A B^2) ≤ 16*b at hI
      linarith only [h₁,h₂,hI]

end WindowCompare
