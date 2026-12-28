module

public import Joined.LastStretch.Linear
public import Joined.PartitionProductDeviation

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

noncomputable def partitionMean (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) : ℝ := avg V k (fun A => avg W l (F A))

theorem partitionMean_add (V W : Finset ℕ) (k l : ℕ)
    (F G : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l (fun A B => F A B + G A B) =
      partitionMean V W k l F + partitionMean V W k l G := by
  simp only [partitionMean, avg_add]

theorem partitionMean_nonneg {V W : Finset ℕ} {k l : ℕ}
    {F : Finset ℕ → Finset ℕ → ℝ} (hF : ∀ A B, 0 ≤ F A B) :
    0 ≤ partitionMean V W k l F :=
  avg_nonneg fun A _ _ => avg_nonneg fun B _ _ => hF A B

theorem partitionMean_mono {V W : Finset ℕ} {k l : ℕ}
    {F G : Finset ℕ → Finset ℕ → ℝ} (h : ∀ A B, F A B ≤ G A B) :
    partitionMean V W k l F ≤ partitionMean V W k l G :=
  avg_mono fun A _ _ => avg_mono fun B _ _ => h A B

theorem partitionMean_mul (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (c : ℝ) :
    partitionMean V W k l (fun A B => c * F A B) = c * partitionMean V W k l F := by
  simp only [partitionMean, avg_mul_left]

theorem partition_disj_centered {V : Finset ℕ} {h k : ℕ}
    (hV : V.card = h*k) (hh : 2 ≤ h) (hk : 0 < k) (F : Finset ℕ → ℝ)
    (hF : avg V k F = 0) :
    ((h : ℝ)-1)^2 * avg V k (fun A => avg (sdiff V A) k F ^ 2) ≤ avg V k (fun A => F A ^ 2) := by
  have hv : k+k ≤ V.card := by rw [hV]; nlinarith
  have he := var_disj (V := V) (a := k) (b := k) hk hv (by omega) F (null1_of_avg (by omega) hF)
  have hV' : (V.card : ℝ) = (h : ℝ)*k := by exact_mod_cast hV
  rw [hV'] at he
  have hf : 0 < (k : ℝ) * k := mul_pos (by exact_mod_cast hk) (by exact_mod_cast hk)
  apply le_of_mul_le_mul_left _ hf
  convert he using 1; ring

theorem partition_interaction_variance {V W : Finset ℕ} {h k l : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 2 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₁ : ∀ B, avg V k (fun A => F A B) = 0) (hF₂ : ∀ A, avg W l (F A) = 0) :
    ((h : ℝ)-1)^4 * partitionMean V W k l (fun A B =>
      partitionMean (sdiff V A) (sdiff W B) k l F ^ 2) ≤
      partitionMean V W k l (fun A B => F A B ^ 2) := by
  let G (B A : Finset ℕ) := avg (sdiff W B) l (F A)
  have hG (B : Finset ℕ) : avg V k (G B) = 0 := by
    unfold G
    rw [partition_average_commute]
    simp only [hF₁]
    simp [avg]
  let r := ((h : ℝ)-1)^2
  have h₁ (B : Finset ℕ) := partition_disj_centered hV hh hk (G B) (hG B)
  have h₂ (A : Finset ℕ) := partition_disj_centered hW hh hl (F A) (hF₂ A)
  have h₃ : r * avg W l (fun B => avg V k (fun A =>
      partitionMean (sdiff V A) (sdiff W B) k l F ^ 2)) ≤
      avg W l (fun B => avg V k (fun A => G B A ^ 2)) := by
    rw [← avg_mul_left]
    exact avg_mono fun B _ _ => h₁ B
  have h₄ : r * avg V k (fun A => avg W l (fun B => G B A ^ 2)) ≤
      partitionMean V W k l (fun A B => F A B ^ 2) := by
    rw [← avg_mul_left]
    exact avg_mono fun A _ _ => h₂ A
  change ((h : ℝ)-1)^4 * avg V k (fun A => avg W l (fun B =>
    partitionMean (sdiff V A) (sdiff W B) k l F ^ 2)) ≤ _
  rw [partition_average_commute V W k l (fun A B => partitionMean (sdiff V A) (sdiff W B) k l F ^ 2)]
  have h₄' : r * avg W l (fun B => avg V k (fun A => G B A ^ 2)) ≤
      partitionMean V W k l (fun A B => F A B ^ 2) := by
    rw [partition_average_commute W V l k]
    exact h₄
  have hh₃ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ r by exact sq_nonneg _)
  have he : r*r = ((h : ℝ)-1)^4 := by dsimp [r]; ring
  have hout := hh₃.trans h₄'
  rw [← mul_assoc, he] at hout
  exact hout

end WindowCompare
