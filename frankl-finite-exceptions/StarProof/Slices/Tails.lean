module

public import StarProof.Slices.Dev
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset
namespace Slices
open StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {U C : Finset ℕ} {D : ι → Finset ℕ → Prop} {d c n l : ℕ}
  {F G X : Finset ℕ → ℝ} {δ : ι → ℕ} {g : ι → Finset ℕ → ℝ} {L : List ι}

/-! ### the functional `pr` -/
theorem pr_mul_left (k : ℝ) (V : Finset ℕ) : pr (fun A => k * G A) δ g L V = k * pr G δ g L V := by
  induction L generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [pr]
    rw [← avg_mul_left]
    exact avg_congr fun P _ _ => by rw [ih]; ring

theorem pr_le_avg (hG : ∀ A, 0 ≤ G A) (hg0 : ∀ i A, 0 ≤ g i A) (hg1 : ∀ i A, g i A ≤ 1) (h : sz δ L ≤ U.card)
    (hc : U.card - sz δ L = c) : pr G δ g L U ≤ avg U c G := by
  refine (pr_mono (G' := G) (g' := fun _ _ => 1) hG (fun _ => le_rfl) (fun i _ => hg0 i) (fun i _ => hg1 i) _).trans ?_
  rw [pr_one _ _ _ _ h, hc]

theorem markov {Y : Finset ℕ → ℝ} {A : Finset ℕ → Prop} {y B : ℝ} (hA : ∀ C, A C → y ≤ Y C)
    (hm : avg U c (fun C => Real.exp (Y C)) ≤ B) : avg U c (fun C => ind (A C)) ≤ Real.exp (-y) * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_pos (-y)).le)
  rw [← avg_mul_left]
  refine avg_mono fun C _ _ => ?_
  rw [← Real.exp_add]
  by_cases h : A C
  · rw [ind_of h]; exact Real.one_le_exp (by linarith [hA C h])
  · rw [ind_not h]; exact (Real.exp_pos _).le

end Slices
