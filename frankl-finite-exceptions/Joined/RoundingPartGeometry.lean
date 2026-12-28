module

public import Joined.HiddenFieldCoordinates
public import Joined.HiddenFieldSpectralMargin

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Corrected margin bounds at the largest observation imply
spectral contraction and the one-label addition bounds at every
smaller observation of this part. -/
theorem rounding_part_terminal_geometry (n k w d : ℕ) (c : ℝ) (hc : 0 < c)
    (hk : 0 < k) (hw : w ≤ k) (hN : 2*(k+w) ≤ n) (hd : d ≤ n)
    (hLarge : 2 ≤ c*(k : ℝ)) (mode : HiddenFieldMode)
    (hMargin : HiddenFieldMode.rec (motive := fun _ => Prop)
      (c*(k : ℝ) ≤ (d : ℝ)-(k+w : ℕ))
      (c*(k : ℝ) ≤ (n : ℝ)-(k+w : ℕ)-d) mode) :
    let ρ := 1/(1+c/2)
    ρ ∈ Set.Ico 0 1 ∧
    HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+w ≤ d ∧ ((k+w : ℕ) : ℝ)/d ≤ ρ)
      (k+w+d ≤ n ∧ ((((k+w : ℕ) : ℝ))/(n-d : ℕ))*
        ((d : ℝ)/(n-(k+w) : ℕ)) ≤ ρ) mode ∧
    (∀ x ≤ k+w, HiddenFieldMode.rec (motive := fun _ => Prop)
      (x+2 ≤ d ∧ c*(k : ℝ) ≤ ((d-x : ℕ) : ℝ))
      (x+d+2 ≤ n ∧ c*(k : ℝ) ≤ ((n-x-d : ℕ) : ℝ)) mode) := by
  intro ρ
  have hρ : ρ ∈ Set.Ico 0 1 := by
    refine ⟨by positivity,?_⟩
    exact (div_lt_one (by positivity : 0 < 1+c/2)).mpr (by linarith)
  have hKw : (((k+w : ℕ) : ℝ)) ≤ 2*(k : ℝ) := by
    exact_mod_cast (show k+w ≤ 2*k by omega)
  have hP : 0 < ((k+w : ℕ) : ℝ) := by exact_mod_cast (show 0 < k+w by omega)
  have hE : (c/2)*((k+w : ℕ) : ℝ) ≤ c*(k : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hKw (by positivity : 0 ≤ c/2)
    nlinarith only [H]
  have hSpec := hidden_field_spectral_margin (n : ℝ) ((k+w : ℕ) : ℝ) (d : ℝ) (c/2)
    hP (by positivity) (by positivity)
  refine ⟨hρ,?_,?_⟩
  · cases mode with
    | contains =>
      change c*(k : ℝ) ≤ (d : ℝ)-((k+w : ℕ) : ℝ) at hMargin
      refine ⟨?_,hSpec.1 (hE.trans hMargin)⟩
      exact_mod_cast (show ((k+w : ℕ) : ℝ) ≤ d by linarith only [hMargin,hLarge])
    | avoids =>
      change c*(k : ℝ) ≤ (n : ℝ)-((k+w : ℕ) : ℝ)-d at hMargin
      have hM : k+w+d ≤ n := by
        have H : ((k+w+d : ℕ) : ℝ) ≤ n := by
          have hM := hMargin
          push_cast at hM ⊢
          linarith only [hM,hLarge]
        exact_mod_cast H
      refine ⟨hM,?_⟩
      rw [Nat.cast_sub hd,Nat.cast_sub (by omega : k+w ≤ n)]
      exact hSpec.2 (hE.trans hMargin)
  · intro x hx
    have hx' : (x : ℝ) ≤ ((k+w : ℕ) : ℝ) := by exact_mod_cast hx
    cases mode with
    | contains =>
      change c*(k : ℝ) ≤ (d : ℝ)-((k+w : ℕ) : ℝ) at hMargin
      have H : (x : ℝ)+2 ≤ d := by linarith only [hMargin,hLarge,hx']
      have hX : x+2 ≤ d := by exact_mod_cast H
      refine ⟨hX,?_⟩
      rw [Nat.cast_sub (by omega : x ≤ d)]
      linarith only [hMargin,hx']
    | avoids =>
      change c*(k : ℝ) ≤ (n : ℝ)-((k+w : ℕ) : ℝ)-d at hMargin
      have H : ((x+d+2 : ℕ) : ℝ) ≤ n := by push_cast; linarith only [hMargin,hLarge,hx']
      have hX : x+d+2 ≤ n := by exact_mod_cast H
      refine ⟨hX,?_⟩
      rw [Nat.cast_sub (by omega : d ≤ n-x),Nat.cast_sub (by omega : x ≤ n)]
      linarith only [hMargin,hx']

end WindowRanks
