module

public import Joined.Bernstein
public import Joined.Location.PrecisionKernel

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A conditional rank is the product of the two part slices.
A tail of their sum is paid by the two individual Bernstein tails. -/
theorem split_score_bernstein {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (N : Finset β) (k l : ℕ) (hk : k ≤ M.card) (hl : l ≤ N.card)
    (u : α → ℝ) (v : β → ℝ) (hu : ∑ x ∈ M, u x = 0) (hv : ∑ x ∈ N, v x = 0)
    (B C t : ℝ) (hB : ∀ x ∈ M, |u x| ≤ B) (hC : ∀ x ∈ N, |v x| ≤ C) (ht : 0 ≤ t) :
    let U := (k:ℝ)/M.card*∑ x ∈ M, (u x)^2
    let V := (l:ℝ)/N.card*∑ x ∈ N, (v x)^2
    smean M k (fun X => smean N l (fun Y =>
      if t ≤ |(∑ x ∈ X, u x)+(∑ y ∈ Y, v y)| then (1:ℝ) else 0)) ≤
      2*Real.exp (-(1/4:ℝ)*min ((t/2)^2/U) ((t/2)/B)) +
      2*Real.exp (-(1/4:ℝ)*min ((t/2)^2/V) ((t/2)/C)) := by
  intro U V
  let f (X : Finset α) := ∑ x ∈ X, u x
  let g (Y : Finset β) := ∑ y ∈ Y, v y
  let P (X : Finset α) : ℝ := if t/2 ≤ |f X| then 1 else 0
  let Q (Y : Finset β) : ℝ := if t/2 ≤ |g Y| then 1 else 0
  have hsub (X : Finset α) (Y : Finset β) :
      (if t ≤ |f X+g Y| then (1:ℝ) else 0) ≤ P X+Q Y := by
    unfold P Q
    by_cases h₁ : t/2 ≤ |f X| <;> by_cases h₂ : t/2 ≤ |g Y|
    · simp [h₁,h₂]; split <;> norm_num
    · simp [h₁,h₂]; split <;> norm_num
    · simp [h₁,h₂]; split <;> norm_num
    · have hs : ¬ t ≤ |f X+g Y| := by
        have e := abs_add_le (f X) (g Y)
        linarith only [e,lt_of_not_ge h₁,lt_of_not_ge h₂]
      simp [h₁,h₂,hs]
  change smean M k (fun X => smean N l (fun Y => if t ≤ |f X+g Y| then 1 else 0)) ≤ _
  have hh := smean_mono (M := M) (k := k) (f := fun X => smean N l (fun Y =>
    if t ≤ |f X+g Y| then (1:ℝ) else 0)) (g := fun X => smean N l (fun Y => P X+Q Y))
    (fun X _ _ => smean_mono fun Y _ _ => hsub X Y)
  simp_rw [smean_add,smean_const hl,smean_const hk] at hh
  have hP := WindowSlices.score_bernstein_tail hk hu hB (by positivity : 0 ≤ t/2)
  have hQ := WindowSlices.score_bernstein_tail hl hv hC (by positivity : 0 ≤ t/2)
  exact hh.trans (add_le_add hP hQ)

end Window.Location
