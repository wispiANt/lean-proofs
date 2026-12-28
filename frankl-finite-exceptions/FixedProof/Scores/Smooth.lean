module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Moments
public import Joined.LastTools.Slice
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Scores.ProdB
public import Joined.LastTools.SlicePair

@[expose] public section

/-!
# Smooth functions of a linear score are soft

`d` is a score, centred on each side (the paper: `d = c / √m`), `Q` bounds its square sums. `g` has a bounded first derivative and a bounded
second derivative, in the form of the two inequalities that are used.
-/

open Finset LastTools
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B κ e : ℤ}

/-- permuting positions does not change means -/
theorem perm_inv (π : Equiv.Perm (Fin U.card)) (F : Od U → ℝ) : 𝔼 w : Od U, F (π.trans w) = 𝔼 w : Od U, F w :=
  Fintype.expect_equiv (Equiv.mk (fun w : Od U => π.trans w) (fun w => π.symm.trans w) (fun w => by ext; simp) (fun w => by ext; simp)) _ _
    fun _ => rfl

theorem im_perm (w : Od U) (π : Equiv.Perm (Fin U.card)) {P : Finset (Fin U.card)} (hπ : ∀ i, π i ∈ P ↔ i ∈ P) : Od.im (π.trans w) P = w.im P := by
  ext x
  simp only [Od.im, mem_image, Equiv.trans_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨π i, (hπ i).2 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨π.symm i, by rw [← hπ]; simpa using hi, by simp⟩

/-- the label at a position is a uniform label of the block that contains the position -/
theorem expect_pos {P S : Finset (Fin U.card)} (hPS : P = S ∨ Disjoint P S) {i : Fin U.card} (hi : i ∈ S) (F : Finset α → α → ℝ) :
    𝔼 w : Od U, F (w.im P) (w i) = 𝔼 w : Od U, 𝔼 x ∈ w.im S, F (w.im P) x := by
  have e1 : ∀ w : Od U, 𝔼 x ∈ w.im S, F (w.im P) x = 𝔼 k ∈ S, F (w.im P) (w k) := by
    intro w
    simp only [expect_eq_sum_div_card]
    rw [w.card_im, Od.im, sum_image fun a _ b _ h => w.inj h]
  simp only [e1]
  rw [expect_comm]
  rw [← expect_const ⟨i, hi⟩ (𝔼 w : Od U, F (w.im P) (w i))]
  refine expect_congr rfl fun k hk => ?_
  have sw : ∀ x, Equiv.swap i k x ∈ P ↔ x ∈ P := by
    intro x
    have hik : i ∈ P ↔ k ∈ P := by
      rcases hPS with rfl | h
      · exact ⟨fun _ => hk, fun _ => hi⟩
      · exact ⟨fun h' => absurd hi (disjoint_left.1 h h'), fun h' => absurd hk (disjoint_left.1 h h')⟩
    by_cases h1 : x = i
    · subst h1; rw [Equiv.swap_apply_left]; exact hik.symm
    · by_cases h2 : x = k
      · subst h2; rw [Equiv.swap_apply_right]; exact hik
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [← perm_inv (Equiv.swap i k) fun w => F (w.im P) (w i)]
  refine expect_congr rfl fun w _ => ?_
  rw [im_perm w _ sw]; simp

/-- a row loses a uniform inside label and gets a uniform outside label -/
theorem step_law {P : Finset (Fin U.card)} {S : Finset (Fin V.card)} {i : Fin U.card} {k : Fin V.card} (hi : i ∈ P) (hk : k ∉ S)
    (Φ : Finset α → Finset α → α → α → ℝ) :
    E2 U V (fun w w' => Φ (w.im P) (w'.im S) (w i) (w' k)) =
      E2 U V fun w w' => 𝔼 x ∈ w.im P, 𝔼 y ∈ w'.im Sᶜ, Φ (w.im P) (w'.im S) x y := by
  have a1 : E2 U V (fun w w' => Φ (w.im P) (w'.im S) (w i) (w' k)) = E2 U V fun w w' => 𝔼 y ∈ w'.im Sᶜ, Φ (w.im P) (w'.im S) (w i) y := by
    unfold E2
    exact expect_congr rfl fun w _ => expect_pos (.inr disjoint_compl_right) (mem_compl.2 hk) fun Y y => Φ (w.im P) Y (w i) y
  rw [a1, E2_comm, E2_comm]
  exact expect_congr rfl fun w' _ => expect_pos (.inl rfl) hi fun X x => 𝔼 y ∈ w'.im Sᶜ, Φ X (w'.im S) x y

/-- one step of the chain in terms of labels -/
theorem step_sets (w : Od U) (w' : Od V) {j : ℤ} {i : Fin U.card} {k : Fin V.card} (hi : (i : ℤ) = κ + j - 1) (hk : (k : ℤ) = e - j) :
    w.im (pI U κ (j - 1)) = (w.im (pI U κ j)).erase (w i) ∧ w'.im (pO V e (j - 1)) = insert (w' k : α) (w'.im (pO V e j)) := by
  constructor
  · have : pI U κ (j - 1) = (pI U κ j).erase i := by
      ext x; simp only [pI, mem_iv, mem_erase, ne_eq, Fin.ext_iff]; omega
    rw [this, Od.im, Od.im, image_erase w.inj]
  · have : pO V e (j - 1) = insert k (pO V e j) := by
      ext x; simp only [pO, mem_iv, mem_insert, Fin.ext_iff]; omega
    rw [this, Od.im, Od.im, image_insert]

end Last
