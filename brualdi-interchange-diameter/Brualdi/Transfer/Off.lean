module

public import Brualdi.Transfer.Request

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {A R X : Type} [Fintype A] [DecidableEq A] [Fintype R] [Fintype X]
    {Ω : X → Type} [∀ x, Fintype (Ω x)]

omit [DecidableEq A] in
private lemma sum_on_support (D : Finset A) (g : A → ℝ)
    (h : ∀ a, a ∉ D → g a = 0) : (∑ a, g a) = ∑ a : D, g a := by
  rw [univ_eq_attach, sum_attach]
  exact (sum_subset (subset_univ D) (fun a _ => h a)).symm

/-- Only coordinates available to some request need to enter the rounding
error. Supplies on other coordinates never cause a positive deficit. -/
theorem choose_on (req : R → Finset A) (w : R → ℝ)
    (p : ∀ x, Ω x → ℝ) (sup : ∀ x, Ω x → Finset A)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x o, 0 ≤ p x o) (hn : ∀ x, ∑ o, p x o = 1)
    (he : ∀ a, (∑ i, if a ∈ req i then w i else 0) =
      ∑ x, ∑ o, if a ∈ sup x o then p x o else 0)
    (D : Finset A) (hd : ∀ i, req i ⊆ D) :
    ∃ (S : Finset R) (f : ∀ x, Ω x), (∀ x, 0 < p x (f x)) ∧
      (∑ i, w i) - Real.sqrt (D.card *
        (2 * ∑ a, ∑ i, if a ∈ req i then w i else 0)) / 2 ≤
      (S.card : ℝ) - ∑ a, max (((S.filter fun i => a ∈ req i).card : ℝ) -
        ((univ.filter fun x => a ∈ sup x (f x)).card : ℝ)) 0 := by
  let restrict (s : Finset A) : Finset D := univ.filter fun a : D => a.val ∈ s
  have mem (s : Finset A) (a : D) : a ∈ restrict s ↔ a.val ∈ s := by simp [restrict]
  have he' (a : D) : (∑ i, if a ∈ restrict (req i) then w i else 0) =
      ∑ x, ∑ o, if a ∈ restrict (sup x o) then p x o else 0 := by
    simpa only [mem] using he a
  obtain ⟨S, f, hf, h⟩ := choose_requests (fun i => restrict (req i)) w p
    (fun x o => restrict (sup x o)) hw hp hn he'
  refine ⟨S, f, hf, ?_⟩
  have outside (a : A) (ha : a ∉ D) (i : R) : a ∉ req i := fun hi => ha (hd i hi)
  rw [sum_on_support D (fun a => ∑ i, if a ∈ req i then w i else 0)
    (fun a ha => by simp [outside a ha])]
  rw [sum_on_support D (fun a => max (((S.filter fun i => a ∈ req i).card : ℝ) -
    ((univ.filter fun x => a ∈ sup x (f x)).card : ℝ)) 0)]
  · simpa only [mem, Fintype.card_coe] using h
  · intro a ha
    apply max_eq_right
    simp [outside a ha]

end BipartiteFeedback
