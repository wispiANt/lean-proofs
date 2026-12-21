module

public import DebSokal.OrderThree.Gaps
public import DebSokal.Foundation.ZeroBlock

/-!
# Minors through order three for positive weights

Combine the entry, pair and triple results with the zero-block criterion. For each minor
of size at most three the determinant is nonnegative and is positive exactly when each
selected column is at most its paired row.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles Peel
variable {s : ℕ → ℝ} {i j k a b c : ℕ}

lemma strict (hs : ∀ i, 0 < s i) {n : ℕ} (hn : n ≤ 3) (r c : Fin n → ℕ)
    (hr : StrictMono r) (hc : StrictMono c) (he : ∀ i, c i ≤ r i) :
    0 < Triangles.det (family s) r c := by
  match n with
  | 0 => simp [Triangles.det]
  | 1 =>
    simpa only [Triangles.det,Matrix.det_fin_one,Matrix.of_apply,entry] using pos hs (he 0)
  | 2 =>
    have t := pair_pos hs (hc (show (0:Fin 2)<1 by decide)) (hr (by decide)) (he 0) (he 1)
    simp only [Triangles.det,Matrix.det_fin_two,Matrix.of_apply]
    simpa only [pair,entry] using t
  | 3 =>
    have t := (complete hs (hc (show (0:Fin 3)<1 by decide)) (hc (show (1:Fin 3)<2 by decide))
      (hr (show (0:Fin 3)<1 by decide)) (hr (show (1:Fin 3)<2 by decide))).2 (he 0) (he 1) (he 2)
    simp only [Triangles.det,Matrix.det_fin_three,Matrix.of_apply]
    simp only [minor,det,entry] at t
    linarith only [t]
  | _+4 => omega

theorem varying {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {n : ℕ} (hn : n ≤ 3)
    (r c : Fin n → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ Triangles.det (family s) r c ∧
      (0 < Triangles.det (family s) r c ↔ ∀ i, c i ≤ r i) := by
  by_cases e : ∀ i, c i ≤ r i
  · have t := strict hs hn r c hr hc e
    exact ⟨t.le,iff_of_true t e⟩
  have t : Triangles.det (family s) r c = 0 := by
    push Not at e
    obtain ⟨p,hp⟩ := e
    apply Deb.gap_zero _ p
    intro i j hi hj
    exact vanishing s ((hr.monotone hi).trans_lt (hp.trans_le (hc.monotone hj)))
  simp [t,e]

end DebSokal.Three
