module

public import Duchi.Base

@[expose] public section

/-! Equality-pattern expansions through five draws. Each application of extend
chooses an old label or the next fresh representative. The coefficients
are falling factorials, including when two input operators coincide. -/

noncomputable section
namespace Duchi
open Equiv Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 4000000

lemma count1 (f : List ι → ℝ) (a : ι) :
    (Fintype.card (Perm ι) : ℝ) * iid 1 f =
      (Fintype.card ι : ℝ) * (shuffle [a] f) := by
  rw [start]
  rw [Duchi.extend f 0 [] ∅ a (by simp [*]) (by simp)]
  simp [*]
  simp only [finish]
  simp

lemma count2 (f : List ι → ℝ) (a b : ι)
    (hab : a ≠ b) :
    (Fintype.card (Perm ι) : ℝ) * iid 2 f =
      (Fintype.card ι : ℝ) * (shuffle [a, a] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (shuffle [a, b] f) := by
  rw [start]
  rw [Duchi.extend f 1 [] ∅ a (by simp [*]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  simp only [finish]
  ring

lemma count3 (f : List ι → ℝ) (a b c : ι)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm ι) : ℝ) * iid 3 f =
      (Fintype.card ι : ℝ) * (shuffle [a, a, a] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (shuffle [a, a, b] f +
        shuffle [a, b, a] f +
        shuffle [a, b, b] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * (shuffle [a, b, c] f) := by
  rw [start]
  rw [Duchi.extend f 2 [] ∅ a (by simp [*]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  simp only [finish]
  ring

lemma count4 (f : List ι → ℝ) (a b c d : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm ι) : ℝ) * iid 4 f =
      (Fintype.card ι : ℝ) * (shuffle [a, a, a, a] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (shuffle [a, a, a, b] f +
        shuffle [a, a, b, a] f +
        shuffle [a, a, b, b] f +
        shuffle [a, b, a, a] f +
        shuffle [a, b, a, b] f +
        shuffle [a, b, b, a] f +
        shuffle [a, b, b, b] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * (shuffle [a, a, b, c] f +
        shuffle [a, b, a, c] f +
        shuffle [a, b, b, c] f +
        shuffle [a, b, c, a] f +
        shuffle [a, b, c, b] f +
        shuffle [a, b, c, c] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * ((Fintype.card ι : ℝ) - 3) * (shuffle [a, b, c, d] f) := by
  rw [start]
  rw [Duchi.extend f 3 [] ∅ a (by simp [*]) (by simp)]
  simp [*]
  rw [Duchi.extend f 2 [a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, a] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  simp only [finish]
  ring

lemma count5 (f : List ι → ℝ) (a b c d e : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (Fintype.card (Perm ι) : ℝ) * iid 5 f =
      (Fintype.card ι : ℝ) * (shuffle [a, a, a, a, a] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (shuffle [a, a, a, a, b] f +
        shuffle [a, a, a, b, a] f +
        shuffle [a, a, a, b, b] f +
        shuffle [a, a, b, a, a] f +
        shuffle [a, a, b, a, b] f +
        shuffle [a, a, b, b, a] f +
        shuffle [a, a, b, b, b] f +
        shuffle [a, b, a, a, a] f +
        shuffle [a, b, a, a, b] f +
        shuffle [a, b, a, b, a] f +
        shuffle [a, b, a, b, b] f +
        shuffle [a, b, b, a, a] f +
        shuffle [a, b, b, a, b] f +
        shuffle [a, b, b, b, a] f +
        shuffle [a, b, b, b, b] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * (shuffle [a, a, a, b, c] f +
        shuffle [a, a, b, a, c] f +
        shuffle [a, a, b, b, c] f +
        shuffle [a, a, b, c, a] f +
        shuffle [a, a, b, c, b] f +
        shuffle [a, a, b, c, c] f +
        shuffle [a, b, a, a, c] f +
        shuffle [a, b, a, b, c] f +
        shuffle [a, b, a, c, a] f +
        shuffle [a, b, a, c, b] f +
        shuffle [a, b, a, c, c] f +
        shuffle [a, b, b, a, c] f +
        shuffle [a, b, b, b, c] f +
        shuffle [a, b, b, c, a] f +
        shuffle [a, b, b, c, b] f +
        shuffle [a, b, b, c, c] f +
        shuffle [a, b, c, a, a] f +
        shuffle [a, b, c, a, b] f +
        shuffle [a, b, c, a, c] f +
        shuffle [a, b, c, b, a] f +
        shuffle [a, b, c, b, b] f +
        shuffle [a, b, c, b, c] f +
        shuffle [a, b, c, c, a] f +
        shuffle [a, b, c, c, b] f +
        shuffle [a, b, c, c, c] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * ((Fintype.card ι : ℝ) - 3) * (shuffle [a, a, b, c, d] f +
        shuffle [a, b, a, c, d] f +
        shuffle [a, b, b, c, d] f +
        shuffle [a, b, c, a, d] f +
        shuffle [a, b, c, b, d] f +
        shuffle [a, b, c, c, d] f +
        shuffle [a, b, c, d, a] f +
        shuffle [a, b, c, d, b] f +
        shuffle [a, b, c, d, c] f +
        shuffle [a, b, c, d, d] f) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) * ((Fintype.card ι : ℝ) - 3) * ((Fintype.card ι : ℝ) - 4) * (shuffle [a, b, c, d, e] f) := by
  rw [start]
  rw [Duchi.extend f 4 [] ∅ a (by simp [*]) (by simp)]
  simp [*]
  rw [Duchi.extend f 3 [a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 2 [a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 2 [a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, b, a] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, b, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 1 [a, b, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, a, a] {a} b (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, b, a] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, b, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, a, b, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, a, a] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, a, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, a, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, b, a] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, b, b] {a, b} c (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, b, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, c, a] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, c, b] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, c, c] {a, b, c} d (by simp [*, ne_comm]) (by simp)]
  simp [*]
  rw [Duchi.extend f 0 [a, b, c, d] {a, b, c, d} e (by simp [*, ne_comm]) (by simp)]
  simp [*]
  simp only [finish]
  ring

end Duchi
