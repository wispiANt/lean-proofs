module

public import Joined.First45.Cover
public import Joined.Recover.StarCover

@[expose] public section

open Finset LastStretch One31

namespace Window.Recover

def realLabels (q : ℕ) (A : Finset ℕ) : Finset (Fin q) :=
  univ.filter fun i => i.val ∈ A

def liftReal {q n : ℕ} (e : Fin q ↪ Fin n) (A : Finset ℕ) : Row n :=
  (realLabels q A).map e

private theorem realLabels_shift {q x y : ℕ} {A : Finset ℕ} (hx : x < q) (hy : y < q) :
    realLabels q (insert y (A.erase x)) =
      insert (⟨y, hy⟩ : Fin q) ((realLabels q A).erase (⟨x, hx⟩ : Fin q)) := by
  ext z
  simp [realLabels, Fin.ext_iff]

/-- The padded partition step of §8. Label the remaining real population
in descending order and apply first45's covering form of the partition lemma. -/
theorem star_residual_partition (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 1 ≤ a.t) (htn : a.t ≤ a.n)
    (b s q : ℕ) (hr : b + 1 + s = a.r) (hs : 2 ≤ s)
    (hd : 1 ≤ a.d) (hq : a.d ≤ q) (hpad : q ≤ s * a.d)
    (A : Fin (b + 1) → Row a.n) (hA : ∀ i, A i ∈ D)
    (hmarks : ∀ i : Fin (b + 1), ∀ x : Fin a.n, x.val = a.t - 1 + i.val → x ∈ A i)
    (e : Fin q ↪ Fin a.n) (he : StrictAnti e)
    (hout : ∀ x : Fin a.n, a.t + b ≤ x.val → (∃ i, x ∈ A i) ∨ ∃ j, e j = x)
    (hmiss : avg (range q) a.d (ng (fun Q => liftReal e Q ∈ D)) ≤ 0.05)
    (hlink : 6 * avg (range q) a.d (ng (fun Q => liftReal e Q ∈ D)) ≤
      1 - avg (range (q - 1)) (a.d - 1)
        (fun Q => ng (fun S => liftReal e S ∈ D) (insert (q - 1) Q))) :
    False := by
  have hshifted :
      ∀ U ⊆ range q, U.card = a.d → liftReal e U ∈ D →
        ∀ x ∈ U, ∀ y < x, y ∉ U → liftReal e (insert y (U.erase x)) ∈ D := by
    intro U hU _ hUD x hx y hy hyU
    have hxq := mem_range.mp (hU hx)
    have hyq := hy.trans hxq
    let i : Fin q := ⟨x, hxq⟩
    let j : Fin q := ⟨y, hyq⟩
    have hi : i ∈ realLabels q U := by simpa [realLabels, i] using hx
    have hj : j ∉ realLabels q U := by simpa [realLabels, j] using hyU
    have hright := hShift (liftReal e U) (e i) (e j) hUD (mem_map_of_mem e hi)
      (by simpa [liftReal] using hj) (he (show j < i from hy))
    simpa only [liftReal, realLabels_shift hxq hyq, map_insert, map_erase, rightShift,
      i, j] using hright
  obtain ⟨Q, hQ, hcov⟩ := First45.cover (fun U => liftReal e U ∈ D)
    hd hq hs hpad hshifted (hmiss.trans (by norm_num)) hlink
  refine star_cover_contradiction a D hAdm ht htn b s hr A (fun j => liftReal e (Q j))
    hA (fun j => (hQ j).2.2) hmarks ?_
  intro x hx
  rcases hout x hx with h | ⟨i, rfl⟩
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := hcov i.val i.isLt
    exact Or.inr ⟨j, mem_map_of_mem e (by simpa [realLabels] using hj)⟩

end Window.Recover
