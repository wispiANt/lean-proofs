module

public import Joined.Recover.StarResidual

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- A natural-number representation of a right-shifted family. -/
def starMirror (n : ℕ) (S : Finset ℕ) : Row n :=
  liftReal (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding S

theorem mem_starMirror {n : ℕ} {S : Finset ℕ} {x : Fin n} :
    x ∈ starMirror n S ↔ x.rev.val ∈ S := by
  unfold starMirror liftReal
  simp only [mem_map, realLabels, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, h⟩
    have hh : Fin.rev i = x := h
    rw [← hh, Fin.rev_rev]
    exact hi
  · intro h
    exact ⟨Fin.rev x, h, Fin.rev_rev x⟩

theorem starMirror_val {n y : ℕ} (hy : y < n) (S : Finset ℕ) :
    (Fin.rev ⟨y,hy⟩ : Fin n) ∈ starMirror n S ↔ y ∈ S := by
  rw [mem_starMirror, Fin.rev_rev]

theorem values_realLabels {n : ℕ} {V : Finset ℕ} (hV : V ⊆ range n) :
    (realLabels n V).map Fin.valEmbedding = V := by
  ext x
  simp only [mem_map, realLabels, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x,mem_range.mp (hV hx)⟩,hx,rfl⟩⟩

theorem starMirror_card {n : ℕ} {V : Finset ℕ} (hV : V ⊆ range n) :
    (starMirror n V).card = V.card := by
  unfold starMirror liftReal
  rw [card_map, ← (show ((realLabels n V).map Fin.valEmbedding).card = _ from card_map _), values_realLabels hV]

theorem starMirror_insert {n x : ℕ} (hx : x < n) (A : Finset ℕ) :
    starMirror n (insert x A) = insert (Fin.rev ⟨x,hx⟩) (starMirror n A) := by
  ext y
  simp only [mem_starMirror, mem_insert]
  exact or_congr
    ⟨fun h => by
      have hh : Fin.rev y = ⟨x,hx⟩ := Fin.ext h
      rw [← hh, Fin.rev_rev],
      fun h => by rw [h, Fin.rev_rev]⟩ Iff.rfl

theorem starMirror_erase {n x : ℕ} (hx : x < n) (A : Finset ℕ) :
    starMirror n (A.erase x) = (starMirror n A).erase (Fin.rev ⟨x,hx⟩) := by
  ext y
  simp only [mem_starMirror, mem_erase]
  exact and_congr
    (not_congr ⟨fun h => by
      have hh : Fin.rev y = ⟨x,hx⟩ := Fin.ext h
      rw [← hh, Fin.rev_rev],
      fun h => by rw [h, Fin.rev_rev]⟩) Iff.rfl

theorem starMirror_subset {n : ℕ} {U V : Finset ℕ} (h : U ⊆ V) :
    starMirror n U ⊆ starMirror n V := fun _ hx => mem_starMirror.mpr (h (mem_starMirror.mp hx))

theorem avg_starMirror {n k : ℕ} {V : Finset ℕ} (hV : V ⊆ range n) (f : Row n → ℝ) :
    avg V k (fun A => f (starMirror n A)) = expectation ((starMirror n V).powersetCard k) f := by
  calc
    _ = avg ((realLabels n V).map Fin.valEmbedding) k (fun A => f (starMirror n A)) := by
      rw [values_realLabels hV]
    _ = _ := avg_indexed _ _ f

theorem starMirror_left {n : ℕ} {D : Family n} (hShift : Shifted D)
    {S : Finset ℕ} {x y : ℕ}
    (hS : S ⊆ range n) (hD : starMirror n S ∈ D)
    (hx : x ∈ S) (hy : y < x) (hyS : y ∉ S) :
    starMirror n (insert y (S.erase x)) ∈ D := by
  have hxn := mem_range.mp (hS hx)
  have hyn := hy.trans hxn
  rw [starMirror_insert hyn, starMirror_erase hxn]
  exact hShift _ _ _ hD ((starMirror_val hxn S).mpr hx)
    (fun hh => hyS ((starMirror_val hyn S).mp hh))
    (Fin.rev_lt_rev.mpr hy)

end Window.Recover
