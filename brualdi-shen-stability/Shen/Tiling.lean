module

public import Shen.Skew

@[expose] public section
namespace BrualdiShen

variable {m n : ℕ} {A : Board m n}

/-- The unique opposite corner determines both mates. Swapping a column
preserves the row mate, hence negates every signed passage coordinate. -/
theorem Tiles.matching (h : Tiles A) :
    ∃ P : Matching A, ∀ i j, P.skew i j = 0 := by
  obtain ⟨T, ht, hu⟩ := h
  choose p hp using fun i x => (hu i x).exists
  let r := fun x i => (p i x).1
  let c := fun i x => (p i x).2
  have hr (i x) : (i, c i x) = p (r x i) x :=
    (hu _ _).unique (ht _ _ _ _ (hp i x)).2.2.2.2.2.2.1 (hp _ _)
  have hc (i x) : (r x i, x) = p i (c i x) :=
    (hu _ _).unique (ht _ _ _ _ (hp i x)).2.2.2.2.2.2.2 (hp _ _)
  let P : Matching A :=
    ⟨r, fun x i => congrArg Prod.fst (hr i x).symm,
      fun x i => (ht _ _ _ _ (hp i x)).2.2.2.1⟩
  refine ⟨P, fun i j => sum_zero_of_flip (P.weight i j) (c i)
    (fun x => congrArg Prod.snd (hc i x).symm) ?_⟩
  intro x
  have he : P.mate (c i x) i = P.mate x i := by exact (congrArg Prod.fst (hc i x)).symm
  have hf : A i (c i x) = -A i x := (ht _ _ _ _ (hp i x)).2.2.2.2.1
  simp only [Matching.weight, he, hf]
  split <;> simp

theorem tiles_iff_zero_skew (hA : Balanced A) :
    Tiles A ↔ ∃ P : Matching A, ∀ i j, P.skew i j = 0 :=
  ⟨Tiles.matching, fun ⟨P,h⟩ => P.tiles hA h⟩

/-- Opposite row pairs alone suffice because every row is balanced. -/
theorem tiles_of_row_pairs (hA : Balanced A) (r : Fin m → Fin m)
    (hr : Function.Involutive r) (hf : ∀ i x, A (r i) x = -A i x) : Tiles A := by
  let P : Matching A := ⟨fun _ => r, fun _ => hr, fun x i => hf i x⟩
  apply P.tiles hA
  intro i j
  by_cases h : r i = j <;> simp [Matching.skew, Matching.weight, P, h, hA.rows]

theorem Paired.tiles (hp : Paired A) (hA : Balanced A) : Tiles A := by
  obtain ⟨r,hr,_,hf⟩ := hp.1
  exact tiles_of_row_pairs hA r hr hf

theorem height_two (A : Board 2 n) (hA : Balanced A) : Tiles A := by
  let r : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  apply tiles_of_row_pairs hA r
  · intro i
    rcases cases2 i with rfl | rfl <;> rfl
  · intro i x
    have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by
      ext a
      simp [cases2 a]
    have hz := hA.cols x
    rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton] at hz
    rcases cases2 i with rfl | rfl
    · change A 1 x = -A 0 x
      omega
    · change A 0 x = -A 1 x
      omega

end BrualdiShen
