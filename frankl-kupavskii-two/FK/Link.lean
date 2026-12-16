module

public import FK.Basic
public import EMC.Induction

@[expose] public section

open Finset UniformEMC
namespace FK

variable {m k : ℕ} {F : Finset (Finset (Fin (m+1)))} {G D : Finset (Finset (Fin m))}

/-- The link members avoiding a fixed deletion member form an intersecting family. -/
theorem link_avoid (h : Admissible k F) (hm : 3*k ≤ m) (hs : Shifted F)
    (hg : ∀ T, T ∈ G ↔ T.map Fin.castSuccEmb ∈ F)
    (hd : ∀ T, T ∈ D ↔ insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F)
    {Y : Finset (Fin m)} (hy : Y ∈ G) :
    ∀ X ∈ D, ∀ Z ∈ D, Disjoint X Y → Disjoint Z Y → ¬ Disjoint X Z := by
  intro X hx Z hz dxy dzy dxz
  let A := insert (Fin.last m) (X.map Fin.castSuccEmb)
  let B := Y.map Fin.castSuccEmb
  let C := insert (Fin.last m) (Z.map Fin.castSuccEmb)
  have ha : A ∈ F := (hd X).mp hx
  have hb : B ∈ F := (hg Y).mp hy
  have hc : C ∈ F := (hd Z).mp hz
  have small : (A ∪ B ∪ C).card < (univ : Finset (Fin (m+1))).card := by
    rw [card_univ, Fintype.card_fin]
    calc
      _ ≤ (A.card + B.card) + C.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ < m + 1 := by rw [h.uniform _ ha, h.uniform _ hb, h.uniform _ hc]; omega
  obtain ⟨a, _, free⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_union, not_or] at free
  have last : Fin.last m ∈ C := mem_insert_self _ _
  have lt : a < Fin.last m :=
    lt_of_le_of_ne (Fin.le_last a) (fun e => free.2 (e.symm ▸ last))
  have shifted := hs C hc _ _ lt last free.2
  rw [show C.erase (Fin.last m) = Z.map Fin.castSuccEmb from
    erase_insert (last_notMem_map Z)] at shifted
  refine h.noThree ⟨_, shifted, A, ha, B, hb, ?_, ?_, ?_⟩
  · exact disjoint_insert_left.mpr ⟨free.1.1, disjoint_insert_right.mpr
      ⟨last_notMem_map Z, (disjoint_map _).mpr dxz.symm⟩⟩
  · exact disjoint_insert_left.mpr ⟨free.1.2, (disjoint_map _).mpr dzy⟩
  · exact disjoint_insert_left.mpr ⟨last_notMem_map Y, (disjoint_map _).mpr dxy⟩

end FK
