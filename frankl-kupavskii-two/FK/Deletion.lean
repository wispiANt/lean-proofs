module

public import FK.Basic
public import EMC.Induction

@[expose] public section

open Finset UniformEMC
namespace FK

variable {m k : ℕ} {F : Finset (Finset (Fin (m+1)))} {G : Finset (Finset (Fin m))}

/-- Shift a witness off the last point while keeping it disjoint from a prescribed set. -/
private theorem avoid_last (h : Admissible k F) (hm : 3*k ≤ m) (hs : Shifted F)
    (hg : ∀ T, T ∈ G ↔ T.map Fin.castSuccEmb ∈ F)
    {X T : Finset (Fin (m+1))} (hx : X ∈ F) (ht : T.card ≤ k) (hd : Disjoint X T) :
    ∃ Y ∈ G, Disjoint (Y.map Fin.castSuccEmb) T := by
  by_cases hl : Fin.last m ∈ X
  · have small : (X ∪ T).card < (univ : Finset (Fin (m+1))).card := by
      rw [card_univ, Fintype.card_fin]
      have := card_union_le X T
      have := h.uniform X hx
      omega
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card small
    rw [mem_union, not_or] at ha
    have al : a < Fin.last m := lt_of_le_of_ne (Fin.le_last a)
      (fun eq => ha.1 (eq.symm ▸ hl))
    have hnew := hs _ hx _ _ al hl ha.1
    obtain ⟨Y,hy⟩ := exists_map_eq
      (show Fin.last m ∉ insert a (X.erase (Fin.last m)) by simp [al.ne'])
    refine ⟨Y,(hg Y).mpr (hy.symm ▸ hnew), ?_⟩
    rw [hy, disjoint_insert_left]
    exact ⟨ha.2,hd.mono_left (erase_subset _ _)⟩
  · obtain ⟨Y,rfl⟩ := exists_map_eq hl
    exact ⟨Y,(hg Y).mpr hx,hd⟩

/-- Deleting the last point of a shifted family preserves admissibility. -/
theorem Admissible.deletion (h : Admissible k F) (hk : 2 ≤ k) (hm : 3*k ≤ m)
    (hs : Shifted F) (hg : ∀ T, T ∈ G ↔ T.map Fin.castSuccEmb ∈ F) :
    Admissible k G := by
  have hu : ∀ X ∈ G, X.card = k := by
    intro X hx
    simpa using h.uniform _ ((hg X).mp hx)
  refine ⟨hu, ?_, ?_, ?_⟩
  · rintro ⟨X,hx,Y,hy,Z,hz,d,e,f⟩
    exact h.noThree ⟨_,(hg X).mp hx,_,(hg Y).mp hy,_,(hg Z).mp hz,
      (disjoint_map _).mpr d,(disjoint_map _).mpr e,(disjoint_map _).mpr f⟩
  · obtain ⟨X,hx,Y,hy,d⟩ := h.two
    obtain ⟨A,ha,da⟩ := avoid_last h hm hs hg hx (h.uniform Y hy).le d
    obtain ⟨B,hb,db⟩ := avoid_last h hm hs hg hy (by rw [card_map,hu A ha]) da.symm
    exact ⟨A,ha,B,hb,(disjoint_map _).mp db.symm⟩
  · intro T ht
    obtain ⟨X,hx,d⟩ := h.escape (T.map Fin.castSuccEmb) (by rwa [card_map])
    obtain ⟨A,ha,da⟩ := avoid_last h hm hs hg hx (by rw [card_map]; exact ht.trans hk) d
    exact ⟨A,ha,(disjoint_map _).mp da⟩

end FK
