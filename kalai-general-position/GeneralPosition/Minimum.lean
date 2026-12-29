module

public import GeneralPosition.Port

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k c : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
    {Y : Finset (Point d)} {L : Family d r} {i : Fin r}

theorem Lists.minimum (h : f.Lists J Y L) (hi : i ∈ J) (hg : Y ⊆ f.X)
    (hf : f.Floor J Y c) :
    ∃ M, f.Lists J Y M ∧ Port f.X f.x c (M i) (f.strict (J.erase i) (Y \ M i)) := by
  let P := fun n : ℕ => ∃ M : Family d r, ∃ S, f.Lists J Y M ∧ Edge f.X f.x (M i) S ∧
    rowRank (S : Set (Point d)) = n
  have hp : ∃ n, P n := by
    obtain ⟨S,hs⟩ := h.edge i hi
    exact ⟨_,L,S,h,hs,rfl⟩
  obtain ⟨M,S,hm,hs,hn⟩ := Nat.find_spec hp
  refine ⟨M,hm,hs.port f.gp ?_ ?_ ?_⟩
  · exact hf.at_row hi (hm.remove hi) (hs.subset.trans (hm.sub i hi))
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs.subset h')) sdiff_subset hs.left
  · exact (filter_subset ..).trans (sdiff_subset_sdiff hg Subset.rfl)
  intro u hu B hb V he
  obtain ⟨hu,M',hl⟩ := mem_filter.mp hu
  have hby := hb.trans (insert_subset (mem_sdiff.mp hu).1 (hm.sub i hi))
  have hle : (Y \ M i).erase u ⊆ Y \ B := by
    intro y hy
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨hy,fun h => (mem_insert.mp (hb h)).elim hn hm⟩
  rw [hn]
  exact Nat.find_min' hp ⟨_,V,hl.add hby hle he,by simpa using he,rfl⟩

end
end Cascade.Failure
