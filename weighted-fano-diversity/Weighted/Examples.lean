module

public import Weighted.RankThree

@[expose] public section
open Finset
namespace Weighted

def fano : Family 7 :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}

def projectiveSix : Family 6 :=
  {{0,1,2},{0,1,3},{0,2,4},{0,3,5},{0,4,5},
   {1,2,5},{1,3,4},{1,4,5},{2,3,4},{2,3,5}}

variable {m n r b : ℕ} {H : Family m}

def relabel (e : Fin m ↪ Fin n) (H : Family m) :=
  H.image (fun T => T.map e)

theorem relabel_design (e : Fin m ↪ Fin n)
    (size : ∀ T ∈ H, #T = 3) (meet : Cross H H) (num : #H = b)
    (pos : 0 < m) (reg : ∀ i, deg H i = r) :
    (∀ T ∈ relabel e H, #T = 3) ∧ Cross (relabel e H) (relabel e H) ∧
    #(relabel e H) = b ∧ delta (relabel e H) = r := by
  have inj : Function.Injective (fun T : PointSet m => T.map e) := map_injective _
  refine ⟨?_,?_,(card_image_of_injective H inj).trans num,?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    rw [card_map,size U hu]
  · intro T ht U hu
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
    exact fun d => meet _ hv _ hw (disjoint_map _ |>.mp d)
  apply regular_delta (S := univ.map e)
  · intro i hi
    obtain ⟨T,ht,it⟩ := mem_biUnion.mp hi
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    exact map_subset_map.mpr (subset_univ U) it
  · exact ⟨e ⟨0,pos⟩,mem_map.mpr ⟨_,mem_univ _,rfl⟩⟩
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_map.mp hj
  unfold deg relabel
  rw [filter_image]
  simp only [mem_map',card_image_of_injective _ inj]
  exact reg i

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem exists_plane (hn : 7 ≤ n) : ∃ H : Family n, Plane H := by
  obtain ⟨s,h,b,d⟩ := relabel_design (H := fano) (r := 3) (b := 7)
    (Fin.castLEEmb hn) (by decide +kernel) (by unfold Cross; decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
  have c := rank_three_classify hn (C := 2) (by norm_num) (by norm_num) s h
    (by rw [score,b,d]; norm_num)
  exact ⟨_,c.resolve_right (by norm_num)⟩

theorem exists_six (hn : 7 ≤ n) :
    ∃ H : Family n, (∀ T ∈ H, #T = 3) ∧ Cross H H ∧ Six H ∧ score (3/2) H = 5/2 := by
  obtain ⟨s,h,b,d⟩ := relabel_design (H := projectiveSix) (r := 5) (b := 10)
    (Fin.castLEEmb (by omega : 6 ≤ n)) (by decide +kernel) (by unfold Cross; decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
  have c := rank_three_classify hn (C := 3/2) le_rfl (by norm_num) s h
    (by rw [score,b,d]; norm_num)
  refine ⟨_,s,h,(c.resolve_left ?_).2,by rw [score,b,d]; norm_num⟩
  intro p
  have := p.lines
  omega
end Weighted
