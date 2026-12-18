module
public import EK.SliceClosure
public import EK.Summation
public import EK.Cover
@[expose] public section

/-! The uniform threshold for Erdős–Kleitman minimum saturation
under block symmetry. The auxiliary estimates are proved in the imports. -/

open Finset
namespace EK
namespace SliceProof
open scoped Classical

theorem exceptional_limit : ExceptionalLimit := by
  intro L
  obtain ⟨R,hR⟩ := poly_absorb L
  refine ⟨max R (1000000000000000 + 100000*L),?_⟩
  intro r hr V _ _ P F hl hv
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hr
  have h₂ : 10000000 ≤ r := by omega
  refine assemble _ (by omega) (hR r h₀)
    (fun ⟨U,j,i⟩ => gate P F (r/30) U j {i} ∅ ∅)
    (fun ⟨U,j,K⟩ => gate P F (60*(r/30)) U j K ∅ ∅)
    (fun ⟨U,j,i⟩ => gate P F (999*r/1000) U j ∅ {i} ∅)
    (fun ⟨U,j,i,k⟩ => gate P F (101*r/100) U j {k} {i} ∅)
    (fun ⟨U,j,i,D⟩ => gate P F (25*r/10) U j ∅ {i} D)
    (fun ⟨_,_,_⟩ => cost h₂ hl hv _ _ _ _ _ _)
    (fun ⟨_,_,_⟩ => cost h₂ hl hv _ _ _ _ _ _)
    (fun ⟨_,_,_⟩ => cost h₂ hl hv _ _ _ _ _ _)
    (fun ⟨_,_,_,_⟩ => cost h₂ hl hv _ _ _ _ _ _)
    (fun ⟨_,_,_,_⟩ => cost h₂ hl hv _ _ _ _ _ _) ?_
  intro s hs
  obtain ⟨ho,hn⟩ := mem_filter.mp hs
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp ho
  have hm := (mem_sdiff.mp (mem_product.mp hp).1).2
  let U := univ.filter (high P s)
  have hu (i) : high P s i ↔ i ∈ U := by simp [U]
  have hne : U.Nonempty := by
    by_contra he
    apply hnot
    refine mem_cell.mpr ⟨trivial,?_⟩
    intro i _
    rw [hu,not_nonempty_iff_eq_empty.mp he]
  obtain ⟨j,hj⟩ := hne
  have hh (i) (hi : i ∈ U) : (P.B i).card ≤ 2*count P s.1 i := by
    have h := (hu i).mpr hi
    unfold high at h
    omega
  have ne (i) (hi : i ∉ U) : i ≠ j := fun e => hi (e ▸ hj)
  rcases dispatch h₁ hl hv hm hj hh hn with ⟨h,i,hi,hs⟩ | ⟨K,hk,h⟩ |
    ⟨h,i,hi,hs⟩ | ⟨i,k,hi,ht,h⟩ | ⟨i,hi,ht,D,hd,h⟩
  · refine Or.inl ⟨U,j,i,h,entry h₂ hl hv hm hu hj (gain_a h₂ hl (ne i hi)) ?_
      (by simp) (by simp)⟩
    simpa using hs
  · have hjk : j ∉ K := fun h' => (h j h').1 hj
    refine Or.inr (Or.inl ⟨U,j,K,hk,entry h₂ hl hv hm hu hj (gain_b h₂ hl hk hjk)
      (fun i hi _ => (h i hi).2) (by simp) (by simp)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨U,j,i,h,entry h₂ hl hv hm hu hj (gain_c h₂ hl (ne i hi))
      (by simp) ?_ (by simp)⟩))
    simpa using hs
  · have hkj : k ≠ j := by
      rcases h with ⟨rfl,_⟩ | ⟨_,hk,_⟩
      · exact ne _ hi
      · exact ne _ hk
    have he : i ≠ k ∨ 11*r ≤ 10*(P.B i).card := h.elim (fun e => .inr e.2) (fun e => .inl e.1)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(U,j,i,k),entry h₂ hl hv hm hu hj
      (gain_d h₂ hl (ne i hi) hkj he) ?_ (by simpa using ht) (by simp)⟩)))
    intro a ha ha'
    obtain rfl := mem_singleton.mp ha
    exact (h.resolve_left (fun e => ha' (mem_singleton.mpr e.1.symm))).2.2
  · have hjd : j ∉ D := fun hj' => (h j hj').2.1 rfl
    have hid : i ∉ D := fun hi' => hi (h i hi').1
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(U,j,i,D),entry h₂ hl hv hm hu hj
      (gain_e h₂ hl (ne i hi) hd hjd hid) (by simp) (by simpa using ht)
      (fun k hk => ⟨(h k hk).1,(h k hk).2.2⟩)⟩)))

end SliceProof

theorem slice_limit : SliceLimit := SliceProof.slice_of_exceptional SliceProof.exceptional_limit

/-- Density bound, both equality cases and the exact majority-only threshold. -/
theorem symmetric_threshold : Main := main_of_limits slice_limit packing_limit

end EK
