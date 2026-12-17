module

public import KneserGrundy.Shadow
public import KneserGrundy.Reduction

@[expose] public section
namespace KneserGrundy
open Finset
variable {n r m : ℕ}

noncomputable def off (x : Fin n) : Fin (n-1) ↪ Fin n :=
  let e := equivFinOfCardEq (show (univ.erase x).card = n-1 by simp [card_erase_of_mem])
  e.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem off_range (x y : Fin n) : y ∈ Set.range (off x) ↔ y ≠ x := by
  let e := equivFinOfCardEq (show (univ.erase x).card = n-1 by simp [card_erase_of_mem])
  constructor
  · rintro ⟨i,rfl⟩
    exact (mem_erase.mp (e.symm i).property).1
  · intro h
    let t : ↥(univ.erase x) := ⟨y,mem_erase.mpr ⟨h,mem_univ _⟩⟩
    exact ⟨e t, show (e.symm (e t)).val = y by rw [e.symm_apply_apply]⟩

noncomputable def dropCenter (x : Fin n) (s : Finset (Fin n)) :=
  univ.filter fun i => off x i ∈ s

theorem off_map (x : Fin n) {s : Finset (Fin n)} (h : x ∉ s) :
    (dropCenter x s).map (off x) = s := by
  ext i
  simp only [mem_map,dropCenter,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact hj
  · intro hi
    obtain ⟨j,rfl⟩ := (off_range x i).mpr (fun he => h (he ▸ hi))
    exact ⟨j,hi,rfl⟩

def outIx (x : Fin n) (A : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :=
  I.filter fun i => x ∉ A i

noncomputable def outside (x : Fin n) (A : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :=
  (outIx x A I).image fun i => dropCenter x (A i)

def inside (x : Fin n) (A : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :=
  (I.filter fun i => x ∈ A i).image A

variable {x : Fin n} {A : Fin m → Finset (Fin n)} {I : Finset (Fin m)}

theorem outside_card (x : Fin n) (hA : Function.Injective A) (I : Finset (Fin m)) :
    #(outside x A I) = #(outIx x A I) := by
  apply card_image_iff.mpr
  intro i hi j hj he
  apply hA
  change dropCenter x (A i) = dropCenter x (A j) at he
  rw [← off_map x (mem_filter.mp hi).2,← off_map x (mem_filter.mp hj).2,he]

theorem inside_card (x : Fin n) (hA : Function.Injective A) (I : Finset (Fin m)) :
    #(inside x A I) + #(outIx x A I) = #I := by
  rw [inside,card_image_of_injective _ hA]
  exact card_filter_add_card_filter_not _

theorem outside_size (hA : ∀ i, #(A i) = r) :
    ∀ s ∈ outside x A I, #s = r := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  rw [← card_map (f := off x),off_map x (mem_filter.mp hi).2,hA]

theorem inside_mem {s : Finset (Fin n)} :
    s ∈ inside x A I ↔ x ∈ s ∧ ∃ i ∈ I, A i = s := by
  rw [inside,← filter_image (p := fun a => x ∈ a),mem_filter,mem_image,and_comm]

theorem upper_witness {u : ℕ} {s : Finset (Fin (n-1))} (h : s ∈ upper u (outside x A I)) :
    ∃ i ∈ I, A i ⊆ s.map (off x) := by
  obtain ⟨_,a,ha,hs⟩ := mem_upper.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  exact ⟨i,hi,by rw [← off_map x hx]; exact map_subset_map.mpr hs⟩

namespace Pairs
variable (P : Pairs n r m)

def keep (x : Fin n) (I J : Finset (Fin m)) := inside x P.A I ∪ inside x P.B J

structure Split (x : Fin n) (I J : Finset (Fin m)) : Prop where
  cover : I ∪ J = univ
  order : ∀ i ∈ I, ∀ j ∈ J, i ≤ j
  shared : ∀ i ∈ I, i ∈ J → x ∉ P.A i ∧ x ∉ P.B i

variable {P} {J : Finset (Fin m)}

theorem Split.strict (h : P.Split x I J) {i j} (hi : i ∈ I) (hj : j ∈ J)
    (hx : x ∈ P.A i ∨ x ∈ P.B j) : i < j := by
  apply lt_of_le_of_ne (h.order _ hi _ hj)
  rintro rfl
  exact hx.elim (h.shared _ hi hj).1 (h.shared _ hi hj).2

theorem Split.kept_count (h : P.Split x I J) :
    #(P.keep x I J) + #(outIx x P.A I) + #(outIx x P.B J) = m + #(I ∩ J) := by
  have hd : Disjoint (inside x P.A I) (inside x P.B J) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨hx,i,hi,rfl⟩ := inside_mem.mp hs
    obtain ⟨_,j,hj,he⟩ := inside_mem.mp ht
    exact (P.cross i j (h.strict hi hj (.inl hx))).1 he.symm
  rw [keep,card_union_of_disjoint hd]
  have hc := card_union_add_card_inter I J
  rw [h.cover,card_univ,Fintype.card_fin] at hc
  have ha := inside_card x P.injA I
  have hb := inside_card x P.injB J
  omega

theorem Split.cap (h : P.Split x I J) :
    #(outIx x P.A I) + #(outIx x P.B J) ≤
      (r+r).choose r + #(P.family.filter fun t => x ∉ t) + #(I ∩ J) := by
  have hs : (P.family.filter fun t => x ∈ t) ⊆ P.keep x I J := by
    intro t ht
    obtain ⟨ht,hx⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := P.member.mp ht
    apply mem_union.mpr
    rcases mem_union.mp (show i ∈ I ∪ J by rw [h.cover]; exact mem_univ _) with h' | h'
    · exact .inl (inside_mem.mpr ⟨hx,i,h',rfl⟩)
    · exact .inr (inside_mem.mpr ⟨hx,i,h',hi.symm⟩)
  have := card_le_card hs
  have hc := card_filter_add_card_filter_not (s := P.family) (fun t => x ∈ t)
  have hk := h.kept_count
  have hd := P.decomposition
  omega

theorem Split.exclusion (h : P.Split x I J) (hn : r ≤ n) :
    #(P.keep x I J) + #(common (n-r) (outside x P.A I) (outside x P.B J)) ≤
      (n-1).choose (r-1) := by
  let H := common (n-r) (outside x P.A I) (outside x P.B J)
  let g := fun s : Finset (Fin (n-1)) => (s.map (off x))ᶜ
  have hg : Function.Injective g := fun _ _ he => map_injective (off x) (compl_injective he)
  have hd : Disjoint (P.keep x I J) (H.image g) := by
    apply disjoint_left.mpr
    intro t ht hh
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
    have hdis : Disjoint (g s) (s.map (off x)) := disjoint_compl_left
    rcases mem_union.mp ht with ha|hb
    · obtain ⟨hx,i,hi,he⟩ := inside_mem.mp ha
      obtain ⟨j,hj,hsub⟩ := upper_witness (mem_inter.mp hs).2
      apply (P.cross i j (h.strict hi hj (.inl (he.symm ▸ hx)))).2
      rw [he]
      exact hdis.mono_right hsub
    · obtain ⟨hx,j,hj,he⟩ := inside_mem.mp hb
      obtain ⟨i,hi,hsub⟩ := upper_witness (mem_inter.mp hs).1
      apply (P.cross i j (h.strict hi hj (.inr (he.symm ▸ hx)))).2
      rw [he]
      exact (hdis.mono_right hsub).symm
  let D := P.keep x I J ∪ H.image g
  have hD : ∀ t ∈ D, #t = r ∧ x ∈ t := by
    intro t ht
    rcases mem_union.mp ht with hkeep|himg
    · rcases mem_union.mp hkeep with ha|hb
      · obtain ⟨hx,i,_,rfl⟩ := inside_mem.mp ha
        exact ⟨P.sizeA i,hx⟩
      · obtain ⟨hx,j,_,rfl⟩ := inside_mem.mp hb
        exact ⟨P.sizeB j,hx⟩
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp himg
      constructor
      · unfold g; rw [card_compl,card_map,Fintype.card_fin,
          (mem_upper.mp (mem_inter.mp hs).1).1]; omega
      · apply mem_compl.mpr
        intro hx
        obtain ⟨i,_,he⟩ := mem_map.mp hx
        exact (off_range x x).mp ⟨i,he⟩ rfl
  have hb := star_bound (r := r) x (fun a : D => a.val) Subtype.val_injective
    (fun a => (hD _ a.property).1) (fun a => (hD _ a.property).2)
  rw [Fintype.card_coe,show D = P.keep x I J ∪ H.image g from rfl,
    card_union_of_disjoint hd,card_image_of_injective _ hg] at hb
  exact hb

end Pairs
end KneserGrundy
