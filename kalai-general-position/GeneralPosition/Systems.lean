module

public import GeneralPosition.Interior
public import GeneralPosition.Sparse

@[expose] public section

open Finset
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ}
abbrev Family (d r : ℕ) := Fin r → Finset (Point d)
variable (f : Failure d r k) (J : Finset (Fin r)) (Y : Finset (Point d))

structure Within (B : Family d r) : Prop where
  sub : ∀ i ∈ J, B i ⊆ Y
  sep : (J : Set (Fin r)).PairwiseDisjoint B

structure Lists (L : Family d r) : Prop extends Within J Y L where
  edge : ∀ i ∈ J, ∃ S, Edge f.X f.x (L i) S

def Floor (c : ℕ) :=
  ∀ B : Family d r, Within J Y B → (∀ i ∈ J, Support f.x ↑(B i)) →
    ∀ i ∈ J, c ≤ rowRank (B i : Set (Point d))

open Classical in
def strict := Y.filter fun y => ∃ L, f.Lists J (Y.erase y) L

def spare (L : Family d r) := Y \ J.biUnion L

variable {f J Y} {L B : Family d r} {i : Fin r} {Z S : Finset (Point d)} {c : ℕ}

theorem Within.mono (h : Within J Y B) (hs : Y ⊆ Z) : Within J Z B :=
  ⟨fun i hi => (h.sub i hi).trans hs,h.sep⟩

theorem Within.add (h : Within (J.erase i) Z B) (hs : S ⊆ Y) (hz : Z ⊆ Y \ S) :
    Within J Y (Function.update B i S) := by
  have hh (j) (hj : j ∈ J) (hn : j ≠ i) : B j ⊆ Y \ S :=
    (h.sub j (mem_erase.mpr ⟨hn,hj⟩)).trans hz
  constructor
  · intro j hj
    by_cases hji : j = i
    · simpa [hji]
    simpa [hji] using (hh j hj hji).trans sdiff_subset
  intro a ha b hb hab
  simp only [Function.onFun]
  by_cases h1 : a = i
  · subst a
    simp only [Function.update_self,Function.update_of_ne (Ne.symm hab)]
    exact disjoint_right.mpr fun _ hy => (mem_sdiff.mp (hh b hb (Ne.symm hab) hy)).2
  by_cases h2 : b = i
  · subst b
    simp only [Function.update_self,Function.update_of_ne hab]
    exact disjoint_left.mpr fun _ hy => (mem_sdiff.mp (hh a ha hab hy)).2
  simp only [Function.update_of_ne h1,Function.update_of_ne h2]
  exact h.sep (mem_erase.mpr ⟨h1,ha⟩) (mem_erase.mpr ⟨h2,hb⟩) hab

theorem Lists.card (h : f.Lists J Y L) :
    (J.biUnion L).card = J.card * (d+2) := by
  rw [card_biUnion h.sep,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => (h.edge j hj).choose_spec.size

theorem Lists.spare_card (h : f.Lists J Y L) :
    (spare J Y L).card + J.card * (d+2) = Y.card := by
  have hs : J.biUnion L ⊆ Y := biUnion_subset.mpr h.sub
  rw [spare,card_sdiff_of_subset hs,← h.card,Nat.sub_add_cancel (card_le_card hs)]

theorem Lists.remove (h : f.Lists J Y L) (hi : i ∈ J) :
    f.Lists (J.erase i) (Y \ L i) L := by
  refine ⟨⟨?_,fun _ ha _ hb hn => h.sep (mem_erase.mp ha).2 (mem_erase.mp hb).2 hn⟩,
    fun j hj => h.edge j (mem_erase.mp hj).2⟩
  intro j hj u hu
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  exact mem_sdiff.mpr ⟨h.sub j hj hu,disjoint_left.mp (h.sep hj hi hn) hu⟩

theorem Lists.spare_strict (h : f.Lists J Y L) : spare J Y L ⊆ f.strict J Y := by
  classical
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine mem_filter.mpr ⟨hy,L,⟨?_,h.sep⟩,h.edge⟩
  intro j hj u hu
  exact mem_erase.mpr ⟨fun he => hn (mem_biUnion.mpr ⟨j,hj,he ▸ hu⟩),h.sub j hj hu⟩

theorem Lists.add (h : f.Lists (J.erase i) Z L) {I} (hs : I ⊆ Y) (hz : Z ⊆ Y \ I)
    (he : Edge f.X f.x I S) : f.Lists J Y (Function.update L i I) := by
  refine ⟨h.toWithin.add hs hz,fun j hj => ?_⟩
  by_cases hn : j = i
  · exact ⟨S,by simpa [hn]⟩
  rw [Function.update_of_ne hn]
  exact h.edge _ (mem_erase.mpr ⟨hn,hj⟩)

theorem Floor.remove (h : f.Floor J Y c) {I} (hs : I ⊆ Y) (he : Edge f.X f.x I S)
    (hz : Z ⊆ Y \ I) : f.Floor (J.erase i) Z c := by
  intro B hb hs' j hj
  have hw := hb.add (he.subset.trans hs) (hz.trans (sdiff_subset_sdiff Subset.rfl he.subset))
  have hh := h _ hw (by
    intro l hl
    by_cases hn : l = i
    · simpa [hn] using he.left
    rw [Function.update_of_ne hn]
    exact hs' l (mem_erase.mpr ⟨hn,hl⟩)) j (mem_erase.mp hj).2
  rwa [Function.update_of_ne (mem_erase.mp hj).1] at hh

theorem Lists.endpoints (h : f.Lists J Y L) :
    ∃ B : Family d r, Within J Y B ∧ ∀ i ∈ J, Support f.x ↑(B i) := by
  classical
  choose! B hb using h.edge
  exact ⟨B,⟨fun i hi => (hb i hi).subset.trans (h.sub i hi),
    fun i hi j hj hn => (h.sep hi hj hn).mono (hb i hi).subset (hb j hj).subset⟩,
    fun i hi => (hb i hi).left⟩

theorem Floor.at_row (h : f.Floor J Y c) (hi : i ∈ J) (hl : f.Lists (J.erase i) Z L)
    (hs : S ⊆ Y) (hd : Disjoint Z S) (hz : Z ⊆ Y) (he : Support f.x ↑S) :
    c ≤ rowRank (S : Set (Point d)) := by
  obtain ⟨B,hb,hB⟩ := hl.endpoints
  have hw := hb.add hs (show Z ⊆ Y \ S from fun z h =>
    mem_sdiff.mpr ⟨hz h,disjoint_left.mp hd h⟩)
  have hh := h _ hw (by
    intro l hl
    by_cases hn : l = i
    · simpa [hn] using he
    rw [Function.update_of_ne hn]
    exact hB l (mem_erase.mpr ⟨hn,hl⟩)) i hi
  rwa [Function.update_self] at hh

theorem strict_of_two (hl : f.Lists (J.erase i) Z L)
    {U V : Finset (Point d)} (hu : Support f.x ↑U) (hv : Support f.x ↑V)
    (hne : U ≠ V) (hs : U ∪ V ⊆ Y) (hd : Disjoint Z (U ∪ V)) (hz : Z ⊆ Y)
    (hx : Y ⊆ f.X) {y} (hy : y ∈ Y) (hyz : y ∉ Z) (hyo : y ∉ U ∪ V) :
    y ∈ f.strict J Y := by
  classical
  obtain ⟨I,hi,he⟩ := Edge.between f.gp (subset_union_left.trans (hs.trans hx))
    (subset_union_right.trans (hs.trans hx)) hu hv hne
  have hi' : I ⊆ Y.erase y := fun z h => mem_erase.mpr
    ⟨fun he => hyo (he ▸ hi h),hs (hi h)⟩
  have hz' : Z ⊆ Y.erase y \ I := fun z h => mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨fun he => hyz (he ▸ h),hz h⟩,fun h' => disjoint_left.mp hd h (hi h')⟩
  exact mem_filter.mpr ⟨hy,_,hl.add hi' hz' he⟩

theorem Lists.release_count (h : f.Lists J Y L) (g : ℕ)
    (hg : ∀ i ∈ J, g ≤ (L i ∩ f.strict J Y).card) :
    (spare J Y L).card + J.card * g ≤ (f.strict J Y).card := by
  let T := fun i => L i ∩ f.strict J Y
  have hd : (J : Set (Fin r)).PairwiseDisjoint T :=
    fun i hi j hj hn => (h.sep hi hj hn).mono inter_subset_left inter_subset_left
  have hs : Disjoint (spare J Y L) (J.biUnion T) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨j,hj,hz'⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨j,hj,(mem_inter.mp hz').1⟩)
  have he := card_le_card (union_subset h.spare_strict
    (show J.biUnion T ⊆ f.strict J Y from biUnion_subset.mpr fun _ _ => inter_subset_right))
  rw [card_union_of_disjoint hs,card_biUnion hd] at he
  rw [← smul_eq_mul,← sum_const]
  exact (Nat.add_le_add_left (sum_le_sum hg) _).trans he

end
end Cascade.Failure
