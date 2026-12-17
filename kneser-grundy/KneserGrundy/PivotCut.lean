module

public import KneserGrundy.PivotReduction
public import KneserGrundy.Balance

/-! # Applying the projection bound at a balanced cut -/

public noncomputable section

namespace KneserGrundy

open Finset

namespace Pivot

variable {n r m : ℕ}

theorem append_iff (x : Fin n) (a : D (n-1) r) (b : D n r)
    {t : Fin n → ℚ} (ht : Function.Injective t) :
    Function.Injective (Fin.append (tuple (t ∘ off x) a) (tuple t b)) ↔
      Disjoint (a.val.map (off x)) b.val := by
  rw [Fin.append_injective_iff, disjoint_left]
  let u := Set.powersetCard.ofFinEmbEquiv.symm a
  let v := Set.powersetCard.ofFinEmbEquiv.symm b
  constructor
  · rintro ⟨_,_,h⟩ j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    obtain ⟨p,hp⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem a i).mpr hi
    obtain ⟨q,hq⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem b _).mpr hj'
    exact h p q (by simp only [tuple, Function.comp_apply, hp, hq])
  · intro hd
    refine ⟨ht.comp ((off x).injective.comp u.injective), ht.comp v.injective, ?_⟩
    intro i j he
    have he' : off x (u i) = v j := ht he
    have hu : u i ∈ a.val :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem a _).mp ⟨i,rfl⟩
    have hv : v j ∈ b.val :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem b _).mp ⟨j,rfl⟩
    exact hd (mem_map.mpr ⟨_,hu,he'⟩) hv

theorem from_partners (x : Fin n) (hm : r+r ≤ n-1)
    {T : Type} [LinearOrder T] (A B : T → Pt n)
    (sizeA : ∀ i, #(A i) = r) (sizeB : ∀ i, #(B i) = r)
    (miss : ∀ i, x ∉ A i) (hit : ∀ i, Disjoint (A i) (B i))
    (cross : ∀ i j, i < j → ¬Disjoint (A i) (B j))
    {U W : Finset (Pt (n-1))} (hU : ∀ s ∈ U, #s = r) (hW : ∀ s ∈ W, #s = r)
    (cover : ∀ s ∈ U, ∃ i, dropCenter x (A i) = s) :
    ∃ L R : Finset (Pt (n-1)), (∀ s ∈ L, #s = r) ∧ (∀ s ∈ R, #s = r) ∧
      #L = #U ∧ #R = #W ∧ (∀ s ∈ L, ∀ i ∈ s, i.val < r+r) ∧
      #(common (r+r) L R) ≤ #(common (r+r) U W) := by
  let t := fun i : Fin n => (i.val : ℚ)
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℚ) = j.val from h)
  let a : T → D (n-1) r := fun i => ⟨dropCenter x (A i), by
    rw [Set.powersetCard.mem_iff, ← card_map (f := off x), off_map x (miss i), sizeA]⟩
  let b : T → D n r := fun i => ⟨B i, sizeB i⟩
  have H (i j : T) :
      Function.Injective (Fin.append (tuple (t ∘ off x) (a i)) (tuple t (b j))) ↔
        Disjoint (A i) (B j) := by
    rw [append_iff x (a i) (b j) ht, show (a i).val = _ from rfl, off_map x (miss i)]
  exact reduce hm hU hW (t ∘ off x) (ht.comp (off x).injective) a cover
    (fun j => tuple t (b j)) (fun i => (H i i).mpr (hit i))
    (fun i j h => fun hi => cross i j h ((H i j).mp hi))

theorem one_side {x : Fin n} {A B : Fin m → Pt n} {I : Finset (Fin m)}
    {k : ℕ} (hm : r+r ≤ n-1) (sizeA : ∀ i, #(A i) = r) (sizeB : ∀ i, #(B i) = r)
    (inj : Function.Injective A) (hit : ∀ i, A i = B i ∨ Disjoint (A i) (B i))
    (f : Fin m → Fin m) (hf : Function.Injective f)
    (cross : ∀ i j, f i < f j → ¬Disjoint (A i) (B j))
    (ha : #(outIx x A I) = k)
    (hd : #((outIx x A I).filter fun i => A i = B i) ≤ r)
    {W : Finset (Pt (n-1))} (hW : ∀ s ∈ W, #s = r) (hw : #W = k) :
    ∃ L R : Finset (Pt (n-1)), (∀ s ∈ L, #s = r) ∧ (∀ s ∈ R, #s = r) ∧
      (∀ s ∈ L, ∀ i ∈ s, i.val < r+r) ∧ k-r ≤ #L ∧ #R = k ∧
      #(common (r+r) L R) ≤ #(common (r+r) (outside x A I) W) := by
  let S := (outIx x A I).filter fun i => A i ≠ B i
  have hs : k-r ≤ #S := by
    have hc := card_filter_add_card_filter_not (s := outIx x A I) (fun i => A i = B i)
    change _ + #S = _ at hc
    omega
  have sub : S ⊆ outIx x A I := filter_subset _ _
  have miss (i) (hi : i ∈ S) : x ∉ A i := (mem_filter.mp (sub hi)).2
  have keep : outIx x A S = S := filter_eq_self.mpr miss
  have Usub : outside x A S ⊆ outside x A I := by
    unfold outside
    rw [keep]
    exact image_mono _ sub
  let T := ↥S
  let : LinearOrder T := LinearOrder.lift' (fun i => f i.val)
    (fun _ _ h => Subtype.ext (hf h))
  have cover : ∀ s ∈ outside x A S, ∃ i : T, dropCenter x (A i.val) = s := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ⟨⟨i,(mem_filter.mp hi).1⟩,rfl⟩
  obtain ⟨L,R,hL,hR,hc,hr,hconf,hbound⟩ := from_partners x hm
    (fun i : T => A i.val) (fun i => B i.val) (fun i => sizeA _) (fun i => sizeB _)
    (fun i => miss _ i.property) (fun i => (hit _).resolve_left (mem_filter.mp i.property).2)
    (fun i j h => cross i.val j.val h) (outside_size sizeA) hW cover
  refine ⟨L,R,hL,hR,hconf,?_,hr.trans hw,hbound.trans (card_le_card ?_)⟩
  · rwa [hc, outside_card x inj, keep]
  · apply inter_subset_inter _ (Subset.refl _)
    intro d hd
    obtain ⟨h,a,ha,hsub⟩ := mem_upper.mp hd
    exact mem_upper.mpr ⟨h,a,Usub ha,hsub⟩

end Pivot

namespace Pairs

variable {m : ℕ}

theorem pivot_cut (P : Pairs 18 6 m) {x : Fin 18} {I J : Finset (Fin m)}
    (_h : P.Split x I J) (hij : #(I ∩ J) ≤ 1) (hd : #(P.family.filter fun t => x ∉ t) ≤ 12)
    {k : ℕ} (ha : #(outIx x P.A I) = k) (hb : #(outIx x P.B J) = k) :
    ∃ L R : Finset (Finset (Fin 17)), (∀ s ∈ L, #s = 6) ∧ (∀ s ∈ R, #s = 6) ∧
      (∀ s ∈ L, ∀ i ∈ s, i.val < 12) ∧ k-6 ≤ #L ∧ #R = k ∧
      #(common 12 L R) ≤ #(common 12 (outside x P.A I) (outside x P.B J)) := by
  let U := (outIx x P.A I).filter fun i => P.A i = P.B i
  let W := (outIx x P.B J).filter fun i => P.B i = P.A i
  have hU : U ⊆ I := (filter_subset _ _).trans (filter_subset _ _)
  have hW : W ⊆ J := (filter_subset _ _).trans (filter_subset _ _)
  have hunion : #(U ∪ W) ≤ 12 := by
    refine le_trans (card_le_card_of_injOn P.A ?_ P.injA.injOn) hd
    intro i hi
    rcases mem_union.mp hi with hu | hw
    · obtain ⟨hi,he⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨P.member.mpr ⟨i,he,rfl⟩,(mem_filter.mp hi).2⟩
    · obtain ⟨hi,he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨P.member.mpr ⟨i,he.symm,rfl⟩,he ▸ (mem_filter.mp hi).2⟩
  have hinter : #(U ∩ W) ≤ 1 :=
    (card_le_card (inter_subset_inter hU hW)).trans hij
  have cases : #U ≤ 6 ∨ #W ≤ 6 := by
    have := card_union_add_card_inter U W
    omega
  rcases cases with hu | hw
  · exact Pivot.one_side (by decide) P.sizeA P.sizeB P.injA P.hit id Function.injective_id
      (fun i j h => (P.cross i j h).2) ha hu (outside_size P.sizeB) ((outside_card x P.injB J).trans hb)
  · rw [show common 12 (outside x P.A I) (outside x P.B J) =
        common 12 (outside x P.B J) (outside x P.A I) from inter_comm _ _]
    exact Pivot.one_side (by decide) P.sizeB P.sizeA P.injB
      (fun i => (P.hit i).imp Eq.symm (fun hh => hh.symm)) Fin.rev Fin.rev_injective
      (fun i j h he => (P.cross j i (Fin.rev_lt_rev.mp h)).2 he.symm) hb hw
      (outside_size P.sizeA) ((outside_card x P.injA I).trans ha)

end Pairs
end KneserGrundy
