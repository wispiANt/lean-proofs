module

public import KneserGrundy.Balance
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! # Bounding the outside diagonals by a sixfold shadow -/

public section

namespace KneserGrundy.Pairs

open Finset Finset.Colex

private theorem shadow_subset {C D : Finset (Finset (Fin 18))} {k : ℕ}
    (h : ∀ t ∈ D, ∃ s ∈ C, t ⊆ s ∧ #s = #t + k) :
    #D ≤ #(shadow^[k] C) :=
  card_le_card fun t ht => mem_shadow_iterate_iff_exists_mem_card_add.mpr (h t ht)

/-- The first thirteen eleven-sets have at least 1002 five-sets in their shadow. -/
theorem shadow18 {A : Finset (Finset (Fin 18))}
    (hA : (A : Set (Finset (Fin 18))).Sized 11) (ha : 13 ≤ #A) :
    1002 ≤ #(shadow^[6] A) := by
  let p : Fin 18 := 12
  let q : Fin 18 := 10
  let U := Iio p
  let V := Iio q
  let a := insert p V
  let C := insert a (powersetCard 11 U)
  have hu : #U = 12 := Fin.card_Iio _
  have hv : #V = 10 := Fin.card_Iio _
  have hp : p ∉ V := fun h => (show ¬p < q by decide) (mem_Iio.mp h)
  have hpu : p ∉ U := fun h => lt_irrefl p (mem_Iio.mp h)
  have hpa : p ∈ a := mem_insert_self ..
  have hsize : #a = 11 := by rw [show a = insert p V from rfl, card_insert_of_notMem hp, hv]
  have hb : a ∉ powersetCard 11 U := fun h => hpu ((mem_powersetCard.mp h).1 hpa)
  have hc : #C ≤ #A := by
    apply le_trans _ ha
    rw [show C = _ from rfl, card_insert_of_notMem hb, card_powersetCard, hu]
    decide
  have init : IsInitSeg C 11 := by
    constructor
    · intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact hsize
      · exact (mem_powersetCard.mp hs).2
    rintro s t hs ⟨hlt,ht⟩
    apply mem_insert.mpr
    rcases mem_insert.mp hs with rfl | hs
    · by_cases hpt : p ∈ t
      · left
        apply (subset_iff_eq_of_card_le (ht.trans hsize.symm).ge).mp
        intro i hi
        by_contra h
        obtain ⟨j,hj,hjt,hij⟩ := toColex_le_toColex.mp hlt.le hi h
        have hjv := (mem_insert.mp hj).resolve_left (fun he => hjt (he ▸ hpt))
        exact h (mem_insert_of_mem (mem_Iio.mpr (hij.trans_lt (mem_Iio.mp hjv))))
      · right
        refine mem_powersetCard.mpr ⟨?_,ht⟩
        intro i hi
        have hi' : i ≤ p := forall_le_mono hlt.le (fun j hj => by
          rcases mem_insert.mp hj with rfl|hj
          · exact le_rfl
          · exact (mem_Iio.mp hj).le.trans (show q ≤ p by decide)) i hi
        exact mem_Iio.mpr (lt_of_le_of_ne hi' (fun he => hpt (he ▸ hi)))
    · right
      refine mem_powersetCard.mpr ⟨?_,ht⟩
      exact fun i hi => mem_Iio.mpr (forall_lt_mono hlt.le
        (fun j hj => mem_Iio.mp ((mem_powersetCard.mp hs).1 hj)) i hi)
  have hkk := iterated_kk (k := 6) hA hc init
  let f := fun t : Finset (Fin 18) => insert p t
  have hx {t} (ht : t ∈ powersetCard 4 V) : p ∉ t := fun h => hp ((mem_powersetCard.mp ht).1 h)
  have inj : Set.InjOn f (powersetCard 4 V) := by
    intro s hs t ht he
    simpa [f,erase_insert (hx hs),erase_insert (hx ht)] using
      congrArg (fun t : Finset (Fin 18) => t.erase p) he
  have hd : Disjoint (powersetCard 5 U) ((powersetCard 4 V).image f) := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht'
    exact hpu ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  have hs : ∀ t ∈ powersetCard 5 U ∪ (powersetCard 4 V).image f,
      ∃ s ∈ C, t ⊆ s ∧ #s = #t + 6 := by
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨htu,htc⟩ := mem_powersetCard.mp ht
      obtain ⟨s,hts,hsu,hsc⟩ := exists_subsuperset_card_eq htu (n := 11)
        (by omega) (by omega)
      exact ⟨s,mem_insert_of_mem (mem_powersetCard.mpr ⟨hsu,hsc⟩),hts,by omega⟩
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨hsv,hsc⟩ := mem_powersetCard.mp hs
      refine ⟨a,mem_insert_self ..,insert_subset_insert p hsv,?_⟩
      rw [hsize,show f s = insert p s from rfl,card_insert_of_notMem (hx hs),hsc]
  apply le_trans _ ((shadow_subset hs).trans hkk)
  rw [card_union_of_disjoint hd,card_image_iff.mpr inj,card_powersetCard,card_powersetCard,hu,hv]
  decide


variable {m : ℕ} (P : Pairs 18 6 m)

/-- A shadow set disjoint from a diagonal yields a missing star member by adjoining x. -/
private theorem shadow_star (x : Fin 18) {A : Finset (Finset (Fin 18))} {k : ℕ}
    (hA : (A : Set (Finset (Fin 18))).Sized (5+k))
    (hw : ∀ s ∈ A, x ∉ s ∧ ∃ t ∈ P.family, x ∉ t ∧ Disjoint s t) :
    #(P.family.filter fun t => x ∈ t) + #(shadow^[k] A) ≤ (18-1).choose (6-1) := by
  let S := shadow^[k] A
  let D := P.family.filter fun t => x ∈ t
  let g := fun t : Finset (Fin 18) => insert x t
  have hx {t} (ht : t ∈ S) : x ∉ t := by
    obtain ⟨s,hs,hts,_⟩ := (mem_shadow_iterate_iff_exists_mem_card_add (k := k) (𝒜 := A)).mp ht
    exact fun h => (hw s hs).1 (hts h)
  have inj : Set.InjOn g S := by
    intro s hs t ht he
    simpa [g,erase_insert (hx hs),erase_insert (hx ht)] using
      congrArg (fun t : Finset (Fin 18) => t.erase x) he
  have hdis : Disjoint D (S.image g) := by
    apply disjoint_left.mpr
    intro s hs hs'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs'
    obtain ⟨u,hu,htu,_⟩ := (mem_shadow_iterate_iff_exists_mem_card_add (k := k) (𝒜 := A)).mp ht
    obtain ⟨_,v,hv,hxv,hdis⟩ := hw u hu
    apply P.intersecting (by decide) (mem_filter.mp hs).1 hv
    exact disjoint_insert_left.mpr ⟨hxv, hdis.mono_left htu⟩
  have size : ∀ s ∈ D ∪ S.image g, #s = 6 := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · obtain ⟨i,_,rfl⟩ := P.member.mp (mem_filter.mp h).1
      exact P.sizeA i
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have hc : #t = 5+k-k := (hA.shadow_iterate (k := k)) ht
      rw [show g t = insert x t from rfl,card_insert_of_notMem (hx ht),hc,Nat.add_sub_cancel]
  have mem : ∀ s ∈ D ∪ S.image g, x ∈ s := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact (mem_filter.mp h).2
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact mem_insert_self ..
  have hb := star_bound (r := 6) x (fun a : ↥(D ∪ S.image g) => a.val)
    Subtype.val_injective (fun a => size a a.property) (fun a => mem a a.property)
  rw [Fintype.card_coe, card_union_of_disjoint hdis, card_image_iff.mpr inj] at hb
  exact hb


theorem diversity18 (hk : (18-1).choose (6-1) < m) :
    ∃ x : Fin 18, #(P.family.filter fun t => x ∉ t) ≤ 12 := by
  obtain ⟨x,hx⟩ := P.diversity (u := 4) (by decide) (by decide) (by decide) (by decide) hk
  refine ⟨x,?_⟩
  let D := P.family.filter fun t => x ∉ t
  let U := univ.erase x
  let A := D.image fun t => U \ t
  have sub {t} (ht : t ∈ D) : t ⊆ U :=
    subset_erase.mpr ⟨subset_univ _,(mem_filter.mp ht).2⟩
  have hcard : #A = #D := by
    apply card_image_iff.mpr
    intro s hs t ht he
    simpa only [Finset.sdiff_sdiff_eq_self (sub hs),Finset.sdiff_sdiff_eq_self (sub ht)] using
      congrArg (fun a => U \ a) he
  have size : (A : Set (Finset (Fin 18))).Sized 11 := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨i,_,rfl⟩ := P.member.mp (mem_filter.mp ht).1
    rw [card_sdiff_of_subset (sub ht),P.sizeA,show U = univ.erase x from rfl,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  by_contra! h
  have hlow := shadow18 size (by rw [hcard]; exact h)
  have hhigh := P.shadow_star x (k := 6) (A := A) size (by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨ht,hxt⟩ := mem_filter.mp ht
    exact ⟨fun h => notMem_erase _ _ (mem_sdiff.mp h).1,t,ht,hxt,disjoint_sdiff.symm⟩)
  have hsum := (Nat.add_le_add_left hlow _).trans hhigh
  have hs := card_filter_add_card_filter_not (s := P.family) (fun t => x ∈ t)
  have hdec := P.decomposition
  rw [show Nat.choose (18-4-1) (18-6-1) = 78 by decide] at hx
  rw [show Nat.choose (6+6) 6 = 924 by decide] at hdec
  omega

end KneserGrundy.Pairs
