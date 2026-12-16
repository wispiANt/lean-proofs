module

public import EK.Shadow
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.SetFamily.LYM

@[expose] public section


open Finset
open scoped FinsetFamily
namespace EK.Shadow

open Colex
variable {n r : ℕ}

theorem init_exists (A : Finset (Finset (Fin n))) (ha : (A : Set (Finset (Fin n))).Sized r)
    {m : ℕ} (hm : m ≤ A.card) (hi : IsInitSeg A r) :
    ∃ C : Finset (Finset (Fin n)), C.card = m ∧ IsInitSeg C r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases hm.eq_or_lt with he|he
    · exact ⟨A, he.symm, hi⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image A toColex (card_pos.mp (by omega))
    have hsub := erase_subset x A
    have hc := ha.mono (show (↑(A.erase x) : Set (Finset (Fin n))) ⊆ ↑A from hsub)
    refine ih (A.erase x) (erase_ssubset hx) hc (by rw [card_erase_of_mem hx]; omega) ⟨hc, ?_⟩
    intro s t hst h
    obtain ⟨_, hs⟩ := mem_erase.mp hst
    refine mem_erase.mpr ⟨?_, hi.2 hs h⟩
    rintro rfl
    exact h.1.not_ge (hmax _ hs)

theorem init_Iio (p : Fin n) (r : ℕ) : IsInitSeg (powersetCard r (Iio p)) r := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro s t hs h
  refine mem_powersetCard.mpr ⟨?_, h.2⟩
  intro x hx
  exact mem_Iio.mpr (forall_lt_mono h.1.le
    (fun _ hu => mem_Iio.mp ((mem_powersetCard.mp hs).1 hu)) _ hx)

/-- Local LYM with deletions restricted to preserve membership of a
distinguished point. -/
theorem local_count (A D : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (ha : (A : Set (Finset (Fin n))).Sized r) (hr : 1 ≤ r)
    (hu : ∀ s ∈ A, s ⊆ U) (hd : ∀ t ∈ D, t ⊆ U ∧ t.card = r-1)
    (q : ℕ) (he : ∀ s ∈ A, ∃ V ⊆ s, q ≤ V.card ∧ ∀ x ∈ V, s.erase x ∈ D) :
    A.card*q ≤ D.card*(U.card-(r-1)) := by
  refine card_mul_le_card_mul' (· ⊆ ·) (fun s hs => ?_) (fun t ht => ?_)
  · obtain ⟨V,hv,hq,hx⟩ := he s hs
    refine hq.trans ?_
    rw [← card_image_of_injOn (s.erase_injOn.mono hv)]
    apply card_le_card
    simp_rw [image_subset_iff, mem_bipartiteBelow]
    exact fun x h => ⟨hx x h, erase_subset _ _⟩
  obtain ⟨htu, hc⟩ := hd t ht
  rw [← hc, ← card_sdiff_of_subset htu, ← card_image_of_injOn
    (show Set.InjOn (fun a => insert a t) (↑(U \ t) : Set (Fin n)) from
      (insert_inj_on' t).mono (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2))]
  apply card_le_card
  intro s hs
  rw [mem_bipartiteAbove] at hs
  obtain ⟨x,hx,hxs⟩ := exists_eq_insert_iff.mpr
    ⟨hs.2, by rw [ha hs.1, hc]; omega⟩
  exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hu s hs.1 (hxs ▸ mem_insert_self _ _), hx⟩, hxs⟩

theorem split_count {k : ℕ} (hk : 4 ≤ k)
    (C : Finset (Finset (Fin (4*k+1)))) (hi : IsInitSeg C (3*k+2))
    (hc : C.card ≤ (4*k).choose (3*k+2)) :
    ∃ a b d e : ℕ, C.card = a+b ∧ (∂ C).card = d+e ∧
      a = min C.card ((4*k-1).choose (3*k+2)) ∧
      a*(3*k+2) ≤ d*(k-2) ∧ b*(3*k+1) ≤ e*(k-1) := by
  let p : Fin (4*k+1) := ⟨4*k-1, by omega⟩
  let q : Fin (4*k+1) := ⟨4*k, by omega⟩
  let U := Iio p
  let V := Iio q
  have cp : U.card = 4*k-1 := by simp [U, p]
  have cq : V.card = 4*k := by simp [V, q]
  have hv : C ⊆ powersetCard (3*k+2) V := by
    rcases hi.total (init_Iio q _) with h|h
    · exact h
    exact (eq_of_subset_of_card_le h (by rw [card_powersetCard, cq]; exact hc)).ge
  let A := C.filter fun s => s ⊆ U
  let B := C.filter fun s => ¬s ⊆ U
  let D := (∂ C).filter fun s => s ⊆ U
  let E := (∂ C).filter fun s => ¬s ⊆ U
  refine ⟨A.card,B.card,D.card,E.card,(card_filter_add_card_filter_not _).symm,
    (card_filter_add_card_filter_not _).symm, ?_, ?_, ?_⟩
  · have he : A = C ∩ powersetCard (3*k+2) U := by
      ext s
      simp only [A, mem_filter, mem_inter, mem_powersetCard]
      exact ⟨fun h => ⟨h.1,h.2,hi.1 h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [he, ← cp, ← card_powersetCard]
    rcases hi.total (init_Iio p _) with h|h
    · rw [inter_eq_left.mpr h, min_eq_left (card_le_card h)]
    rw [inter_eq_right.mpr h, min_eq_right (card_le_card h)]
  · have h := local_count A D U (hi.1.mono (filter_subset _ _)) (by omega)
      (fun _ hs => (mem_filter.mp hs).2)
      (fun _ hs => ⟨(mem_filter.mp hs).2,hi.1.shadow (mem_filter.mp hs).1⟩)
      (3*k+2) (by
        intro s hs
        obtain ⟨h1,h2⟩ := mem_filter.mp hs
        exact ⟨s, Subset.rfl, (hi.1 h1).ge, fun x hx => mem_filter.mpr
          ⟨erase_mem_shadow h1 hx, (erase_subset _ _).trans h2⟩⟩)
    rwa [cp, show 4*k-1-(3*k+2-1) = k-2 by omega] at h
  · have h := local_count B E V (hi.1.mono (filter_subset _ _)) (by omega)
      (fun _ hs => (mem_powersetCard.mp (hv (mem_filter.mp hs).1)).1)
      (by
        intro t ht
        refine ⟨?_,hi.1.shadow (mem_filter.mp ht).1⟩
        obtain ⟨s,hs,x,_,rfl⟩ := mem_shadow_iff.mp (mem_filter.mp ht).1
        exact (erase_subset _ _).trans (mem_powersetCard.mp (hv hs)).1)
      (3*k+1) (by
        intro s hs
        obtain ⟨h1,h2⟩ := mem_filter.mp hs
        obtain ⟨x,hx,hxu⟩ := not_subset.mp h2
        refine ⟨s.erase x, erase_subset _ _, ?_, ?_⟩
        · rw [card_erase_of_mem hx, hi.1 h1]; omega
        intro y hy
        refine mem_filter.mpr ⟨erase_mem_shadow h1 (mem_erase.mp hy).2, ?_⟩
        exact fun h => hxu (h (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,hx⟩)))
    rwa [cq, show 4*k-(3*k+2-1) = k-1 by omega] at h

theorem upper_count {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Finset (Fin (4*k+1)))} (hs : S ⊆ powersetCard (k-1) univ)
    (hc : S.card ≤ (4*k).choose (3*k+2)) :
    ∃ a b d e : ℕ, S.card = a+b ∧ d+e ≤ (upper (powersetCard k univ) S).card ∧
      a = min S.card ((4*k-1).choose (3*k+2)) ∧
      a*(3*k+2) ≤ d*(k-2) ∧ b*(3*k+1) ≤ e*(k-1) := by
  have h : (Sᶜˢ : Set (Finset (Fin (4*k+1)))).Sized (3*k+2) := by
    intro X hx
    have h := (mem_powersetCard.mp (hs (mem_compls.mp hx))).2
    rw [card_compl, Fintype.card_fin] at h
    have hx' := card_le_univ X
    rw [Fintype.card_fin] at hx'
    omega
  let L := powersetCard (3*k+2) (univ : Finset (Fin (4*k+1)))
  have hl : IsInitSeg L (3*k+2) := ⟨Set.sized_powersetCard _ _,
    fun _ _ _ h => mem_powersetCard.mpr ⟨subset_univ _, h.2⟩⟩
  have hsl : Sᶜˢ ⊆ L := fun _ hx => mem_powersetCard.mpr ⟨subset_univ _, h hx⟩
  obtain ⟨C,he,hi⟩ := init_exists L hl.1 (card_le_card hsl) hl
  have hh := kruskal_katona h he.le hi
  rw [card_compls] at he
  rw [shadow_compls,card_compls] at hh
  have hu : ∂⁺ S ⊆ upper (powersetCard k univ) S := by
    intro X hx
    obtain ⟨Z,hz,x,hnot,rfl⟩ := mem_upShadow_iff.mp hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,Z,hz,subset_insert _ _⟩
    rw [card_insert_of_notMem hnot, (mem_powersetCard.mp (hs hz)).2]
    omega
  obtain ⟨a,b,d,e,h1,h2,h3,h4,h5⟩ := split_count hk C hi (he.le.trans hc)
  rw [he] at h1 h3
  exact ⟨a,b,d,e,h1,h2.ge.trans (hh.trans (card_le_card hu)),h3,h4,h5⟩

end EK.Shadow
