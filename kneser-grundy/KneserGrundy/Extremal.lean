module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

open Finset Finset.Colex
open scoped FinsetFamily

namespace KneserGrundy

variable {n r j : ℕ} {D T : Finset (Fin n)}

/-- A smaller set below the colex threshold extends inside the closed segment.
Fill from the threshold, reserving the decisive point when possible. -/
theorem colex_extension (hlt : toColex D < toColex T) (hc : #D ≤ #T) :
    ∃ S ∈ initSeg T, D ⊆ S := by
  by_cases h : D ⊆ T
  · exact ⟨T, mem_initSeg_self, h⟩
  obtain ⟨a, ha, had, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp hlt
  have hcard : #T < #(D ∪ T) := card_lt_card
    ⟨subset_union_right, fun hsub => h (subset_union_left.trans hsub)⟩
  have hle : #T ≤ #((D ∪ T).erase a) := by
    rw [card_erase_of_mem (mem_union_right D ha)]
    omega
  obtain ⟨S, hDS, hS, hSc⟩ := exists_subsuperset_card_eq
    (subset_erase.mpr ⟨subset_union_left, had⟩) hc hle
  refine ⟨S, mem_initSeg.mpr ⟨hSc.symm, le_of_lt ?_⟩, hDS⟩
  refine toColex_lt_toColex_iff_exists_forall_lt.mpr
    ⟨a, ha, fun has => notMem_erase a _ (hS has), ?_⟩
  intro b hb hbT
  exact hmax b ((mem_union.mp (mem_erase.mp (hS hb)).2).resolve_right hbT) hbT

/-- A fiber of the colex family is bounded by the corresponding fiber
of the shifted family once the latter has enough sets in the high interval. -/
theorem colex_fiber_le {I F P : Finset (Finset (Fin n))}
    (hP : (P : Set (Finset (Fin n))).Sized #T)
    (hsize : #(initSeg T) ≤ #P)
    (hI : ∀ D ∈ I, toColex D < toColex T ∧ #T = #D + j)
    (hF : ∀ S ∈ P, ∀ D ⊆ S, #S = #D + j → D ∈ F) :
    #I ≤ #F := by
  refine le_trans (b := #(∂^[j] (initSeg T))) (card_le_card ?_)
    ((iterated_kk hP hsize isInitSeg_initSeg).trans (card_le_card ?_))
  · intro D hD
    obtain ⟨hlt, hc⟩ := hI D hD
    obtain ⟨S, hs, hds⟩ := colex_extension hlt (by omega)
    exact mem_shadow_iterate_iff_exists_mem_card_add.mpr
      ⟨S, hs, hds, (mem_initSeg.mp hs).1.symm.trans hc⟩
  · intro D hD
    obtain ⟨S, hs, hds, hc⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hD
    exact hF S hs D hds hc

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- High parts of sets with a fixed low part. -/
def highParts (A : Finset (Finset (Fin n) × Finset β)) (B : Finset β) :=
  univ.filter fun D => (D, B) ∈ A

omit [Fintype β] in
@[simp] theorem mem_highParts {A : Finset (Finset (Fin n) × Finset β)} {B : Finset β} :
    D ∈ highParts A B ↔ (D, B) ∈ A := by simp [highParts]

theorem card_sum_highParts (A : Finset (Finset (Fin n) × Finset β)) :
    #A = ∑ B : Finset β, #(highParts A B) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp [Set.MapsTo])]
  refine sum_congr rfl fun B _ => ?_
  apply card_bij' (fun p _ => p.1) (fun D _ => (D, B))
  · rintro ⟨D, C⟩ hp
    simp only [mem_filter] at hp
    exact mem_highParts.mpr (by rw [← hp.2]; exact hp.1)
  · intro p hp
    simp [(mem_filter.mp hp).2.symm]
  · exact fun _ _ => rfl
  · exact fun D h => mem_filter.mpr ⟨mem_highParts.mp h, rfl⟩

/-- Distribution inequality for the missing families in reversed labels.
Write sets as pairs of high and low parts. The colex segment I contains
every high-only set strictly below a member's high part. Downshifting F
allows replacement of any high points by the same number of low points.
Then I maximizes the number of high-only sets. -/
theorem colex_high_le {I F : Finset (Finset (Fin n) × Finset β)}
    (hI : ∀ p ∈ I, r = #p.1 + #p.2)
    (hF : ∀ p ∈ F, r = #p.1 + #p.2)
    (hseg : ∀ p ∈ I, ∀ T : Finset (Fin n), #T = r →
      toColex T < toColex p.1 → (T, ∅) ∈ I)
    (hshift : ∀ S, (S, ∅) ∈ F → ∀ D ⊆ S, ∀ B, #S = #D + #B → (D, B) ∈ F)
    (hsize : #F ≤ #I) :
    #(highParts F ∅) ≤ #(highParts I ∅) := by
  by_contra! h
  have hP : (highParts F ∅ : Set (Finset (Fin n))).Sized r := by
    intro S hs
    simpa using (hF _ (mem_highParts.mp hs)).symm
  have hn : (powersetCard r (univ : Finset (Fin n)) \ highParts I ∅).Nonempty := by
    refine sdiff_nonempty.mpr fun hsub => h.not_ge (card_le_card ?_)
    exact fun S hs => hsub (mem_powersetCard.mpr ⟨subset_univ _, hP hs⟩)
  obtain ⟨T, ht, hmin⟩ := exists_min_image _ toColex hn
  obtain ⟨ht, hnot⟩ := mem_sdiff.mp ht
  have htc := (mem_powersetCard.mp ht).2
  have hbound : #(initSeg T) ≤ #(highParts F ∅) := by
    have hs : initSeg T ⊆ insert T (highParts I ∅) := by
      intro S hs
      obtain ⟨hc, hle⟩ := mem_initSeg.mp hs
      rcases hle.eq_or_lt with heq | hlt
      · exact mem_insert.mpr (.inl (toColex.injective heq))
      refine mem_insert.mpr (.inr (by_contra fun hbad => hlt.not_ge (hmin S ?_)))
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc.symm.trans htc⟩, hbad⟩
    apply (card_le_card hs).trans
    rw [card_insert_of_notMem hnot]
    exact h
  rw [card_sum_highParts F, card_sum_highParts I] at hsize
  refine hsize.not_gt (sum_lt_sum ?_ ⟨∅, mem_univ _, h⟩)
  intro B _
  apply colex_fiber_le (T := T) (j := #B) (P := highParts F ∅) (htc.symm ▸ hP) hbound
  · intro D hd
    have hd' := mem_highParts.mp hd
    refine ⟨?_, htc.trans (hI _ hd')⟩
    rcases lt_trichotomy (toColex D) (toColex T) with hh | hh | hh
    · exact hh
    · have he := toColex.injective hh
      subst D
      have hc : r = #T + #B := hI _ hd'
      have hb : B = ∅ := card_eq_zero.mp (by omega)
      subst B
      exact (hnot hd).elim
    · exact (hnot (mem_highParts.mpr (hseg _ hd' T htc hh))).elim
  · exact fun S hs D hds hc => mem_highParts.mpr (hshift S (mem_highParts.mp hs) D hds B hc)

end KneserGrundy
