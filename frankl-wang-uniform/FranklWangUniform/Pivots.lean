module

public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform

open Finset

variable {n t : ℕ} {S T A Q : Finset (Fin n)} {m : Fin n} {F : Family n}

def IncreasingOn (Q : Finset (Fin n)) (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ Q, A ⊆ B → B ∈ F

def Pivotal (F : Family n) (m : Fin n) (S : Finset (Fin n)) : Prop :=
  S ∉ F ∧ insert m S ∈ F

/-- A pivot becomes a permanent win on every strict superset in the shorter support. -/
theorem pivotal_superset (hshift : ShiftedIn Q F) (hinc : IncreasingOn Q F)
    (hm : m ∉ T) (hmQ : ∀ v ∈ Q.erase m, v < m) (hT : T ⊆ Q)
    (hST : S ⊂ T) (hS : Pivotal F m S) : T ∈ F := by
  obtain ⟨v, hvT, hvS⟩ := exists_of_ssubset hST
  have hvQ := hT hvT
  have hvm : v ≠ m := fun h => hm (h ▸ hvT)
  have hmS : m ∉ S := fun h => hm (hST.le h)
  have hs := hshift (insert m S) hS.2 v hvQ m (mem_insert_self _ _)
    (hmQ v (mem_erase.mpr ⟨hvm, hvQ⟩)) (by simp [hvm, hvS])
  rw [erase_insert hmS] at hs
  exact hinc _ hs T hT (insert_subset hvT hST.le)

/-- Conflicting pivots overlap in exactly `t - 1` points and cover the shorter support. -/
theorem pivotal_conflict (hi : PairwiseIntersecting t F) (hshift : ShiftedIn (insert m Q) F)
    (hm : m ∉ Q) (horder : ∀ v ∈ Q, v < m) (hS : Pivotal F m S) (hT : Pivotal F m T)
    (hSQ : S ⊆ Q) (hTQ : T ⊆ Q) (hconf : (S ∩ T).card < t) :
    (S ∩ T).card = t - 1 ∧ S ∪ T = Q ∧ S.card + T.card = Q.card + t - 1 := by
  have hmS : m ∉ S := fun h => hm (hSQ h)
  have hmT : m ∉ T := fun h => hm (hTQ h)
  have hI := hi _ hS.2 _ hT.2
  rw [← insert_inter_distrib, card_insert_of_notMem (fun h => hmS (mem_inter.mp h).1)] at hI
  have hcard : (S ∩ T).card = t - 1 := by omega
  have hun : S ∪ T = Q := by
    apply subset_antisymm (union_subset hSQ hTQ)
    intro v hv
    by_contra hvST
    have hvS : v ∉ S := fun h => hvST (mem_union_left _ h)
    have hvT : v ∉ T := fun h => hvST (mem_union_right _ h)
    have hvm : v ≠ m := fun h => hm (h ▸ hv)
    have hs := hshift (insert m S) hS.2 v (mem_insert_of_mem hv) m (mem_insert_self _ _)
      (horder v hv) (by simp [hvm, hvS])
    rw [erase_insert hmS] at hs
    have heq : insert v S ∩ insert m T = S ∩ T := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hvx | hxS, hmx | hxT⟩
        · exact (hvm (hvx.symm.trans hmx)).elim
        · exact (hvT (hvx ▸ hxT)).elim
        · exact (hmS (hmx ▸ hxS)).elim
        · exact ⟨hxS, hxT⟩
      · exact fun ⟨hxS, hxT⟩ => ⟨Or.inr hxS, Or.inr hxT⟩
    have h := hi _ hs _ hT.2
    rw [heq] at h
    omega
  have hs := card_union_add_card_inter S T
  rw [hun, hcard] at hs
  exact ⟨hcard, hun, by omega⟩

/-- Choose a family of pivots to promote. Permanent winners keep their status. -/
def resolve (Q : Finset (Fin n)) (F promoted : Family n) : Family n :=
  (F ∩ Q.powerset) ∪ promoted

/-- The deterministic part of the deletion lemma. Every legal choice of promotions
gives an increasing, pairwise-intersecting family on the shorter support. -/
theorem resolve_pivots (hm : m ∉ Q) (horder : ∀ v ∈ Q, v < m)
    (hshift : ShiftedIn (insert m Q) F) (hinc : IncreasingOn (insert m Q) F)
    (hi : PairwiseIntersecting t F) {promoted : Family n}
    (hp : ∀ S ∈ promoted, S ⊆ Q ∧ Pivotal F m S)
    (hlegal : ∀ S ∈ promoted, ∀ T ∈ promoted, t ≤ (S ∩ T).card) :
    resolve Q F promoted ⊆ Q.powerset ∧
      IncreasingOn Q (resolve Q F promoted) ∧ PairwiseIntersecting t (resolve Q F promoted) := by
  have hOld (A : Finset (Fin n)) (hA : A ∈ F ∩ Q.powerset) : A ∈ F ∧ A ⊆ Q :=
    ⟨(mem_inter.mp hA).1, mem_powerset.mp (mem_inter.mp hA).2⟩
  constructor
  · intro A hA
    rcases mem_union.mp hA with hA | hA
    · exact (mem_inter.mp hA).2
    · exact mem_powerset.mpr (hp A hA).1
  constructor
  · intro A hA B hBQ hAB
    have hB' : B ⊆ insert m Q := hBQ.trans (subset_insert _ _)
    rcases mem_union.mp hA with hA | hA
    · exact mem_union_left _ (mem_inter.mpr
        ⟨hinc A (hOld A hA).1 B hB' hAB, mem_powerset.mpr hBQ⟩)
    · by_cases he : A = B
      · exact he ▸ mem_union_right _ hA
      · have hmB : m ∉ B := fun h => hm (hBQ h)
        have ho : ∀ v ∈ (insert m Q).erase m, v < m := by
          simpa [erase_insert hm] using horder
        have hb := pivotal_superset hshift hinc hmB ho hB' (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, he⟩)
          (hp A hA).2
        exact mem_union_left _ (mem_inter.mpr ⟨hb, mem_powerset.mpr hBQ⟩)
  · have hMix (A B : Finset (Fin n)) (hA : A ∈ F ∩ Q.powerset) (hB : B ∈ promoted) :
        t ≤ (A ∩ B).card := by
      have h := hi A (hOld A hA).1 (insert m B) (hp B hB).2.2
      have hmA : m ∉ A := fun h => hm ((hOld A hA).2 h)
      have he : A ∩ insert m B = A ∩ B := by
        ext x
        simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨ha, hb⟩ => ⟨ha, hb.resolve_left (fun hx => hmA (hx ▸ ha))⟩,
          fun ⟨ha, hb⟩ => ⟨ha, Or.inr hb⟩⟩
      simpa only [he] using h
    intro A hA B hB
    rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hB with hB | hB
    · exact hi A (hOld A hA).1 B (hOld B hB).1
    · exact hMix A B hA hB
    · rw [inter_comm]
      exact hMix B A hB hA
    · exact hlegal A hA B hB

end FranklWangUniform
