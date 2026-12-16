module

public import FT.Counts

@[expose] public section

/-!
## Projection onto the pivot in primal coordinates

Taking the annihilator exchanges the quotient projection with intersection.
The full preimage of a projected family among complementary-rank neighbours
has exactly its density. To see this, extend an automorphism of the pivot to
the entire space, giving a bijection between any two fibres.
-/

noncomputable section
open Module Finset
open scoped Classical

namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a b h : ℕ}

def projected (h : ℕ) (A : Gr K V a) (F : Finset (Gr K V b)) : Finset (Gr K A.val h) :=
  univ.filter fun T => ∃ B ∈ F, B.val.comap A.val.subtype = T.val

@[simp] theorem mem_projected {A : Gr K V a} {F : Finset (Gr K V b)} {T : Gr K A.val h} :
    T ∈ projected h A F ↔ ∃ B ∈ F, B.val.comap A.val.subtype = T.val := by
  simp [projected]

namespace Pivot
variable (A : Gr K V a)

def good (b : ℕ) : Finset (Gr K V b) :=
  univ.filter fun B => A.val ⊔ B.val = ⊤

def fiber (b : ℕ) (T : Gr K A.val h) : Finset (Gr K V b) :=
  (good A b).filter fun B => B.val.comap A.val.subtype = T.val

@[simp] lemma mem_good {B : Gr K V b} : B ∈ good A b ↔ A.val ⊔ B.val = ⊤ := by
  simp [good]

omit [Fintype K] [FiniteDimensional K V] in
lemma comap_iff (B : Gr K V b) (T : Gr K A.val h) :
    B.val.comap A.val.subtype = T.val ↔ A.val ⊓ B.val = T.val.map A.val.subtype := by
  rw [← Submodule.map_comap_subtype,
    (Submodule.map_injective_of_injective A.val.subtype_injective).eq_iff]

lemma good_rank (hh : a+b = finrank K V + h) {B : Gr K V b} (hg : B ∈ good A b) :
    finrank K (B.val.comap A.val.subtype) = h := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq A.val B.val
  rw [A.property, B.property, (mem_good A).mp hg, finrank_top] at he
  rw [← A.val.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

lemma uniform (b : ℕ) (S T : Gr K A.val h) :
    (fiber A b S).card = (fiber A b T).card := by
  obtain ⟨f,hf⟩ := aut_exists (S.property.trans T.property.symm)
  obtain ⟨e,he⟩ := extend_space_iso f
  let E := Submodule.orderIsoMapComap e
  have hA : E A.val = A.val := by
    change A.val.map e.toLinearMap = A.val
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change e (⟨x,hx⟩ : A.val).val ∈ A.val
      rw [he]
      exact Subtype.property _
    · intro hy
      refine ⟨(f.symm ⟨y,hy⟩).val, Subtype.property _, ?_⟩
      change e _ = y
      rw [he, f.apply_symm_apply]
  have hS : E (S.val.map A.val.subtype) = T.val.map A.val.subtype := by
    have heq : e.toLinearMap.comp A.val.subtype = A.val.subtype.comp f.toLinearMap :=
      LinearMap.ext he
    change (S.val.map A.val.subtype).map e.toLinearMap = _
    rw [← Submodule.map_comp, heq, Submodule.map_comp, hf]
  refine card_equiv (grAut e b) fun B => ?_
  simp only [fiber, mem_filter, mem_good, comap_iff]
  change _ ↔ A.val ⊔ E B.val = ⊤ ∧ A.val ⊓ E B.val = _
  rw [← E.injective.eq_iff (a := A.val ⊔ B.val),
      ← E.injective.eq_iff (a := A.val ⊓ B.val), E.map_sup, E.map_inf, hS, hA, E.map_top]

def lift (b : ℕ) (S : Finset (Gr K A.val h)) := S.biUnion (fiber A b)

lemma lift_card (b : ℕ) (S : Finset (Gr K A.val h)) (T : Gr K A.val h) :
    (lift A b S).card = S.card * (fiber A b T).card := by
  have hp : (↑S : Set (Gr K A.val h)).PairwiseDisjoint (fiber A b) := by
    intro X _ Y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro B hb hc
    exact hxy (Subtype.ext ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2))
  rw [lift, card_biUnion hp]
  simp_rw [fun X : Gr K A.val h => uniform A b X T]
  simp

lemma lift_all (hh : a+b = finrank K V + h) :
    lift A b (univ : Finset (Gr K A.val h)) = good A b := by
  ext B
  constructor
  · intro hb
    obtain ⟨T,_,ht⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp ht).1
  · intro hb
    exact mem_biUnion.mpr ⟨⟨_,good_rank A hh hb⟩,mem_univ _,mem_filter.mpr ⟨hb,rfl⟩⟩

lemma lift_subset (S : Finset (Gr K A.val h)) : lift A b S ⊆ good A b := by
  intro B hb
  obtain ⟨_,_,ht⟩ := mem_biUnion.mp hb
  exact (mem_filter.mp ht).1

lemma lift_mem {F : Finset (Gr K V b)} (hh : a+b = finrank K V + h)
    {B : Gr K V b} (hg : B ∈ good A b) :
    B ∈ lift A b (projected h A F) ↔ ∃ D ∈ F, A.val ⊓ D.val = A.val ⊓ B.val := by
  let T : Gr K A.val h := ⟨_,good_rank A hh hg⟩
  constructor
  · intro hb
    obtain ⟨U,hu,hb'⟩ := mem_biUnion.mp hb
    obtain ⟨D,hd,he⟩ := mem_projected.mp hu
    exact ⟨D,hd,((comap_iff A D U).mp he).trans
      ((comap_iff A B U).mp (mem_filter.mp hb').2).symm⟩
  · rintro ⟨D,hd,he⟩
    exact mem_biUnion.mpr ⟨T,mem_projected.mpr ⟨D,hd,(comap_iff A D T).mpr
      (he.trans ((comap_iff A B T).mp rfl))⟩,mem_filter.mpr ⟨hg,rfl⟩⟩

lemma good_map (ha : a ≤ finrank K V) (hb : b ≤ finrank K V) :
    (good A b).map (annGr hb).toEmbedding =
      neighbors (finrank K V - b) (annGr ha A).val := by
  ext D
  obtain ⟨B,rfl⟩ := (annGr hb).surjective D
  erw [Finset.mem_map' (annGr hb).toEmbedding, mem_good, neighbors, mem_filter,
    and_iff_right (mem_univ _)]
  change A.val ⊔ B.val = ⊤ ↔ Disjoint A.val.dualAnnihilator B.val.dualAnnihilator
  rw [disjoint_iff, ← Submodule.dualAnnihilator_sup_eq, Submodule.dualAnnihilator_eq_bot_iff]

lemma good_pos (ha : a ≤ finrank K V) (hb : b ≤ finrank K V)
    (hh : a+b = finrank K V + h) : (0 : ℝ) < (good A b).card := by
  rw [← card_map (annGr hb).toEmbedding, good_map A ha hb]
  exact_mod_cast disj_card_pos _ (by rw [Subspace.dual_finrank_eq]; omega)

lemma lift_avg (ha : a ≤ finrank K V) (hb : b ≤ finrank K V)
    (hh : a+b = finrank K V + h) (S : Finset (Gr K A.val h)) :
    (∑ B ∈ good A b, ind (lift A b S) B) / (good A b).card = dens S := by
  have hl : (∑ B ∈ good A b, ind (lift A b S) B) = ((lift A b S).card : ℝ) := by
    rw [← sum_subset (lift_subset (b := b) A S) (fun B _ h => by simp [ind, h])]
    simp [ind]
  have hn : h ≤ finrank K A.val := by rw [A.property]; omega
  have ht : (0 : ℝ) < Fintype.card (Gr K A.val h) := by exact_mod_cast gr_card_pos hn
  obtain ⟨T⟩ := gr_nonempty hn
  rw [hl, dens, div_eq_div_iff (good_pos A ha hb hh).ne' ht.ne']
  rw [lift_card A b S T, ← lift_all A hh, lift_card A b _ T, card_univ]
  push_cast
  ring

end Pivot

open Pivot
variable (A : Gr K V a) (F : Finset (Gr K V b))
    (ha : a ≤ finrank K V) (hb : b ≤ finrank K V) (hh : a+b = finrank K V + h)
    (f : Gr K (Dual K V) (finrank K V - b) → ℝ)
    (hf : ∀ B, f B ≤ ind (F.map (annGr hb).toEmbedding) B)

private lemma disjAvg_good :
    disjAvg (finrank K V - a) f (annGr ha A) =
    (∑ B ∈ good A b, f (annGr hb B)) / (good A b).card := by
  rw [disjAvg, ← good_map A ha hb, card_map, sum_map]
  rfl

include hf hh

private lemma lift_le : ∀ B ∈ good A b, f (annGr hb B) ≤ ind (lift A b (projected h A F)) B := by
  intro B hg
  apply (hf _).trans
  have hi : B ∈ F → B ∈ lift A b (projected h A F) :=
    fun hm => (lift_mem A hh hg).mpr ⟨B,hm,rfl⟩
  by_cases hB : B ∈ F
  · simp [ind, hB, hi hB]
  · simp [ind, hB]
    split <;> simp

theorem projected_bound :
    disjAvg (finrank K V - a) f (annGr ha A) ≤ dens (projected h A F) := by
  rw [disjAvg_good A ha hb, ← lift_avg A ha hb hh]
  exact div_le_div_of_nonneg_right (sum_le_sum (lift_le A F hb hh f hf)) (by positivity)

theorem projected_fiber
    (he : disjAvg (finrank K V - a) f (annGr ha A) = dens (projected h A F)) :
    ∀ B C : Gr K (Dual K V) (finrank K V - b),
    Disjoint (annGr ha A).val B.val → Disjoint (annGr ha A).val C.val →
    (annGr ha A).val ⊔ B.val = (annGr ha A).val ⊔ C.val →
    (B ∈ F.map (annGr hb).toEmbedding ↔ C ∈ F.map (annGr hb).toEmbedding) := by
  rw [disjAvg_good A ha hb, ← lift_avg A ha hb hh,
    div_left_inj' (good_pos A ha hb hh).ne',
    sum_eq_sum_iff_of_le (lift_le A F hb hh f hf)] at he
  have hfib (B D : Gr K V b) (hg : B ∈ good A b) (heq : A.val ⊓ D.val = A.val ⊓ B.val)
      (hd : D ∈ F) : B ∈ F := by
    have hi := (lift_mem A hh hg (F := F)).mpr ⟨D,hd,heq⟩
    have hB := (he B hg).ge.trans (hf (annGr hb B))
    by_contra hnot
    simp [ind, hi, hnot] at hB
    linarith
  intro B C hB hC hBC
  obtain ⟨X,rfl⟩ := (annGr hb).surjective B
  obtain ⟨Y,rfl⟩ := (annGr hb).surjective C
  change Disjoint A.val.dualAnnihilator X.val.dualAnnihilator at hB
  change Disjoint A.val.dualAnnihilator Y.val.dualAnnihilator at hC
  rw [disjoint_iff, ← Submodule.dualAnnihilator_sup_eq,
    Submodule.dualAnnihilator_eq_bot_iff] at hB hC
  change A.val.dualAnnihilator ⊔ X.val.dualAnnihilator =
    A.val.dualAnnihilator ⊔ Y.val.dualAnnihilator at hBC
  rw [← Subspace.dualAnnihilator_inf_eq, ← Subspace.dualAnnihilator_inf_eq,
    Subspace.dualAnnihilator_inj] at hBC
  erw [mem_map' (annGr hb).toEmbedding, mem_map' (annGr hb).toEmbedding]
  exact ⟨hfib Y X ((mem_good A).mpr hC) hBC, hfib X Y ((mem_good A).mpr hB) hBC.symm⟩

end FT
