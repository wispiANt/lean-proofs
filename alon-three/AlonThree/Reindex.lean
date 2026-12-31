module

public import AlonThree.Result

@[expose] public section

/-! # Reindexing child slots for a descent

Only the slot names change. In particular the physical sample space,
the exterior, and the event on which the child succeeds stay fixed.
-/

namespace AlonThree
open Finset
open scoped Classical

variable {X P Q V : Type} {s L k : ℕ}

namespace Frame

def number (F : Frame X P V) (e : P ≃ Q) : Frame X Q V where
  exterior := F.exterior
  contact x j := F.contact x (e.symm j)

theorem number_cap [Fintype P] [Fintype Q] (F : Frame X P V) (e : P ≃ Q)
    (bound : F.Cap s k) : (F.number e).Cap s k := by
  intro I U hi hu hc
  rw [← Equiv.sum_comp e (fun j => (U j).card)]
  apply bound I (fun p => U (e p)) hi (fun p => hu _)
  intro x hx p v hv h
  exact hc x hx (e p) v hv (by simpa [number] using h)

theorem number_success (F : Frame X P V) (e : P ≃ Q) {E : Finset X} {D : Finset P}
    (suc : F.Success s L k E D) :
    (F.number e).Success s L k E (D.map e.toEmbedding) := by
  obtain ⟨I,R,A,hi,he,hd,hs,hc⟩ := suc
  refine ⟨I,R.map e.toEmbedding,fun j => A (e.symm j),hi,he,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro j hj hjd
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hj
    exact disjoint_left.mp hd hp ((mem_map' e.toEmbedding).mp hjd)
  · rwa [card_map]
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hj
    simpa [number] using hc p hp

end Frame

namespace MixedTrial

variable [DecidableEq X] [DecidableEq P] [DecidableEq Q] {p q : ℝ}

def number (T : MixedTrial X P p q) (e : P ≃ Q) : MixedTrial X Q p q where
  Ω := T.Ω
  w := T.w
  nonneg := T.nonneg
  total := T.total
  sites := T.sites
  slots i := (T.slots i).map e.toEmbedding
  cover := by
    intro E D
    have sub (i : T.Ω) : D ⊆ (T.slots i).map e.toEmbedding ↔
        D.map e.symm.toEmbedding ⊆ T.slots i := by
      constructor
      · intro h x hx
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
        obtain ⟨a,ha,rfl⟩ := mem_map.mp (h hj)
        simpa using ha
      · intro h j hj
        exact mem_map.mpr ⟨e.symm j,h (mem_map_of_mem e.symm.toEmbedding hj),e.apply_symm_apply j⟩
    simp_rw [sub]
    rw [T.cover,card_map]

end MixedTrial

namespace Plan.Result

variable {c p q : ℝ} {v y n z : ℕ} {a : Stage c v}
    (child : Result a p q y n z)

noncomputable abbrev numbered := child.F.number (Fintype.equivFin child.P)

noncomputable abbrev numberedTrial := child.trial.number (Fintype.equivFin child.P)

theorem number_spec :
    child.numbered.Cap a.s child.k ∧
    (∀ ⦃x y⦄, child.numbered.exterior.Adj x y → child.col x ≠ child.col y) ∧
    (∀ x u w, child.numbered.contact x u w → child.col x ≠ a.A.color w) ∧
    Descent.Balanced child.col ∧
    (∑ i with ¬child.numbered.Success a.s a.L child.k
      (child.numberedTrial.sites i) (child.numberedTrial.slots i), child.numberedTrial.w i)
      ≤ Real.exp (-((Fintype.card (Frame.Site child.X child.P a.V) : ℝ) / 2^z)) := by
  refine ⟨child.F.number_cap _ child.cap,child.proper,
    fun x u w => child.contact x ((Fintype.equivFin child.P).symm u) w,child.balanced,?_⟩
  rw [← neg_div]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => child.trial.nonneg i))
    child.small
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (child.F.number_success _ (child.success i hn))

end Plan.Result
end AlonThree
