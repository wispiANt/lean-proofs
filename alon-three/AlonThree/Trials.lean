module

public import AlonThree.Erasure
public import AlonThree.Frame

@[expose] public section

/-! Converting trials that erase objects (whole slots or single vertices)
into a bound on the erased vertices. Trials may have the same outcome. -/

namespace AlonThree
open Finset

variable {Ω O V : Type} [Fintype Ω] [DecidableEq O] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p a : ℝ}

/-- Each vertex has an object whose removal erases it. The same object
may account for several vertices of a transversal. -/
theorem of_object_trials (hp : 0 < p) (hp' : p ≤ 1)
    (obj : V → O) (lost : Ω → Finset O) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cover : ∀ T : Finset O, p ^ T.card ≤ ∑ i with T ⊆ lost i, w i)
    (bad : Finset Ω) (small : (∑ i ∈ bad, w i) ≤ Real.exp (-a * Fintype.card V))
    (survive : ∀ i ∉ bad, ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧
      ∀ v ∈ I, obj v ∉ lost i) : Nonempty (ErasureBound G p a) := by
  classical
  let erased := fun i => univ.filter fun v => obj v ∈ lost i
  let good (E : Finset V) := ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ Disjoint E I
  let failure := univ.filter fun E => ¬good E
  refine ⟨{
    weight := fun E => ∑ i with erased i = E, w i
    nonneg := fun E => sum_nonneg fun i _ => hw i
    failure := failure
    survive := fun E h => by simpa [failure, good] using h
    cover := ?_
    small := ?_
  }⟩
  · intro P
    rw [sum_fiberwise_eq_sum_filter]
    refine (pow_le_pow_of_le_one hp.le hp' (card_image_le (s := P) (f := obj))).trans
      ((cover (P.image obj)).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)))
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
      fun v hv => mem_filter.mpr ⟨mem_univ _, h (mem_image_of_mem obj hv)⟩⟩⟩
  · rw [sum_fiberwise_eq_sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)) small
    intro i hi
    by_contra hn
    obtain ⟨I, hiI, havoid⟩ := survive i hn
    exact (mem_filter.mp (mem_filter.mp hi).2).2 ⟨I, hiI, disjoint_left.mpr
      (fun v hv hm => havoid v hm (mem_filter.mp hv).2)⟩

namespace Frame

variable {X P : Type} [Fintype X] [Fintype P] [DecidableEq X] [DecidableEq P]
    {s L loss k : ℕ}

/-- The erasure experiment at level zero gives the required certificate. -/
theorem erasure_bound (F : Frame X P V) (B : Block V G s L loss) (hcap : F.Cap s k)
    (hp : 0 < p) (hp' : p ≤ 1)
    (lost : Ω → Finset (X ⊕ P)) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cover : ∀ T : Finset (X ⊕ P), p ^ T.card ≤ ∑ i with T ⊆ lost i, w i)
    (bad : Finset Ω)
    (small : (∑ i ∈ bad, w i) ≤ Real.exp (-a * Fintype.card (Site X P V)))
    (hs : ∀ i ∉ bad, F.Success s L k (univ.filter fun x => Sum.inl x ∈ lost i)
      (univ.filter fun q => Sum.inr q ∈ lost i)) :
    Nonempty (ErasureBound (F.fill G) p a) := by
  apply of_object_trials hp hp' (Sum.elim Sum.inl fun z => Sum.inr z.1) lost w hw cover bad small
  intro i hi
  obtain ⟨eq, J, hj, he, hd⟩ := F.fill_success B hcap _ _ (hs i hi)
  refine ⟨J, eq.symm ▸ hj, ?_⟩
  rintro (x|⟨q,v⟩) hv hm
  · exact he x (mem_filter.mpr ⟨mem_univ _, hm⟩) hv
  · exact hd q (mem_filter.mpr ⟨mem_univ _, hm⟩) v hv

end Frame
end AlonThree
