module

public import DirectedLD.Projection
public import DirectedLD.Twins

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

theorem representatives (D : Finset V) :
    ∃ T : Finset V, (∀ v ∉ T, ∃ u ∈ T, u ∈ L v) ∧
      (∀ v ∉ T, ∀ w ∉ T, L v ∩ (T : Set V) = L w ∩ (T : Set V) → v = w) ∧
      T.card + ((P L D).erase ∅).card = Fintype.card V := by
  let K := (P L D).erase ∅
  have ex (p : ↥K) : ∃ v ∉ D, tr L D v = p.val := by
    obtain ⟨ne,h⟩ := mem_erase.mp p.property
    exact ((mem_P L).mp h).resolve_left ne
  choose f hf ef using ex
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext ((ef a).symm.trans (by rw [e,ef]))
  let U := univ.image f
  let T := univ \ U
  have dt : D ⊆ T := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact hf p hv
  have rep (v) (hv : v ∉ T) : ∃ p, f p = v := by
    have h : v ∈ U := by simpa [T] using hv
    obtain ⟨p,_,e⟩ := mem_image.mp h
    exact ⟨p,e⟩
  refine ⟨T,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,rfl⟩ := rep v hv
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp p.property).1
    rw [← ef] at hu
    exact ⟨u,dt ((mem_tr L).mp hu).1,((mem_tr L).mp hu).2⟩
  · intro v hv w hw e
    obtain ⟨p,rfl⟩ := rep v hv
    obtain ⟨q,rfl⟩ := rep w hw
    apply congrArg f
    apply Subtype.ext
    rw [← ef,← ef]
    apply shrink L dt
    ext z
    have h := Set.ext_iff.mp e z
    simp only [Set.mem_inter_iff,mem_coe] at h
    simp only [mem_tr]
    tauto
  · have c := card_sdiff_add_card_eq_card (subset_univ U)
    have eq : U.card = K.card := by
      unfold U
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    rw [eq,card_univ] at c
    exact c

theorem sources_card_le_one (open_inj : Function.Injective L) :
    ({v : V | L v = ∅} : Set V).ncard ≤ 1 := by
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  intro x y hx hy
  exact open_inj ((show L x = ∅ from hx).trans (show L y = ∅ from hy).symm)

/-- In a loopless digraph with distinct open and distinct closed predecessor
sets, there is a locating-dominating set of size at most (2n + sources)/3.
Here u ∈ L v means u sends an arc to v. -/
theorem bound (L : V → Set V)
    (loopless : ∀ v, v ∉ L v)
    (open_inj : Function.Injective L)
    (closed_inj : Function.Injective (fun v => insert v (L v))) :
    ∃ T : Finset V,
      (∀ v ∉ T, ∃ u ∈ T, u ∈ L v) ∧
      (∀ v ∉ T, ∀ w ∉ T,
        L v ∩ (T : Set V) = L w ∩ (T : Set V) → v = w) ∧
      3 * T.card ≤ 2 * Fintype.card V + ({v : V | L v = ∅} : Set V).ncard := by
  obtain ⟨D,o⟩ := optimal_exists L
  obtain ⟨T,dom,loc,c⟩ := representatives L D
  refine ⟨T,dom,loc,?_⟩
  have s : {v : V | L v = ∅} = (sources L : Set V) := by ext; simp
  rw [s,Set.ncard_coe_finset]
  have d := card_sdiff_add_card_eq_card o.src
  have b := columns L o
  have r := remainder L loopless open_inj closed_inj o
  have x := X_card L D
  have p := card_erase_add_one (zeroP (D := D) L)
  have q := card_erase_add_one (zeroQ (D := D) L)
  have part : (R L D).card + (X L D).card = (outside D).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have n : (outside D).card + D.card = Fintype.card V := by
    rw [outside,card_sdiff_add_card_eq_card (subset_univ D),card_univ]
  omega

/-- Source-free specialization of the directed bound. -/
theorem bound_source_free (L : V → Set V)
    (loopless : ∀ v, v ∉ L v)
    (open_inj : Function.Injective L)
    (closed_inj : Function.Injective (fun v => insert v (L v)))
    (free : ∀ v, (L v).Nonempty) :
    ∃ T : Finset V,
      (∀ v ∉ T, ∃ u ∈ T, u ∈ L v) ∧
      (∀ v ∉ T, ∀ w ∉ T,
        L v ∩ (T : Set V) = L w ∩ (T : Set V) → v = w) ∧
      3 * T.card ≤ 2 * Fintype.card V := by
  obtain ⟨T,d,l,n⟩ := bound L loopless open_inj closed_inj
  have e : {v : V | L v = ∅} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v => (free v).ne_empty
  exact ⟨T,d,l,by simpa [e] using n⟩
end DirectedLD
