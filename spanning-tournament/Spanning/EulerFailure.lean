module

public import Spanning.EulerEvent
public import Spanning.EulerExpose
public import Spanning.EulerForestCount

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {D : Digraph n} {X : List (Fin n)} {s t : List (Token n)}
    {W : List (Option (Fin n))} {R : TokenEdges n}

/-- Only tokens entering X from an unlocked exterior vertex affect failure. -/
theorem fails_congr
    (same : ∀ i ∈ X, ∀ j ∈ groups D X, (some i,some j) ∈ s ↔ (some i,some j) ∈ t) :
    Fails D X k s ↔ Fails D X k t := by
  have any (j) (jg : j ∈ groups D X) : s.any (belongs X j) = t.any (belongs X j) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨⟨a,b⟩,mem,ok⟩
      obtain ⟨ax,rfl⟩ : a ∈ X.map some ∧ b = some j := of_decide_eq_true ok
      obtain ⟨i,ix,rfl⟩ := List.mem_map.mp ax
      exact ⟨_,(same i ix j jg).mp mem,ok⟩
    rintro ⟨⟨a,b⟩,mem,ok⟩
    obtain ⟨ax,rfl⟩ : a ∈ X.map some ∧ b = some j := of_decide_eq_true ok
    obtain ⟨i,ix,rfl⟩ := List.mem_map.mp ax
    exact ⟨_,(same i ix j jg).mpr mem,ok⟩
  have ht : hits (belongs X) (groups D X) s = hits (belongs X) (groups D X) t := by
    unfold hits
    rw [List.filter_congr any]
  unfold Fails
  rw [ht]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hs len j jg jt i ix
    obtain ⟨arc,m⟩ := hs len j jg ((any j jg).trans jt) i ix
    exact ⟨arc,(same i ix j jg).mp m⟩
  intro ht' len j jg js i ix
  obtain ⟨arc,m⟩ := ht' len j jg ((any j jg).symm.trans js) i ix
  exact ⟨arc,(same i ix j jg).mpr m⟩

theorem fails_tokens_perm (p : s.Perm t) : Fails D X k s ↔ Fails D X k t :=
  fails_congr fun _ _ _ _ => p.mem_iff

theorem fails_off (outside : ∀ i, i ∈ W ↔ i ∉ X.map some) :
    Fails D X k s ↔ Fails D X k (off Prod.fst W s) := by
  apply fails_congr
  intro i ix j _
  simp [off,outside,ix]

theorem fails_append (inside : ∀ x ∈ t, x.2 ∈ X.map some) :
    Fails D X k (s ++ t) ↔ Fails D X k s := by
  apply fails_congr
  intro i _ j jg
  have out : j ∉ X := (show j ∉ X ∧ ¬ PermEntry D X j from
    of_decide_eq_true (List.mem_filter.mp jg).2).1
  have absent : (some i,some j) ∉ t := fun m => by
    have := inside _ m
    simp [out] at this
  simp [absent]

theorem Fails.of_append (fail : Fails D X k (s ++ t)) (inside : ∀ x ∈ t, x.2 ∈ X.map some) :
    Fails D X k s := (fails_append inside).mp fail

/-- For a failing triple, any chosen free group supplies all three
entries. Its label belongs to the list of hits used in the budget. -/
theorem Fails.triple (fail : Fails D X k s) (nx : X.Nodup) (three : X.length = 3)
    (ext : ∀ i j, (some i,some j) ∈ ends R ↔ i ∈ X ∧ j ∉ X ∧ digons D j i) :
    Triple.Failure (realFree D X) Prod.snd (fun _ => False) R
      (k-1-(locked D X).length) s := by
  have all (x : Token n) (rx : realFree D X x) (xs : x ∈ s) :
      ∃ j ∈ groups D X, x.2 = some j ∧ s.any (belongs X j) = true ∧
      ∀ i ∈ X, digons D j i ∧ (some i,some j) ∈ s := by
    obtain ⟨j,jg,ok⟩ := rx
    have hit := List.any_eq_true.mpr (show ∃ y ∈ s, belongs X j y = true from ⟨x,xs,ok⟩)
    exact ⟨j,jg,(show x.1 ∈ X.map some ∧ x.2 = some j from of_decide_eq_true ok).2,
      hit,fail.2 three j jg hit⟩
  constructor
  · rintro x _ rx ⟨a,b⟩ _ ⟨l,_,ok⟩ eq xs
    obtain ⟨j,_,xj,_,full⟩ := all x rx xs
    obtain ⟨i,ix,ia⟩ := List.mem_map.mp
      (show a ∈ X.map some ∧ b = some l from of_decide_eq_true ok).1
    have bj : b = some j := eq.symm.trans xj
    rw [← ia,bj]
    exact (full i ix).2
  · exact fun _ _ _ h => False.elim h
  · intro x _ rx xs _
    obtain ⟨j,jg,xj,_,full⟩ := all x rx xs
    have out : j ∉ X := (show j ∉ X ∧ ¬ PermEntry D X j from
      of_decide_eq_true (List.mem_filter.mp jg).2).1
    let A : List (Token n) := X.map fun i => (some i,some j)
    have nd : A.Nodup := List.Pairwise.map _ (fun _ _ ne eq =>
      ne (Option.some.inj (congrArg Prod.fst eq))) nx
    have count : A.length ≤ Triple.groupSize (realFree D X) Prod.snd R x.2 := by
      apply nd.length_le_of_subset
      intro a ha
      obtain ⟨i,ix,rfl⟩ := List.mem_map.mp ha
      refine List.mem_filter.mpr ⟨(ext i j).mpr ⟨ix,out,(full i ix).1⟩,
        ?_⟩
      refine @decide_eq_true _ (@instDecidableAnd _ _ (propDecidable _) (propDecidable _)) ?_
      refine ⟨⟨j,jg,?_⟩,xj.symm⟩
      simp [belongs,ix]
    have len : A.length = 3 := by simp [A,three]
    omega
  · let H := (groups D X).filter fun j => s.any (belongs X j)
    refine ⟨H.map some,?_,?_⟩
    · rw [List.length_map]
      have count : (locked D X).length + H.length ≤ k-1 := fail.1
      omega
    intro x _ rx xs _
    obtain ⟨j,jg,xj,hit,_⟩ := all x rx xs
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨jg,hit⟩,xj.symm⟩

end Spanning.Euler
