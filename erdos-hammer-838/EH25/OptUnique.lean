module

public import EH25.OptUniverse

/-! No multiplicities hidden in the canonical type enumeration. -/

@[expose] public section
namespace EH25.Opt

theorem tables_nodup {α : Type} (z : α) (choices : Nat → List α) (is : List Nat)
    (hu : is.Nodup) (hd : ∀ i, (choices i).Nodup) :
    (tables z choices is).Nodup := by
  induction is with
  | nil => simp [tables]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hu
    rw [tables]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (ih ht)
      intro f g hf hg ne eq
      apply ne
      funext j
      by_cases e : j = i
      · subst j
        rw [((tables_iff _ _ _ ht _).mp hf).2 i hi, ((tables_iff _ _ _ ht _).mp hg).2 i hi]
      · simpa only [if_neg e] using congrFun eq j
    · apply List.Pairwise.imp _ (hd i)
      intro x y ne f hf g hg eq
      obtain ⟨f',_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨g',_,rfl⟩ := List.mem_map.mp hg
      apply ne
      simpa using congrFun eq i

theorem Code.signs_nodup (r : Nat) : (signs r).Nodup := by
  apply tables_nodup _ _ _ List.nodup_range
  intro x
  apply tables_nodup _ _ _ List.nodup_range
  intro y
  apply tables_nodup _ _ _ List.nodup_range
  intro z
  unfold flags
  split <;> simp

theorem Code.codes_nodup (k B : Nat) : (codes k B).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      exact List.Pairwise.map _ (fun x y ne eq => ne (Code.mk.inj eq).2.2) (signs_nodup r)
    · have u : (stages k).Nodup := List.filter_sublist.nodup List.nodup_range
      apply List.Pairwise.imp _ (tables_nodup 0 (fun _ => stages k) _ List.nodup_range (fun _ => u))
      intro x y ne a ha b hb e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (Code.mk.inj e).2.1
  · apply List.Pairwise.imp _ List.nodup_range
    intro r s ne a ha b hb e
    obtain ⟨_,_,ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb'
    exact ne (Code.mk.inj e).1

end EH25.Opt
