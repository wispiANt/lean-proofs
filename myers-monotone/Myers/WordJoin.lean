module

public import Myers.WordBranches

@[expose] public section

/-! Keep the Boolean reductions opaque during elaboration of a join.
Only the small leaves of the proof tree use kernel evaluation. -/
namespace Myers.Payment

structure Group (ps : List (List ℕ)) (K : Word.Check) : Prop where
  passed : ps.all K = true

theorem Group.append {ps qs : List (List ℕ)} {K : Word.Check}
    (hp : Group ps K) (hq : Group qs K) : Group (ps ++ qs) K :=
  ⟨join hp.passed hq.passed⟩

theorem Group.cut {h B t d : ℕ} {ps qs : List (List ℕ)}
    (hp : Group ps (Word.level h t (Word.maxSize h (t+1)) B (Word.listed qs)))
    (hq : Group qs (run h B (t+1) d)) : Group ps (run h B t (d+1)) :=
  ⟨Payment.cut hp.passed hq.passed⟩

theorem Group.empty {K : Word.Check} : Group [] K := ⟨rfl⟩

theorem Group.start {h B : ℕ}
    (hb : Word.start h (Word.maxSize h 2) B (fun q => decide (q ∈ roots)) = true)
    (ht : Group roots (subtree h B h (terminal h))) :
    Word.search h B (Word.maxSize h) h (terminal h) = true :=
  compose hb ht.passed

end Myers.Payment
