module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T U D : Digraph n}

/-- A degree minimizer whose surviving reachability relations cannot all be
weakly enlarged with a strict enlargement after some deletion of size below k. -/
def OptimalAt (k : Nat) (T D : Digraph n) : Prop :=
  Minimum T D ∧ ∀ U, Minimum U D →
    (∀ s : List (Fin n), s.Nodup → s.length < k → ∀ x y, Reach T s x y → Reach U s x y) →
    ∀ s : List (Fin n), s.Nodup → s.length < k → ∀ x y, Reach U s x y → Reach T s x y

abbrev Optimal (T D : Digraph n) : Prop := OptimalAt 3 T D

private abbrev Test (n : Nat) := List (Fin n) × Fin n × Fin n

private def deletions (n : Nat) : Nat → List (List (Fin n))
  | 0 => []
  | k + 1 => [] :: (List.finRange n).flatMap fun a => (deletions n k).map (a :: ·)

private theorem mem_deletions {k : Nat} (s : List (Fin n)) (lt : s.length < k) :
    s ∈ deletions n k := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [deletions]
    cases s with
    | nil => exact List.mem_cons.mpr (.inl rfl)
    | cons a l =>
      rw [List.length_cons] at lt
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,
        List.mem_map.mpr ⟨l,ih l (by omega),rfl⟩⟩))

private def tests (n k : Nat) : List (Test n) :=
  let vs := List.finRange n
  (deletions n k).flatMap fun s => vs.flatMap fun x => vs.map fun y => (s,x,y)

private theorem mem_tests {k : Nat} (s : List (Fin n)) (lt : s.length < k) (x y : Fin n) :
    (s,x,y) ∈ tests n k :=
  List.mem_flatMap.mpr ⟨s,mem_deletions s lt,List.mem_flatMap.mpr ⟨x,List.mem_finRange x,
    List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩⟩⟩

private def Failed (k : Nat) (T : Digraph n) (p : Test n) : Prop :=
  p.1.Nodup ∧ p.1.length < k ∧ ¬ Reach T p.1 p.2.1 p.2.2

private noncomputable def failures (k : Nat) (T : Digraph n) : List (Test n) :=
  (tests n k).filter fun p => decide (Failed k T p)

private theorem fewer_failures {k : Nat}
    (h : ∀ s : List (Fin n), s.Nodup → s.length < k → ∀ x y,
      Reach T s x y → Reach U s x y) :
    (failures k U).Sublist (failures k T) := by
  have eq : (failures k T).filter (fun p => decide (Failed k U p)) = failures k U := by
    unfold failures
    rw [List.filter_filter]
    apply congrArg (fun f => (tests n k).filter f)
    funext p
    by_cases bad : Failed k U p
    · have also : Failed k T p :=
        ⟨bad.1,bad.2.1,fun r => bad.2.2 (h _ bad.1 bad.2.1 _ _ r)⟩
      simp [bad,also]
    · simp [bad]
  rw [← eq]
  exact List.filter_sublist

/-- Among degree minimizers, minimize the number of unreachable triples.
Lists in different orders for the same deletion set cause no problem because
each strict gain removes an entry from a sublist. -/
theorem exists_optimal_at (k : Nat) (d : Semicomplete D) : ∃ T, OptimalAt k T D := by
  obtain ⟨T,m⟩ := exists_minimum d
  generalize eq : (failures k T).length = j
  induction j using Nat.strongRecOn generalizing T with
  | ind j ih =>
    by_cases lower : ∃ U, Minimum U D ∧ (failures k U).length < j
    · obtain ⟨U,u,lt⟩ := lower
      exact ih _ lt U u rfl
    refine ⟨T,m,?_⟩
    intro U u h s nd lt x y r
    have le : (failures k T).length ≤ (failures k U).length :=
      Nat.le_of_not_gt fun l => lower ⟨U,u,eq ▸ l⟩
    have same := (fewer_failures h).eq_of_length_le le
    apply Classical.byContradiction
    intro miss
    have bad : Failed k T (s,x,y) := ⟨nd,lt,miss⟩
    have mem : (s,x,y) ∈ failures k T :=
      List.mem_filter.mpr ⟨mem_tests s lt x y,decide_eq_true bad⟩
    rw [← same] at mem
    have fail : Failed k U (s,x,y) := of_decide_eq_true (List.mem_filter.mp mem).2
    exact fail.2.2 r

theorem exists_optimal (d : Semicomplete D) : ∃ T, Optimal T D :=
  exists_optimal_at 3 d

private theorem prepend {s : List (Fin n)} {x y z : Fin n} (hx : x ∉ s)
    (e : T x y) (p : Reach T s y z) : Reach T s x z := by
  induction p with
  | refl hy => exact .step (.refl hx) e hy
  | step _ f hw ih => exact .step ih f hw

theorem rev_reach {s : List (Fin n)} {x y : Fin n} (p : Reach T s x y) :
    Reach (rev T) s y x := by
  induction p with
  | refl hx => exact .refl hx
  | step _ e hz ih => exact prepend hz e ih

theorem rev_optimal {k : Nat} (opt : OptimalAt k T D) : OptimalAt k (rev T) (rev D) := by
  refine ⟨rev_minimum opt.1,?_⟩
  intro U m preserves s nd lt x y r
  have back := opt.2 (rev U) (rev_minimum m) (fun l nl hl a b p =>
    rev_reach (preserves l nl hl b a (rev_reach p))) s nd lt y x (rev_reach r)
  exact rev_reach back

end Spanning
