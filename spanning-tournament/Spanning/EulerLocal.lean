module

public import Spanning.EulerExpose
public import Spanning.EulerEvent
public import Spanning.EulerLargeCount
public import Spanning.EulerTripleCount
public import Spanning.EulerBudget

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {P X : List (Fin n)} {D : Digraph n} {I R : TokenEdges n}

noncomputable def flag (D : Digraph n) (X : List (Fin n)) (k : Nat) (s : List (Token n)) :=
  if Fails D X k s then 1 else 0

noncomputable def localTest (D : Digraph n) (P X : List (Fin n)) (k : Nat)
    (I : TokenEdges n) (s t : List (Token n)) :=
  if t ⊆ ends I then
    charge Prod.fst (tokenHalf D P) (X.map some) (flag D X k) (s++t) else 0

theorem sum_local (D : Digraph n) (P X : List (Fin n)) (k : Nat) (R I : TokenEdges n) :
    pairSum (R++I) (charge Prod.fst (tokenHalf D P) (X.map some) (flag D X k)) =
    pairSum R (fun s => pairSum I (localTest D P X k I s)) := by
  rw [pairSum_append]
  apply pairSum_support
  intro s _ _
  apply pairSum_support
  intro t sub _
  simp [localTest,sub]

theorem local_small (s t) : localTest D P X k I s t ≤ 1 := by
  unfold localTest charge flag
  split <;> (try split) <;> (try split) <;> omega

theorem local_pos {s t} (pos : 0 < localTest D P X k I s t) :
    t ⊆ ends I ∧ Balanced Prod.fst (tokenHalf D P) (X.map some) (s++t) ∧ Fails D X k (s++t) := by
  unfold localTest charge flag at pos
  split at pos <;> try contradiction
  split at pos <;> try contradiction
  split at pos <;> try contradiction
  exact ⟨by assumption,by assumption,by assumption⟩

theorem local_fixed (s) : FixedCounts Prod.fst (X.map some) (localTest D P X k I s) := by
  intro t r ht hr v hv
  have a := (local_pos ht).2.1 v hv
  have b := (local_pos hr).2.1 v hv
  rw [List.filter_append,List.length_append] at a b
  have eq := Nat.add_left_cancel (a.trans b.symm)
  unfold countAt
  have fe : (fun i : Token n => @decide (i.fst = v) (Classical.propDecidable _)) = atSite Prod.fst v := by
    funext i
    simp [atSite]
  rw [fe]
  exact eq

theorem some_nodup (nx : X.Nodup) : (X.map some).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) nx

theorem apart (X : List (Fin n)) (i) (_ : i ∈ groups D X) (j) (_ : j ∈ groups D X)
    (ne : i ≠ j) (x) (a : belongs X i x = true) (b : belongs X j x = true) : False := by
  simp [belongs] at a b
  exact ne (Option.some.inj (a.2.symm.trans b.2))

end Spanning.Euler
