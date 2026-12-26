module

public import KSBasic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Bipartite leaf deletion. A matching restricts by losing at most one edge.
On a maximum matching this loss is exact. Exposability is therefore preserved
in both directions for all surviving vertices. -/

namespace KS
open Finset
variable {L R : Type} [DecidableEq L] [DecidableEq R]
variable {E : L → R → Prop} {M : Finset (L × R)} {u : L} {v : R}

/-- Discard exactly the edges meeting either removed endpoint. -/
def restrictPair (M : Finset (L × R)) (u : L) (v : R) :=
  M.filter (fun e => e.1 ≠ u ∧ e.2 ≠ v)

theorem Matching.restrictPair (hm : Matching E M) (u : L) (v : R) :
    Matching (cut E u v) (KS.restrictPair M u v) where
  edge e he := ⟨hm.edge e (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  left e he f hf := hm.left e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  right e he f hf := hm.right e (mem_filter.mp he).1 f (mem_filter.mp hf).1

/-- All discarded edges share the centre, regardless of the side of the leaf. -/
theorem restrictPair_loss (h : Leaf E u v) (hm : Matching E M) :
    M.card ≤ (restrictPair M u v).card + 1 := by
  let p := fun e : L × R => e.1 ≠ u ∧ e.2 ≠ v
  have small : (M.filter fun e => ¬ p e).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨em,ep⟩ := mem_filter.mp he
    obtain ⟨fm,fp⟩ := mem_filter.mp hf
    rcases h.2 with l | r
    · have hv (a : L × R) (ha : a ∈ M) (hp : ¬p a) : a.2 = v := by
        by_cases eq : a.1 = u
        · exact l a.2 (eq ▸ hm.edge a ha)
        exact Classical.byContradiction fun ne => hp ⟨eq, ne⟩
      exact hm.right e em f fm ((hv e em ep).trans (hv f fm fp).symm)
    · have hu (a : L × R) (ha : a ∈ M) (hp : ¬p a) : a.1 = u := by
        by_cases eq : a.2 = v
        · exact r a.1 (eq ▸ hm.edge a ha)
        exact Classical.byContradiction fun ne => hp ⟨ne, eq⟩
      exact hm.left e em f fm ((hu e em ep).trans (hu f fm fp).symm)
  exact (card_filter_add_card_filter_not (s := M) p).symm.le.trans
    (Nat.add_le_add_left small _)

theorem extend_pair (euv : E u v) (hm : Matching (cut E u v) M) :
    Matching E (insert (u,v) M) ∧ (insert (u,v) M).card = M.card + 1 := by
  have fresh : (u,v) ∉ M := fun h => (hm.edge _ h).2.1 rfl
  refine ⟨?_, card_insert_of_notMem fresh⟩
  constructor
  · intro e he
    rcases mem_insert.mp he with rfl | h
    · exact euv
    exact (hm.edge _ h).1
  · intro e he f hf eq
    rcases mem_insert.mp he with rfl | eh <;> rcases mem_insert.mp hf with rfl | fh
    · rfl
    · exact False.elim ((hm.edge _ fh).2.1 eq.symm)
    · exact False.elim ((hm.edge _ eh).2.1 eq)
    exact hm.left _ eh _ fh eq
  · intro e he f hf eq
    rcases mem_insert.mp he with rfl | eh <;> rcases mem_insert.mp hf with rfl | fh
    · rfl
    · exact False.elim ((hm.edge _ fh).2.2 eq.symm)
    · exact False.elim ((hm.edge _ eh).2.2 eq)
    exact hm.right _ eh _ fh eq

variable [Fintype L] [Fintype R]

theorem nu_cut (h : Leaf E u v) : nu E = nu (cut E u v) + 1 := by
  apply Nat.le_antisymm
  · obtain ⟨M,hm,eq⟩ := maximum E
    rw [← eq]
    exact (restrictPair_loss h hm).trans (Nat.succ_le_succ (hm.restrictPair u v).le_nu)
  · obtain ⟨M,hm,eq⟩ := maximum (cut E u v)
    obtain ⟨ext,card⟩ := extend_pair h.1 hm
    rw [← eq, ← card]
    exact ext.le_nu

theorem restrict_maximum (h : Leaf E u v) (hm : Matching E M) (eq : M.card = nu E) :
    (restrictPair M u v).card = nu (cut E u v) := by
  apply Nat.le_antisymm (hm.restrictPair u v).le_nu
  have loss := restrictPair_loss h hm
  rw [eq, nu_cut h] at loss
  exact Nat.le_of_succ_le_succ loss

theorem lift_cut (h : Leaf E u v) {x : L} (ne : x ≠ u)
    (hx : Exposed (cut E u v) x) : Exposed E x := by
  obtain ⟨M,hm,eq,free⟩ := hx
  obtain ⟨ext,card⟩ := extend_pair h.1 hm
  refine ⟨_,ext,by rw [card,eq,nu_cut h],?_⟩
  intro e he
  rcases mem_insert.mp he with rfl | hem
  · exact ne.symm
  exact free _ hem

theorem project_cut (h : Leaf E u v) {x : L} (hx : Exposed E x) :
    Exposed (cut E u v) x := by
  obtain ⟨M,hm,eq,free⟩ := hx
  exact ⟨_,hm.restrictPair u v,restrict_maximum h hm eq,
    fun e he => free e (mem_filter.mp he).1⟩

theorem exposed_cut_iff (h : Leaf E u v) {x : L} (ne : x ≠ u) :
    Exposed (cut E u v) x ↔ Exposed E x :=
  ⟨lift_cut h ne, project_cut h⟩

/-- A centre adjacent to a right leaf is covered in every maximum matching. -/
theorem centre_locked (euv : E u v) (leaf : ∀ i, E i v → i = u) :
    ¬ Exposed E u := by
  rintro ⟨M,hm,eq,free⟩
  have cutM : Matching (cut E u v) M := by
    refine ⟨?_,hm.left,hm.right⟩
    intro e he
    exact ⟨hm.edge e he,free e he,fun ev => free e he (leaf e.1 (ev ▸ hm.edge e he))⟩
  have b := cutM.le_nu
  rw [eq,nu_cut (show Leaf E u v from ⟨euv, .inr leaf⟩)] at b
  exact Nat.not_succ_le_self _ b

variable {H : L → R → Prop} {k : ℕ}

omit [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
private theorem old_edge (p : Peels E H k) {i : L} {j : R} (h : H i j) : E i j := by
  induction p with
  | refl => exact h
  | step _ _ ih => exact (ih h).1

/-- Even after deleting arbitrary left vertices still incident in the final graph,
a left vertex outside that graph touching a surviving right vertex is covered by
every maximum matching. In the original peeling it had to be a centre. -/
theorem outside_locked_delete (p : Peels E H k) {x : L} {v : R}
    (ex : E x v) (live : ∃ u, H u v) (out : ∀ j, ¬ H x j)
    (S : Finset L) (hs : ∀ i ∈ S, ∃ j, H i j) :
    ¬ Exposed (fun i j => E i j ∧ i ∉ S) x := by
  induction p with
  | refl => exact False.elim (out v ex)
  | @step E H u w k h tail ih =>
    obtain ⟨z,hz⟩ := live
    have vw : v ≠ w := (old_edge tail hz).2.2
    have us : u ∉ S := by
      intro hu
      obtain ⟨j,hj⟩ := hs u hu
      exact (old_edge tail hj).2.1 rfl
    have pair : (fun i j => E i j ∧ i ∉ S) u w := ⟨h.1,us⟩
    by_cases xu : x = u
    · subst x
      rcases h.2 with l | r
      · exact False.elim (vw (l v ex))
      exact centre_locked pair (fun i hi => r i hi.1)
    have leaf : Leaf (fun i j => E i j ∧ i ∉ S) u w :=
      ⟨pair, h.2.imp (fun l j e => l j e.1) (fun r i e => r i e.1)⟩
    intro hfree
    have projected := project_cut leaf hfree
    have eq : cut (fun i j => E i j ∧ i ∉ S) u w =
        (fun i j => cut E u w i j ∧ i ∉ S) := by
      funext i j
      simp only [cut]
      exact propext ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩, fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩
    rw [eq] at projected
    exact ih ⟨ex,xu,vw⟩ ⟨z,hz⟩ out hs projected

theorem outside_locked (p : Peels E H k) {x : L} {v : R}
    (ex : E x v) (live : ∃ u, H u v) (out : ∀ j, ¬ H x j) :
    ¬ Exposed E x := by
  simpa using outside_locked_delete p ex live out ∅ (by simp)

#print axioms nu_cut
#print axioms exposed_cut_iff
#print axioms centre_locked
#print axioms outside_locked_delete
end KS
