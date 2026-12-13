module

public import Alspach.LiftConn

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph


/-! ## Lemma 3.1 -/

section Main
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]

theorem hamList_E (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q) {k : ℕ}
    (hk : k < 3) (hconn : (G H1 x p q k).Connected) :
    ∃ l : List (ZMod (m * x)), IsCycleList l ∧ l.length = m * x ∧
      (cycleEdges l).toFinset = E H1 x p q k := by
  obtain ⟨l, hl, hlen, he⟩ := exists_hamList (E H1 x p q k) (not_isDiag_E h)
    (fun v => by rw [card_neighbors h]; exact card_dirs_eq_two h hdeg hW v hk) hconn
  refine ⟨l, hl, by rw [hlen, ZMod.card], ?_⟩
  ext e; rw [List.mem_toFinset]; exact he e

/-- **Dean 2006, Lemma 3.1** (W-path translated to centre `c = q`): the three Hamilton cycles
`J1'`, `J2'`, `J3'` of `⟨{1, px, qx}⟩_{mx}`. -/
theorem lift (h : Hyp m x p q) (hH1 : H1 ⊆ circulant m {p, q}) (hdeg : Deg2 H1 p q)
    (hW : WPath H1 p q)
    (hc1 : ∀ i : ZMod m, i ≠ (q : ZMod m) → Relation.ReflTransGen (R1 H1 q) i 0)
    (hc2 : ∀ i : ZMod m, Relation.ReflTransGen (R2 H1 p q) i (cA m p q) ∨
      Relation.ReflTransGen (R2 H1 p q) i (cB m q))
    (hc3 : (Relation.ReflTransGen (R2 H1 p q) (cA m p q) 0 ∧
        Relation.ReflTransGen (R2 H1 p q) (cB m q) p) ∨
      (Relation.ReflTransGen (R2 H1 p q) (cA m p q) p ∧
        Relation.ReflTransGen (R2 H1 p q) (cB m q) 0)) :
    ∃ cs : List (List (ZMod (m * x))),
      IsDecomp (circulant (m * x) {1, p * x, q * x}) cs ∧
        cs.map List.length = [m * x, m * x, m * x] := by
  obtain ⟨l0, h0, len0, e0⟩ := hamList_E h hdeg hW (k := 0) (by omega)
    (J1_connected h hW hH1 hc1)
  obtain ⟨l1, h1, len1, e1⟩ := hamList_E h hdeg hW (k := 1) (by omega)
    (J2_connected h hW hc2 hc3)
  obtain ⟨l2, h2, len2, e2⟩ := hamList_E h hdeg hW (k := 2) (by omega) (J3_connected h)
  have d0 := isDecomp_single h0
  have d1 := isDecomp_single h1
  have d2 := isDecomp_single h2
  rw [e0] at d0
  rw [e1] at d1
  rw [e2] at d2
  have d01 := d0.append d1 (disjoint_E h (by omega))
  have d012 := d01.append d2 (Finset.disjoint_union_left.2
    ⟨disjoint_E h (by omega), disjoint_E h (by omega)⟩)
  refine ⟨[l0, l1, l2], ?_, by simp [len0, len1, len2]⟩
  rw [E_union h]
  simpa using d012

end Main

end Dean
end Alspach
