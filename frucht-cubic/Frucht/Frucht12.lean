module

public import Frucht.Witness
public import Frucht.ShortCycle

@[expose] public section

namespace Frucht

/-- The cycle-triple table in vertex label order A B C D E F G H J K L M. -/
def witness12CycleTable (v : Fin 12) : List Nat :=
  ([[4, 5, 7], [4, 5, 6], [5, 5, 6], [3, 5, 5], [3, 4, 5], [3, 4, 5],
    [3, 6, 7], [3, 6, 7], [3, 5, 6], [3, 5, 6], [3, 5, 6], [3, 5, 6]] :
    List (List Nat)).getD v.val []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- W5: The sorted shortest-cycle triple at each vertex of the 12-vertex witness. -/
theorem witness12_shortestCycleTriple (v : Fin 12) :
    shortestCycleTriple witness12 v = witness12CycleTable v := by
  fin_cases v <;> decide +kernel

/-- The shortest-cycle classes of the 12-vertex witness, in label order. -/
def witness12CycleClass (v : Fin 12) : Fin 7 :=
  ([0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6] : List (Fin 7)).getD v.val 0

/-- W5: The seven classes A / B / C / D / EF / GH / JKLM have distinct triples. -/
theorem witness12_shortestCycleTriple_eq_iff_class (u v : Fin 12) :
    shortestCycleTriple witness12 u = shortestCycleTriple witness12 v ↔
      witness12CycleClass u = witness12CycleClass v := by
  rw [witness12_shortestCycleTriple, witness12_shortestCycleTriple]
  have cert : ∀ a b : Fin 12,
      witness12CycleTable a = witness12CycleTable b ↔ witness12CycleClass a = witness12CycleClass b := by
    decide
  exact cert u v

/-- W7: Every automorphism of the 12-vertex witness is the identity. -/
theorem witness12_aut_eq_one (e : witness12 ≃g witness12) : e = 1 := by
  have cls (v : Fin 12) : witness12CycleClass (e v) = witness12CycleClass v :=
    (witness12_shortestCycleTriple_eq_iff_class (e v) v).mp (shortestCycleTriple_map e v)
  have singleton (v : Fin 12)
      (unique : ∀ x, witness12CycleClass x = witness12CycleClass v → x = v) : e v = v :=
    unique _ (cls v)
  have adj (u v : Fin 12) (hu : e u = u) (huv : witness12.Adj u v) :
      witness12.Adj u (e v) := hu ▸ e.map_rel_iff.mpr huv
  have neighbor (u v : Fin 12) (hu : e u = u) (huv : witness12.Adj u v)
      (unique : ∀ x, witness12CycleClass x = witness12CycleClass v →
        witness12.Adj u x → x = v) : e v = v :=
    unique _ (cls v) (adj u v hu huv)
  have hA : e 0 = 0 := singleton 0 (by decide)
  have hB : e 1 = 1 := singleton 1 (by decide)
  have hC : e 2 = 2 := singleton 2 (by decide)
  have hD : e 3 = 3 := singleton 3 (by decide)
  have hE : e 4 = 4 := neighbor 0 4 hA (by decide) (by decide)
  have hF : e 5 = 5 := neighbor 1 5 hB (by decide) (by decide)
  have hG : e 6 = 6 := neighbor 4 6 hE (by decide) (by decide)
  have hH : e 7 = 7 := neighbor 6 7 hG (by decide) (by decide)
  -- J is the common neighbor of C and H. K is the other JKLM neighbor of H.
  have certJ : ∀ x, witness12.Adj 2 x → witness12.Adj 7 x → x = 8 := by decide
  have hJ : e 8 = 8 := certJ _ (adj 2 8 hC (by decide)) (adj 7 8 hH (by decide))
  have certK : ∀ x, witness12CycleClass x = witness12CycleClass 9 →
      witness12.Adj 7 x → x ≠ 8 → x = 9 := by decide
  have hK : e 9 = 9 := certK _ (cls 9) (adj 7 9 hH (by decide)) (by
    intro h
    exact (by decide : (9 : Fin 12) ≠ 8) (e.injective (h.trans hJ.symm)))
  have hM : e 11 = 11 := neighbor 0 11 hA (by decide) (by decide)
  have certL : ∀ x, witness12.Adj 3 x → witness12.Adj 11 x → x = 10 := by decide
  have hL : e 10 = 10 := certL _ (adj 3 10 hD (by decide)) (adj 11 10 hM (by decide))
  have fixed (v : Fin 12) : e v = v := by
    fin_cases v <;> assumption
  ext v
  exact congrArg Fin.val (fixed v)

/-- W10: The automorphism group of the witness is isomorphic to any group of order one. -/
def witness12_aut_mulEquiv {G : Type*} [Group G] [Finite G] (h : Nat.card G = 1) :
    (witness12 ≃g witness12) ≃* G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hG : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← Nat.card_eq_fintype_card, h])
  exact {
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun e => (witness12_aut_eq_one e).symm
    right_inv := fun g => hG.elim 1 g
    map_mul' := by simp }

#print axioms witness12_shortestCycleTriple
#print axioms witness12_shortestCycleTriple_eq_iff_class
#print axioms witness12_aut_eq_one
#print axioms witness12_aut_mulEquiv

end Frucht
