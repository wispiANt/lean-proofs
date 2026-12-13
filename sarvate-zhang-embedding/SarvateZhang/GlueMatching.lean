module

public import SarvateZhang.RoundRobin
public import SarvateZhang.ConsGlue

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Give each group its own round-robin factor and fill it using one old hub per group. -/
theorem works_mod_one_large {m n : ℕ} (hm : m % 6 = 1) (hn : n % 6 = 5)
    (hsize : m + 4 ≤ n) : Works m n 1 (m + 1) := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let g : Fin m ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let e : Fin (m + 1) ≃ Option (ZMod m) :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  let col := roundRobinColor (zmod_double_bijective (n := m) (by
    refine ⟨m / 2, ?_⟩; omega))
  have hc (i : Fin m) (x : Fin (m+1)) : ∃! y, y ≠ x ∧ col (e x) (e y) = g i := by
    obtain ⟨z, hz, hu⟩ := roundRobin_factorization _ (e x) (g i)
    refine ⟨e.symm z, ⟨?_, by simpa [col] using hz.2⟩, ?_⟩
    · intro h
      exact hz.1 (by simpa using congrArg e h)
    · intro y hy
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact hu _ ⟨fun h => hy.1 (e.injective h), hy.2⟩
  let p (i : Fin m) (x : Fin (m+1)) := (hc i x).exists.choose
  have hp (i : Fin m) (x : Fin (m+1)) : p i x ≠ x ∧ col (e x) (e (p i x)) = g i :=
    (hc i x).exists.choose_spec
  have hiff (i : Fin m) {x y : Fin (m+1)} (hxy : x ≠ y) :
      p i x = y ↔ col (e x) (e y) = g i := by
    constructor
    · rintro rfl
      exact (hp i x).2
    · intro h
      obtain ⟨z, hz, hu⟩ := hc i x
      exact (hu _ (hp i x)).trans (hu _ ⟨hxy.symm, h⟩).symm
  have hInv (i : Fin m) : Function.Involutive (p i) := by
    intro x
    apply (hiff i (hp i x).1).2
    exact (roundRobinColor_comm _ (e (p i x)) (e x)).trans (hp i x).2
  choose A hA using fun i => oneMatching hn (s := m+1) (by omega) (by omega)
    (p i) (hInv i) (fun x => (hp i x).1)
  apply works_of_localFills A hA 0 (by simp [IsTripleSystem])
  intro x y hxy
  let j := g.symm (col (e x) (e y))
  have hj : p j x = y := (hiff j hxy).2 (g.apply_symm_apply _).symm
  have hnot (i : Fin m) (hi : i ≠ j) : p i x ≠ y := by
    intro h
    apply hi
    exact g.injective (((hiff i hxy).1 h).symm.trans (g.apply_symm_apply _).symm)
  rw [Finset.sum_eq_single j (fun i _ hi => if_neg (hnot i hi)) (by simp)]
  simp [hj, pairMultiplicity]

#print axioms works_mod_one_large

end SarvateZhang
