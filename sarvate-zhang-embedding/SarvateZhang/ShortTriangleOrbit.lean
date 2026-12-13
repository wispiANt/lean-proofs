module

public import SarvateZhang.Cyclic
public import SarvateZhang.ConsLocal

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem shortOrbit_finLabel {n : ℕ} [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = (x.val : ZMod n) := by
  have h : (ZMod.finEquiv n x).val = x.val := by
    cases n with
    | zero => exact x.elim0
    | succ n => rfl
  rw [← h]
  exact (ZMod.natCast_zmod_val _).symm

private theorem shortOrbit_label {d : ℕ} [NeZero (3 * d)] (i : Fin 3) (r : Fin d) :
    ZMod.finEquiv (3 * d) (finProdFinEquiv (i, r)) =
      (r.val : ZMod (3 * d)) + (d : ZMod (3 * d)) * (i.val : ZMod (3 * d)) := by
  rw [shortOrbit_finLabel]
  simp [finProdFinEquiv, Nat.cast_add, Nat.cast_mul]

set_option maxHeartbeats 1600000 in
/-- The short orbit of (0, d, 2d) in order 3d covers precisely
the unsigned difference d. -/
theorem exists_shortTriangleOrbit (d : ℕ) (hd : 0 < d) :
    ∃ T : Blocks (ZMod (3 * d)), IsTripleSystem T ∧
      ∀ x y : ZMod (3 * d), x ≠ y → pairMultiplicity T x y = diffCount (d : ZMod (3 * d)) x y := by
  letI : NeZero (3 * d) := ⟨by omega⟩
  let e : Fin 3 × Fin d ≃ ZMod (3 * d) :=
    finProdFinEquiv.trans (ZMod.finEquiv (3 * d)).toEquiv
  let block (a : Fin d) : Finset (ZMod (3 * d)) :=
    Finset.univ.map ⟨fun i => e (i, a), fun i j h => congrArg Prod.fst (e.injective h)⟩
  let T : Blocks (ZMod (3 * d)) := ∑ a : Fin d, ({block a} : Blocks (ZMod (3 * d)))
  have hmem (r a : Fin d) (i : Fin 3) : e (i, r) ∈ block a ↔ r = a := by
    simp only [block, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => (congrArg Prod.snd (e.injective h)).symm,
      fun h => h.symm ▸ ⟨i, rfl⟩⟩
  refine ⟨T, isTripleSystem_sum _ _ (fun a _ => isTripleSystem_iff_mem.mpr (by simp [block])), ?_⟩
  intro x y hxy
  obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective y
  have hT : pairMultiplicity T (e (i, r)) (e (j, t)) = if r = t then 1 else 0 := by
    rw [show T = _ from rfl, pairMultiplicity_sum]
    have hh (a : Fin d) : pairMultiplicity ({block a} : Blocks (ZMod (3*d))) (e (i, r)) (e (j, t)) =
        if r = a ∧ t = a then 1 else 0 := by
      simp only [pairMultiplicity, Multiset.filter_singleton, hmem]
      split_ifs <;> simp
    simp only [hh]
    by_cases h : r = t
    · subst t
      simp
    · simp [show ∀ a : Fin d, ¬(r = a ∧ t = a) from fun _ h' => h (h'.1.trans h'.2.symm), h]
  rw [hT]
  have hv (i : Fin 3) (r : Fin d) :
      e (i, r) = (r.val : ZMod (3 * d)) + d * (i.val : ZMod (3 * d)) := shortOrbit_label i r
  have heq (i j : Fin 3) (r t : Fin d)
      (h : (d : ZMod (3 * d)) = e (j, t) - e (i, r)) : r = t := by
    have hdv : d ∣ 3 * d := dvd_mul_left _ _
    have hh : ((r.val + d * (i.val + 1) : ℕ) : ZMod (3*d)) =
        ((t.val + d * j.val : ℕ) : ZMod (3*d)) := by
      rw [hv, hv] at h
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_natCast_iff'] at hh
    have hm := congrArg (fun z : ℕ => z % d) hh
    simp only [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod_mod, Nat.mul_mod_right, Nat.add_zero] at hm
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt t.isLt, Nat.mul_comm] using hm)
  by_cases h : r = t
  · subst t
    have hij : i ≠ j := fun h => hxy (congrArg (fun k => e (k, r)) h)
    have hz : (d : ZMod (3 * d)) ≠ 0 := zmod_natCast_ne_zero hd (by omega)
    have h3 : (3 : ZMod (3 * d)) * d = 0 := by
      exact_mod_cast (ZMod.natCast_self (3 * d))
    have hdd : (2 : ZMod (3*d)) * d = -(d : ZMod (3*d)) := by linear_combination h3
    have hneg : (d : ZMod (3*d)) ≠ -d := by
      intro he
      have hf : (d : ZMod (3*d)) = 0 := by linear_combination h3 - he
      exact hz hf
    have hdiff (i j : Fin 3) :
        e (j, r) - e (i, r) = (d : ZMod (3*d)) * ((j.val : ZMod (3*d)) - i.val) := by
      rw [hv, hv]
      ring
    have hd₂ : (d : ZMod (3*d)) * 2 = -(d : ZMod (3*d)) := by linear_combination h3
    have hminusTwo : (d : ZMod (3*d)) * (-2) = (d : ZMod (3*d)) := by linear_combination -h3
    rw [ite_eq_left rfl, diffCount, hdiff, hdiff]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals norm_num [hd₂, hminusTwo, hneg, show (d : ZMod (3*d)) * (1 - 2) = -d by ring,
      show (d : ZMod (3*d)) * (2 - 1) = d by ring]
  · rw [ite_eq_right h, diffCount]
    have h₁ : (d : ZMod (3 * d)) ≠ e (j, t) - e (i, r) := fun h' => h (heq i j r t h')
    have h₂ : (d : ZMod (3 * d)) ≠ e (i, r) - e (j, t) := fun h' => h (heq j i t r h').symm
    simp [h₁, h₂]

#print axioms exists_shortTriangleOrbit

end SarvateZhang
