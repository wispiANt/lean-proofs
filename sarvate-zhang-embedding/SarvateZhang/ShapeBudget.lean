module

public import SarvateZhang.CountingCongruence
public import SarvateZhang.EmptyLayer
public import SarvateZhang.GlueAlloc

@[expose] public section

namespace SarvateZhang

/-- After the per-group pair count is identified with a shape budget, the
counting predicate supplies the three conditions for the partition kernels. -/
theorem shapeBudget_of_countingPred {m n lam s e : ℕ} (h : OpenClass m n lam)
    (hp : CountingPred m n lam s) (he : countingGroupPairs n lam s = e) :
    m % 2 = lam % 2 ∧ e * m ≤ s.choose 2 * lam ∧ (e * m) % 3 = (s.choose 2 * lam) % 3 := by
  have hc := countingPred_residual_congr h hp
  have hb := hp.2.2.1
  rw [he, Nat.mul_comm m, Nat.mul_comm lam] at hc hb
  exact ⟨by have := h.2.1; have := h.2.2.2; omega, hb, hc⟩

theorem countingGroupPairs_zero_mod_one {n lam s : ℕ} (hn : n % 6 = 5)
    (hs : s % 6 = 0) (hlamResidue : lam % 6 = 1) (hb : s ≤ n - 1) :
    countingGroupPairs n lam s = s / 2 + 2 := by
  rw [countingGroupPairs_residue hn hb, show lam % 3 = 1 by omega,
    show s % 3 = 0 by omega, show s / 2 % 3 = 0 by omega]

theorem countingGroupPairs_zero_mod_five {n lam s : ℕ} (hn : n % 6 = 5)
    (hs : s % 6 = 0) (hlamResidue : lam % 6 = 5) (hb : s ≤ n - 1) :
    countingGroupPairs n lam s = s / 2 + 1 := by
  rw [countingGroupPairs_residue hn hb, show lam % 3 = 2 by omega,
    show s % 3 = 0 by omega, show s / 2 % 3 = 0 by omega]

theorem countingGroupPairs_two_mod_five {n lam s : ℕ} (hn : n % 6 = 5)
    (hs : s % 6 = 2) (hlamResidue : lam % 6 = 5) (hb : s ≤ n - 1) :
    countingGroupPairs n lam s = s / 2 + 1 := by
  rw [countingGroupPairs_residue hn hb, show lam % 3 = 2 by omega,
    show s % 3 = 2 by omega, show s / 2 % 3 = 1 by omega]

theorem IsLocalFill.liftIndexBySix {s n k lam : ℕ} {quota : Fin s → Fin s → ℕ}
    (hbase : ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B)
    (hempty : ∃ E : Blocks (Fin n ⊕ Fin s), IsLocalFill 6 (fun _ _ => 0) E)
    (hl : k ≤ lam) (hmod : k % 6 = lam % 6) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill lam quota B := by
  obtain ⟨B, hb⟩ := hbase
  obtain ⟨E, hE⟩ := hempty
  exact ⟨B + ((lam - k) / 6) • E, hb.add (hE.nsmul ((lam - k) / 6)) (by omega)
    (fun x y => by simp)⟩

#print axioms shapeBudget_of_countingPred

end SarvateZhang
