module

public import SarvateZhang.MixedFour

@[expose] public section

namespace SarvateZhang

/-- Relabel the two ends of the doubled edge independently of the
matching through the new points. -/
theorem localDoubleFour_zero_at {n s : ℕ} [NeZero s]
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n % 6 = 5) (hnsize : s + 5 ≤ n)
    {a b : Fin s} (hab : a ≠ b) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 4 (doubleEdgeQuota a b) B := by
  classical
  obtain ⟨D, hD⟩ := localDoubleFour_zero hs hs30 hn hnsize
  let flip₀ : Equiv.Perm (Fin s) := Equiv.swap 0 a
  let z := flip₀ 1
  let flip₁ : Equiv.Perm (Fin s) := Equiv.swap z b
  let e := flip₀.trans flip₁
  have h01 : (0 : Fin s) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < s)] at hv
  have hza : z ≠ a := by
    intro h
    apply h01.symm
    apply flip₀.injective
    simpa [flip₀, z] using h
  have h₀ : e 0 = a := by
    change flip₁ (flip₀ 0) = a
    rw [show flip₀ 0 = a by simp [flip₀]]
    exact Equiv.swap_apply_of_ne_of_ne hza.symm hab
  have h₁ : e 1 = b := by simp [e, flip₁, z]
  refine ⟨_, hD.relabel e fun x y => ?_⟩
  rw [← h₀, ← h₁]
  simp [doubleEdgeQuota]

/-- A matching at index three and the doubled edge at index four can
be overlaid for either possible incidence of the doubled edge. -/
theorem localMixed_of_matchingThree {n s lam : ℕ}
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n % 6 = 5) (hnsize : s + 5 ≤ n)
    (hl : lam % 6 = 1) (hl7 : 7 ≤ lam)
    {a b : Fin s} (hab : a ≠ b) (p : Fin s → Fin s)
    (hm : ∃ M : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => if p x = y then 1 else 0) M) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill lam
      (fun x y => (if p x = y then 1 else 0) + doubleEdgeQuota a b x y) B := by
  let : NeZero s := ⟨by omega⟩
  obtain ⟨M, hM⟩ := hm
  obtain ⟨D, hD⟩ := localDoubleFour_zero_at hs hs30 hn hnsize hab
  exact IsLocalFill.liftIndexBySix ⟨M + D, hM.add hD rfl (fun _ _ => rfl)⟩
    (emptyLayer_zero hs (by omega) hn hnsize) hl7 (by simpa using hl.symm)

#print axioms localMixed_of_matchingThree

end SarvateZhang
