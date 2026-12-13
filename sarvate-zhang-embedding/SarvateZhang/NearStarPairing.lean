module

public import SarvateZhang.EvenReflection
public import SarvateZhang.NearStarSkolem

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- A two-hole starter on an even cyclic group. -/
abbrev NearStarPairing (m : ℕ) := Fin (m-1) × Bool ↪ ZMod (2*m)

def pairingSum {m : ℕ} (B : NearStarPairing m) (f : ZMod (2*m) → ℕ) : ℕ :=
  ∑ i : Fin (m-1), f (B (i,true)-B (i,false))

/-- Pairings indexed by any type with the right cardinality are interchangeable. -/
theorem exists_nearStarPairing_of_card {m : ℕ} {I : Type*} [Fintype I]
    (B : I × Bool ↪ ZMod (2*m)) (hI : Fintype.card I = m-1) :
    ∃ C : NearStarPairing m, ∀ f, pairingSum C f = ∑ i : I, f (B (i,true)-B (i,false)) := by
  let e : Fin (m-1) ≃ I := Fintype.equivOfCardEq (by simp [hI])
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  let C := E.toEmbedding.trans B
  refine ⟨C,fun f => ?_⟩
  unfold pairingSum
  exact Equiv.sum_comp e (fun x => f (B (x,true)-B (x,false)))

/-- The required aggregate difference count. The antipodal difference is
stored once because its development supplies both incidences. -/
def NearStarPairingBalance (r : ℕ) (A B : NearStarPairing (3*r)) : Prop :=
  ∀ f : ZMod (2*(3*r)) → ℕ,
    pairingSum A f + pairingSum B f + f (2*r : ℕ) =
      2*(∑ d ∈ Finset.Icc 1 (3*r-1), f (d : ZMod (2*(3*r)))) + f (3*r : ℕ)

theorem exists_nearStarPairings_skolem {r : ℕ} (hr : 4 ≤ r) (hmod : r % 8 = 0) :
    ∃ A B : NearStarPairing (3*r), NearStarPairingBalance r A B := by
  let m := 3*r
  let D := Finset.Icc 1 m
  let S := D.erase (2*r)
  have h2 : 2*r ∈ D := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hm : m ∉ Finset.Icc 1 (m-1) := by simp [Finset.mem_Icc]; omega
  have hD : D = insert m (Finset.Icc 1 (m-1)) := by
    ext d
    simp only [D,Finset.mem_Icc,Finset.mem_insert]
    omega
  obtain ⟨U,hU⟩ := exists_skolemStarEmbedding (m := m) (by omega) S (Finset.erase_subset _ _)
  obtain ⟨B,hB⟩ := exists_nearStarPairing_of_card U (by
    rw [Fintype.card_coe,Finset.card_erase_of_mem h2,show D.card = m by simp [D,Nat.card_Icc]])
  obtain ⟨A,hA⟩ := exists_nearStarPairing_of_card (evenOddEmbedding m) (by simp [Nat.card_Icc])
  refine ⟨A,B,fun f => ?_⟩
  rw [hA,hB]
  simp only [evenOddEmbedding_diff,hU]
  have hf (L : Finset ℕ) : (∑ d : L, f (d.val : ZMod (2*m))) =
      ∑ d ∈ L, f (d : ZMod (2*m)) := Finset.sum_attach L (fun d : ℕ => f (d : ZMod (2*m)))
  rw [hf (Finset.Icc 1 (m-1)), hf S]
  have he := Finset.sum_erase_add D (fun d : ℕ => f (d : ZMod (2*m))) h2
  conv_rhs at he => rw [hD,Finset.sum_insert hm]
  change (∑ d ∈ S, f (d : ZMod (2*m))) + f (2*r : ℕ) =
    f (m : ℕ) + (∑ d ∈ Finset.Icc 1 (m-1), f (d : ZMod (2*m))) at he
  change _ = 2*(∑ d ∈ Finset.Icc 1 (m-1), f (d : ZMod (2*m))) + f (m : ℕ)
  omega

end SarvateZhang
