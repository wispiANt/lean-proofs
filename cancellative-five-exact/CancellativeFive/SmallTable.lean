module

public import CancellativeFive.Degrees
public import CancellativeFive.Eight
public import CancellativeFive.ExpansionSmall
public import CancellativeFive.Foundation

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

set_option maxHeartbeats 2000000 in
private theorem table :
    ∀ u v : Fin 7, u.val ≤ v.val →
    (∑ j ∈ range 6, D (8 + u.val) j * (v.val - u.val).choose j) < P (8 + v.val) := by
  decide +kernel

theorem small_table_strict {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : 8 ≤ Fintype.card V) {n : ℕ} (hn : n ≤ 14) (a : V → ℕ)
    (ha : ∀ i, 0 < a i) (hs : ∑ i, a i = n) :
    (∑ E ∈ H, ∏ i ∈ E, a i) < P n := by
  let b := fun i => a i - 1
  have hb : ∀ i, 1 + b i = a i := fun i => by have := ha i; dsimp [b]; omega
  have hsum : Fintype.card V + ∑ i, b i = n := by
    simp_rw [← hb] at hs
    simpa [sum_add_distrib] using hs
  have h := expansion_small hc _ (degree_le_D H hc hu (eight hc hu) ht) b
  simp_rw [hb] at h
  apply lt_of_le_of_lt h
  have ht' := table ⟨Fintype.card V - 8, by omega⟩ ⟨n - 8, by omega⟩ (by dsimp; omega)
  dsimp only at ht'
  rwa [show 8 + (Fintype.card V - 8) = Fintype.card V by omega,
    show 8 + (n - 8) = n by omega,
    show n - 8 - (Fintype.card V - 8) = ∑ i, b i by omega] at ht'

end CancellativeFive.Weighted
