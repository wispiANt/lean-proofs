module

public import YC4

@[expose] public section

/-! # Assembly (proved; it uses only the named lemma statements of the `YC4` files)

`ν₄ ≤ U` (Packing) and, for an optimal cover `S`, `|S| > 2U` (Packing + Averaging + Layer +
Arith, fed by Field, Mixing, Internal, Charging). -/

namespace YusterC4

open Finset
open scoped Classical

/-- Yuster's Conjecture 1.5 fails at `k = 4`. -/
theorem disproof : ¬ Statement := by
  intro hst
  obtain ⟨σ⟩ := setup_nonempty
  have hF := fieldCard
  have hB := bCard σ
  have hI := indep σ
  have hLF := labelFacts σ
  have hMix := mixing σ.ell σ.ell_one
  have hCh := charging σ hF hB hLF
  have hnu := nu_bound σ hF hB hI hLF
  have hle := hst V (G σ) (fun v hv => hv.1 rfl)
  have hne : {k | ∃ S, IsCover (G σ) S ∧ S.card = k}.Nonempty :=
    ⟨_, univ, fun _ _ _ _ _ => Or.inl (mem_univ _), rfl⟩
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem hne
  have htau : tau4 (G σ) = S.card := hc.symm
  have key := final_arith S.card (RL S) (RMH σ S) (DZ σ S) (dead S)
    (cover_count σ hF hB hLF S) (RL_bound σ hF internalClusterBound S hS)
    (RMH_bound σ hF hB hMix hCh S hS)
  generalize N * (3 * a0 + 4 * degM + 5 * degH) = A at hnu key
  omega

#print axioms disproof

end YusterC4
