module

public import Joined.Tree.RepartitionPrivateStageLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The positional state before a stage depends only on the seeds
of the earlier stages. -/
theorem binary_repartition_past_dependence {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s s' : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (t : ℕ) (h : ∀ j : Fin d, j.val < t → s j = s' j) :
    binaryRepartitionRun A s t = binaryRepartitionRun A s' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp := ih fun j hj => h j (by omega)
    by_cases ht : t < d
    · rw [binary_repartition_run_step A s t ht,binary_repartition_run_step A s' t ht,hp,h ⟨t,ht⟩ (by simp)]
    · simpa only [binaryRepartitionRun,dif_neg ht] using hp

/-- A new stage's seed at any selected address is independent of
the whole past history. -/
theorem binary_repartition_fresh_pair_seed {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d)
    (j : Fin d) (x : Fin d → Bool) (F : BinaryRepartitionState m N k l d →
       (RepartitionHalfSeed k × RepartitionHalfSeed l) → ℝ) :
    (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l),
      F (binaryRepartitionRun A s j.val) (s j x)) =
      𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l),
        𝔼 r : (RepartitionHalfSeed k × RepartitionHalfSeed l), F (binaryRepartitionRun A s j.val) r := by
  classical
  let Ω := (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l
  let E := Equiv.funSplitAt j Ω
  let e := Equiv.funSplitAt x (RepartitionHalfSeed k × RepartitionHalfSeed l)
  have hs (u v : Ω) (s : {i : Fin d // i ≠ j} → Ω) :
      binaryRepartitionRun A (E.symm (u,s)) j.val =
        binaryRepartitionRun A (E.symm (v,s)) j.val := by
    apply binary_repartition_past_dependence
    intro i hi
    have hne : i ≠ j := by intro he; subst i; omega
    simp [E,Equiv.funSplitAt,Equiv.piSplitAt,hne]
  let t₀ : Ω := fun _ => ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*k))) 0 k,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩,
    ⟨orderInterval (Function.Embedding.refl (Fin (2*l))) 0 l,
      mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  haveI : Nonempty Ω := ⟨t₀⟩
  haveI : Nonempty (RepartitionHalfSeed k × RepartitionHalfSeed l) := ⟨t₀ x⟩
  let state (s : {i : Fin d // i ≠ j} → Ω) := binaryRepartitionRun A (E.symm (t₀,s)) j.val
  have avg (G : (Fin d → Ω) → ℝ) :
      (𝔼 s : Fin d → Ω, G s) = 𝔼 u : Ω, 𝔼 s : ({i : Fin d // i ≠ j} → Ω), G (E.symm (u,s)) := by
    calc
      _ = 𝔼 t : Ω × ({i : Fin d // i ≠ j} → Ω), G (E.symm t) :=
        Fintype.expect_equiv E _ _ (fun t => congrArg G (E.symm_apply_apply t).symm)
      _ = _ := by rw [← univ_product_univ,expect_product]
  have hread (g : RepartitionHalfSeed k × RepartitionHalfSeed l → ℝ) :
      (𝔼 t : Ω, g (t x)) = 𝔼 t : RepartitionHalfSeed k × RepartitionHalfSeed l, g t := by
    haveI : Nonempty ({i : (Fin d → Bool) // i ≠ x} → RepartitionHalfSeed k × RepartitionHalfSeed l) :=
      ⟨fun _ => t₀ x⟩
    calc
      _ = 𝔼 t : (RepartitionHalfSeed k × RepartitionHalfSeed l) ×
          ({i : (Fin d → Bool) // i ≠ x} → RepartitionHalfSeed k × RepartitionHalfSeed l), g t.1 :=
        Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [← univ_product_univ,expect_product]; simp only [Fintype.expect_const]
  rw [avg (fun s => F (binaryRepartitionRun A s j.val) (s j x)),avg (fun s => 𝔼 r, F (binaryRepartitionRun A s j.val) r)]
  simp only [hs _ t₀,show ∀ u s, E.symm (u,s) j = u by intro u s; simp [E,Equiv.funSplitAt,Equiv.piSplitAt]]
  change (𝔼 u : Ω, 𝔼 s, F (state s) (u x)) = 𝔼 u : Ω, 𝔼 s, 𝔼 r, F (state s) r
  rw [Fintype.expect_const,expect_comm]
  exact expect_congr rfl fun s _ => hread (F (state s))

end WindowTree
