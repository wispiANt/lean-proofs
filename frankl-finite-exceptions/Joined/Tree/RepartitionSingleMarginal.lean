module

public import Joined.Tree.PrivateSingleCutoffDisintegration
public import Joined.Tree.RepartitionRealizedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The full repartition experiment gives the ordinary cutoff
law at every stage and every address. -/
theorem binary_repartition_cutoff_marginal {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g)
    (t : ℕ) (ht : t ≤ d) (x : Fin d → Bool) (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N)
    (F : ℤ → ℝ) :
    (𝔼 p : OrderPair m N,
      𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
        F (binaryRepartitionCutoff A B s t ht p z x)) =
      𝔼 p : OrderPair m N, F (A.clippedCutoff 1 p) := by
  classical
  let C := binaryRepartitionRun B s t
  let Ω := RepartitionPrivateSeed m N A.K A.g
  let i : Fin (d+1) × (Fin d → Bool) := (⟨t,by omega⟩,x)
  haveI : Nonempty Ω :=
    let ⟨r,hr⟩ := private_trial_fixers_nonempty m N A.K A.g false
    ⟨⟨r,hr⟩⟩
  let P (U : Row m) (V : Row N) := 𝔼 o ∈ privateTrialOrders A.K A.g false U V, F (A.clippedCutoff 1 o)
  have h (p : OrderPair m N) :
      (𝔼 z : (Fin (d+1) × (Fin d → Bool) → Ω), F (binaryRepartitionCutoff A B s t ht p z x)) =
        P (p.1 • C.inside x) (p.2 • C.outside x) := by
    let e : Unit ↪ Fin (d+1) × (Fin d → Bool) := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    let H (z : Ω) := F (repartitionReadCutoff A C p x z)
    calc
      _ = 𝔼 f : Unit → Ω, H (f ()) :=
        repartition_uniform_seed_restriction e (fun f => H (f ()))
      _ = 𝔼 z : Ω, H z :=
        Fintype.expect_equiv (Equiv.funUnique Unit Ω) _ _ (fun _ => rfl)
      _ = _ := repartition_read_cutoff_law A C p x hI hO F
  rw [expect_congr rfl fun p _ => h p,actual_private_single_cutoff_disintegration A hI hO F]
  change (𝔼 p : OrderPair m N, P (p.1 • C.inside x) (p.2 • C.outside x)) =
    𝔼 U ∈ slice m A.K, 𝔼 V ∈ slice N A.g, P U V
  have hU : C.inside x ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,C.insideSize x⟩
  have hV : C.outside x ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,C.outsideSize x⟩
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 V ∈ slice N A.g, P (π • C.inside x) V :=
      expect_congr rfl fun π _ => uniform_permuted_row hV (P (π • C.inside x))
    _ = _ := uniform_permuted_row hU (fun U => 𝔼 V ∈ slice N A.g, P U V)

end WindowTree
