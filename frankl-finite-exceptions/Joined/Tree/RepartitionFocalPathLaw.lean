module

public import Joined.Tree.ActualRepartitionCorrelation
public import Joined.Tree.RepartitionFreshPathGeometry

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Replace only the shuffle coordinates of the selected descendant
path. This keeps the experiments feeding its fresh rows fixed. -/
noncomputable def focalSeedOverride {k l d : ℕ}
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (r : Fin d → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (original final : Fin d → Bool) (t : Fin d) (x : Fin d → Bool) : RepartitionHalfSeed k × RepartitionHalfSeed l :=
  if x = repartitionPairAddress t (repartitionPathAddress t.val original final) then r t else s t x

private theorem nonempty_repartition_half_seed (k : ℕ) : Nonempty (RepartitionHalfSeed k) :=
  ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*k))) 0 k,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩

set_option maxHeartbeats 1100000 in
/-- Conditional on all shuffles outside the focal path, the actual
final row of that path has exactly the fixed-positional
repartition law. Every fresh row is frozen before its focal split. -/
theorem focal_repartition_path_law {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (original final : Fin d → Bool) (t : ℕ) (ht : t ≤ d)
    (F : RowPair m N → ℝ) :
    let x := repartitionPathAddress t original final
    (𝔼 r : Fin d → RepartitionHalfSeed k × RepartitionHalfSeed l,
      let B := binaryRepartitionRun A (focalSeedOverride s r original final) t
      F (B.inside x,B.outside x)) =
      repartitionPathAverage (k := k) (l := l) (A.inside original,A.outside original)
        (focalFreshRow A s original final) t F := by
  classical
  letI := nonempty_repartition_half_seed k
  letI := nonempty_repartition_half_seed l
  induction t generalizing F with
  | zero =>
    simp only [repartition_path_address_first]
    exact Fintype.expect_const (F (A.inside original,A.outside original))
  | succ t ih =>
    have ht' : t < d := by omega
    let j : Fin d := ⟨t,ht'⟩
    let x := repartitionPathAddress t original final
    let y := repartitionPartner j x
    let z := repartitionPathAddress (t+1) original final
    let a := repartitionPairAddress j x
    let Ω := RepartitionHalfSeed k × RepartitionHalfSeed l
    let E := Equiv.funSplitAt j Ω
    let B (r : Fin d → Ω) := binaryRepartitionRun A (focalSeedOverride s r original final) t
    let H (B₀ : BinaryRepartitionState m N k l d) (r : Ω) :=
      let C := binaryRepartitionStep B₀ j (Function.update (s j) a r)
      F (C.inside z,C.outside z)
    let R := focalFreshRow A s original final t
    let G (Q : RowPair m N) := 𝔼 U ∈ (Q.1∪R.1).powersetCard k,
      𝔼 V ∈ (Q.2∪R.2).powersetCard l, F (U,V)
    have hb (u v : Ω) (r : {i : Fin d // i ≠ j} → Ω) :
        B (E.symm (u,r)) = B (E.symm (v,r)) := by
      apply binary_repartition_past_dependence
      intro i hi
      have hne : i ≠ j := by intro h; subst i; change t < t at hi; omega
      have he : E.symm (u,r) i = E.symm (v,r) i := by simp [E,Equiv.funSplitAt,Equiv.piSplitAt,hne]
      funext z
      simp only [focalSeedOverride,he]
    have hc (u : Ω) (r : {i : Fin d // i ≠ j} → Ω) : E.symm (u,r) j = u := by
      simp [E,Equiv.funSplitAt,Equiv.piSplitAt]
    have hex (r : Fin d → Ω) :
        focalSeedOverride s r original final j = Function.update (s j) a (r j) := by
      funext z
      by_cases h : z = a
      · subst z; simp [focalSeedOverride,a,x,j]
      · change (if z = a then r j else s j z) = Function.update (s j) a (r j) z
        rw [if_neg h,Function.update_of_ne h]
    have hR (r : Fin d → Ω) : ((B r).inside y,(B r).outside y) = R := by
      have hh := binary_repartition_fresh_state_freeze A (focalSeedOverride s r original final) s j original final
        (fun t x ht => if_neg ht)
      change (B r).inside y = (binaryRepartitionRun A s t).inside y ∧
        (B r).outside y = (binaryRepartitionRun A s t).outside y at hh
      exact Prod.ext hh.1 hh.2 |>.trans (by rw [show R = focalFreshRow A s original final t from rfl,focalFreshRow,dif_pos ht'])
    have hstep (r : Fin d → Ω) : (𝔼 u : Ω, H (B r) u) = G ((B r).inside x,(B r).outside x) := by
      have h := binary_repartition_path_transition (B r) j original final (s j) F
      change (𝔼 u : Ω, H (B r) u) = 𝔼 U ∈ ((B r).inside x ∪ (B r).inside y).powersetCard k,
        𝔼 V ∈ ((B r).outside x ∪ (B r).outside y).powersetCard l, F (U,V) at h
      rw [h,show (B r).inside y = R.1 from congrArg Prod.fst (hR r),
        show (B r).outside y = R.2 from congrArg Prod.snd (hR r)]
    have havg (W : (Fin d → Ω) → ℝ) :
        (𝔼 r : Fin d → Ω, W r) = 𝔼 u : Ω, 𝔼 r : ({i : Fin d // i ≠ j} → Ω), W (E.symm (u,r)) := by
      calc
        _ = 𝔼 q : Ω × ({i : Fin d // i ≠ j} → Ω), W (E.symm q) :=
          Fintype.expect_equiv E _ _ (fun r => congrArg W (E.symm_apply_apply r).symm)
        _ = _ := by rw [← univ_product_univ,expect_product]
    have hfold : (𝔼 r : Fin d → Ω, H (B r) (r j)) =
        𝔼 r : Fin d → Ω, G ((B r).inside x,(B r).outside x) := by
      let u₀ : Ω := Classical.choice inferInstance
      rw [havg (fun r => H (B r) (r j)),havg (fun r => G ((B r).inside x,(B r).outside x))]
      simp only [hc,hb _ u₀]
      rw [Fintype.expect_const,expect_comm]
      exact expect_congr rfl fun r _ => hstep (E.symm (u₀,r))
    calc
      _ = 𝔼 r : Fin d → Ω, H (B r) (r j) := by
        refine expect_congr rfl fun r _ => ?_
        dsimp only
        rw [binary_repartition_run_step A _ t ht',hex]
      _ = _ := hfold.trans (ih (by omega) G)

end WindowTree
