module

public import Joined.Tree.RepartitionFocalPathLaw

@[expose] public section

open Finset Window WindowSlices Last.Lev
open scoped BigOperators Pointwise

namespace WindowTree

/-- Replacing the focal path's coordinates by an independent seed
table preserves the original joint uniform seed law. -/
theorem focal_override_preserves_seed_law {k l d : ℕ} (original final : Fin d → Bool)
    (F : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l) → ℝ) :
    (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l), F s) =
      𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l),
        𝔼 r : (Fin d → RepartitionHalfSeed k × RepartitionHalfSeed l), F (focalSeedOverride s r original final) := by
  classical
  let Ω := RepartitionHalfSeed k × RepartitionHalfSeed l
  let e (j : Fin d) := repartitionPairAddress j (repartitionPathAddress j.val original final)
  let S := Fin d → (Fin d → Bool) → Ω
  let R := Fin d → Ω
  haveI : Nonempty (RepartitionHalfSeed k) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*k))) 0 k,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  haveI : Nonempty (RepartitionHalfSeed l) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*l))) 0 l,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  let swap (p : S × R) := (focalSeedOverride p.1 p.2 original final,fun j => p.1 j (e j))
  have hswap : Function.Involutive swap := by
    intro p
    apply Prod.ext
    · funext j x
      change (if x = e j then p.1 j (e j) else if x = e j then p.2 j else p.1 j x) = p.1 j x
      by_cases he : x = e j <;> simp [he]
    · funext j
      change (if e j = e j then p.2 j else p.1 j (e j)) = p.2 j
      simp
  have havg := Fintype.expect_equiv (hswap.toPerm swap)
    (fun p : S × R => F p.1) (fun p : S × R => F (swap p).1)
    (fun p => congrArg (fun p => F p.1) (hswap p).symm)
  rw [← univ_product_univ,expect_product,expect_product] at havg
  have h : (𝔼 s : S, 𝔼 _ : R, F s) = 𝔼 s : S, F s :=
    expect_congr rfl fun s _ => Fintype.expect_const _
  exact h.symm.trans havg

set_option maxHeartbeats 1050000 in
/-- The correlation of a starting row and any actual final
descendant is controlled by the inclusion spectrum with the
positional exclusion losses of the finite population. -/
theorem binary_repartition_actual_path_correlation {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d) (original final : Fin d → Bool)
    (hk : 0 < k) (hl : 0 < l) (hm : (d+3)*k ≤ m) (hN : (d+3)*l ≤ N)
    (f g : Row m → Row N → ℝ)
    (hf : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hg : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |g X Y| ≤ 1) :
    let F := productMean (univ : Row m) (univ : Row N) k l f
    let G := productMean (univ : Row m) (univ : Row N) k l g
    |(𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l),
       𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
       let B := binaryRepartitionRun A s d
       f (π • A.inside original) (ρ • A.outside original)*g (π • B.inside final) (ρ • B.outside final))-F*G| ≤
      (1/2 : ℝ)^d*Real.sqrt
        (lowPositiveEnergy univ univ k l 1 f*lowPositiveEnergy univ univ k l 1 g)+
      (1/4 : ℝ)^d*Real.sqrt (poolSquareMean univ univ k l (fun X Y => f X Y-F)*
        poolSquareMean univ univ k l (fun X Y => g X Y-G))+
      ∑ j ∈ range d, Real.sqrt (2*(((j*k : ℕ) : ℝ)/(m-k-k : ℕ)*((k : ℝ)/(m-k-j*k : ℕ))+
        (((j*l : ℕ) : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-j*l : ℕ)))) := by
  intro F G
  let S := Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l
  let R := Fin d → RepartitionHalfSeed k × RepartitionHalfSeed l
  let start : RowPair m N := (A.inside original,A.outside original)
  let Test (X : RowPair m N) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
    f (π • start.1) (ρ • start.2)*g (π • X.1) (ρ • X.2)
  let H (s : S) := Test ((binaryRepartitionRun A s d).inside final,(binaryRepartitionRun A s d).outside final)
  let avg (s : S) := repartitionPathAverage (k := k) (l := l) start (focalFreshRow A s original final) d Test
  let C := (1/2 : ℝ)^d*Real.sqrt
    (lowPositiveEnergy univ univ k l 1 f*lowPositiveEnergy univ univ k l 1 g)+
    (1/4 : ℝ)^d*Real.sqrt (poolSquareMean univ univ k l (fun X Y => f X Y-F)*
      poolSquareMean univ univ k l (fun X Y => g X Y-G))+
    ∑ j ∈ range d, Real.sqrt (2*(((j*k : ℕ) : ℝ)/(m-k-k : ℕ)*((k : ℝ)/(m-k-j*k : ℕ))+
      (((j*l : ℕ) : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-j*l : ℕ))))
  haveI : Nonempty (RepartitionHalfSeed k) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*k))) 0 k,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  haveI : Nonempty (RepartitionHalfSeed l) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*l))) 0 l,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  have he : (𝔼 s : S, H s) = 𝔼 s : S, avg s := by
    rw [focal_override_preserves_seed_law original final H]
    exact expect_congr rfl fun s _ => by
      simpa only [H,avg,start,repartition_path_address_last] using focal_repartition_path_law A s original final d le_rfl Test
  have hbound (s : S) : |avg s-F*G| ≤ C :=
    actual_repartition_correlation start (focalFreshRow A s original final)
      (focalUsedRows A s original final) rfl (A.insideSize original) (A.outsideSize original) (fun _ => ⟨rfl,rfl⟩)
      d hk hl hm hN (fun j hj => focal_path_actual_fresh_geometry A s original final j (mem_range.mp hj)) f g hf hg
  change |(𝔼 s : S, H s)-F*G| ≤ C
  rw [he,← Fintype.expect_const (ι := S) (F*G),← expect_sub_distrib]
  exact (abs_expect_le ..).trans ((expect_le_expect fun s _ => hbound s).trans_eq (Fintype.expect_const C))

end WindowTree
