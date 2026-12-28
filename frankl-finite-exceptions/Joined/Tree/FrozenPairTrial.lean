module

public import Joined.Tree.FrozenTrialCutoff

@[expose] public section

open Finset Window

namespace WindowTree

/-- The first-stop trial on a frozen aggregate. The sentinel detects
failure throughout the feasible split interval. -/
def frozenPairTrial {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g M L : ℕ) (test : Row n → Prop) (z : ℤ) : Prop :=
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min (L : ℤ) (z - (-(M : ℤ)))
  let stop := lastPassing (lo-1) hi (fun i => i = -(M : ℤ) ∨ test (chainPool σ τ K g i))
  lo ≤ stop ∧ (z-stop = -(M : ℤ) ∨
    test (chainBlock σ τ ((K : ℤ)+stop).toNat ((g : ℤ)-stop).toNat K g (z-stop)))

private theorem lastPassing_congr_Ioc (lo hi : ℤ) (P Q : ℤ → Prop)
    (h : ∀ i ∈ Ioc lo hi, P i ↔ Q i) : lastPassing lo hi P = lastPassing lo hi Q := by
  have he : @filter ℤ P (fun i => Classical.propDecidable _) (Ioc lo hi) =
      @filter ℤ Q (fun i => Classical.propDecidable _) (Ioc lo hi) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (h i)
  simp only [lastPassing,he]

/-- The aggregate trial of the restricted orders at z detects exactly
the survival of the full greedy read at z. -/
theorem frozen_pair_trial_greedy {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (test : Row n → Prop) (z : ℤ)
    (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hI : ((2*(K : ℤ)+z).toNat) ≤ m) (hO : ((2*(g : ℤ)-z).toNat) ≤ N)
    (hK : M ≤ K) (hg : L ≤ g)
    (hn₁ : ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L →
      test (chainPool σ τ K g j) → test (chainPool σ τ K g i))
    (hn₂ : ∀ k ∈ Icc (-(M : ℤ)) (L : ℤ), ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L →
      test (chainBlock σ τ ((K : ℤ)+k).toNat ((g : ℤ)-k).toNat K g j) →
      test (chainBlock σ τ ((K : ℤ)+k).toNat ((g : ℤ)-k).toNat K g i)) :
    let runs := greedyRankCutoffs σ τ K g K g (-(M : ℤ)) L L (-(M : ℤ)) L L test test
    z ≤ runs.1+runs.2 ↔
      frozenPairTrial ((Fin.castLEEmb hI).trans σ) ((Fin.castLEEmb hO).trans τ) K g M L test z := by
  intro runs
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min (L : ℤ) (z - (-(M : ℤ)))
  let σ' := (Fin.castLEEmb hI).trans σ
  let τ' := (Fin.castLEEmb hO).trans τ
  let P (i : ℤ) := test (chainPool σ τ K g i)
  let Q (k j : ℤ) := test (chainBlock σ τ ((K : ℤ)+k).toNat ((g : ℤ)-k).toNat K g j)
  let x := lastPassing (-(M : ℤ)) L P
  let y := lastPassing (-(M : ℤ)) L (Q x)
  let u := lastPassing (lo-1) hi (fun i => i = -(M : ℤ) ∨ P i)
  let v := lastPassing (lo-1) hi (fun i => i = -(M : ℤ) ∨ test (chainPool σ' τ' K g i))
  have hclip : -(M : ℤ) ≤ L := by omega
  have hx : x ≤ L := (lastPassing_bounds hclip P).2
  have hy : y ≤ L := (lastPassing_bounds hclip (Q x)).2
  have hxy : runs = (x,y) := by
    dsimp only [runs,greedyRankCutoffs]
    rw [show min x (L : ℤ) = x from min_eq_left hx]
    exact congrArg (fun w => (x,w)) (min_eq_left hy)
  have hh (i : ℤ) (hi' : i ∈ Icc lo hi) :
      chainPool σ' τ' K g i = chainPool σ τ K g i ∧
      chainBlock σ' τ' ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i) =
        chainBlock σ τ ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i) := by
    have h := mem_Icc.mp hi'
    dsimp [lo,hi] at h
    have hK' : (M : ℤ) ≤ K := by exact_mod_cast hK
    have hg' : (L : ℤ) ≤ g := by exact_mod_cast hg
    have h₁ : 0 ≤ (K : ℤ)+i := by omega
    have h₂ : 0 ≤ (g : ℤ)-i := by omega
    have h₃ : 0 ≤ (K : ℤ)+(z-i) := by omega
    have h₄ : 0 ≤ (g : ℤ)-(z-i) := by omega
    have hinside : ((K : ℤ)+i).toNat+((K : ℤ)+(z-i)).toNat = (2*(K : ℤ)+z).toNat := by omega
    have houtside : ((g : ℤ)-i).toNat+((g : ℤ)-(z-i)).toNat = (2*(g : ℤ)-z).toNat := by omega
    refine ⟨?_,?_⟩
    · unfold chainPool
      rw [orderPrefix_restrict_prefix σ hI _ (by omega),orderPrefix_restrict_prefix τ hO _ (by omega)]
    · unfold chainBlock
      rw [orderInterval_restrict_prefix σ hI _ _ hinside.le,
        orderInterval_restrict_prefix τ hO _ _ houtside.le]
  have huv : u = v := by
    apply lastPassing_congr_Ioc
    intro i hi'
    have h := mem_Ioc.mp hi'
    rw [(hh i (mem_Icc.mpr ⟨by omega,h.2⟩)).1]
  rw [hxy]
  change z ≤ x+y ↔ lo ≤ v ∧ (z-v = -(M : ℤ) ∨
      test (chainBlock σ' τ' ((K : ℤ)+v).toNat ((g : ℤ)-v).toNat K g (z-v)))
  have hz' := mem_Icc.mp hz
  have h := greedy_cutoff_frozen_trial (-(M : ℤ)) L (-(M : ℤ)) L z
    hclip hclip hz'.1 hz'.2 P Q hn₁ hn₂
  change z ≤ x+y ↔ lo ≤ u ∧ (z-u = -(M : ℤ) ∨ Q u (z-u)) at h
  rw [h,← huv]
  apply and_congr_right
  intro hu
  have hu' := (lastPassing_bounds (by dsimp [lo,hi]; omega : lo-1 ≤ hi)
    (fun i => i = -(M : ℤ) ∨ P i)).2
  rw [show Q u (z-u) = _ from rfl,(hh u (mem_Icc.mpr ⟨hu,hu'⟩)).2]

end WindowTree
