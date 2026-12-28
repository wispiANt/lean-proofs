module

public import Joined.Tree.BranchFailures
public import Joined.Tree.MarkedCompletedPool

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 900000 in
/-- Sum the actual weighted repair failures along the non-root part
of a branch. The unweighted event is the concrete completed-pool
repair test. The likelihood budgets for the two sets of cyclic slots
are charged separately and add in the exponent. -/
theorem marked_repair_branch_failure_sum (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n k l upper d B : ℕ},
        k₀ ≤ k → k₀ ≤ l → k+k ≤ m → l+l ≤ N → k ≤ upper →
        ∀ (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n),
        Shifted D → Disjoint (univ.map σ) (univ.map τ) → StrictMono σ → StrictMono τ →
        ∀ (b : ℕ → ℕ), (∀ t ∈ range d, (q : ℝ)*(5/4)^t ≤ b t) →
        (∀ t ∈ range d, t ≤ b t) → (∀ t ∈ range d, b t*k ≤ m ∧ b t*l ≤ N) →
        ∀ (M : Row m) (M' : Row N) (P : ℕ → Row m) (P' : ℕ → Row N),
        (∀ t ∈ range d, P t ∈ slice m (b t*k) ∧ P' t ∈ slice N (b t*l)) →
        ∀ (w : Fin m → ℝ) (u : Fin N → ℝ), (∀ x, 0 < w x) → (∀ x, 0 < u x) →
        let δ := density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ D k l)
        0 < δ → δ ≤ 1 → δ ≤ δ₀ → δ^(κ/2) ≤ 1/2 → 2 ≤ (κ/2)*B →
        ∀ (V τ₀ T : ℝ), 0 ≤ V → 0 ≤ τ₀ → τ₀ ≤ T →
        Real.exp (V*T^2/2)*δ^(κ/4) ≤ 1/4 →
        ∀ X Y : ℕ → ℝ,
        (∀ t ∈ range d, X t+Y t ≤ V*b t*τ₀^2) →
        (∀ t ∈ range d,
          let i := (M∩P t).card
          let Q (S : Row m) := Real.exp (logCellLikelihood univ w (M.card-i) i S)
          (𝔼 S ∈ slice m (b t*k), (Q S/smean univ (b t*k) Q-1)^2) ≤ Real.exp (X t)-1) →
        (∀ t ∈ range d,
          let i := (M'∩P' t).card
          let Q (S : Row N) := Real.exp (logCellLikelihood univ u (M'.card-i) i S)
          (𝔼 S ∈ slice N (b t*l), (Q S/smean univ (b t*l) Q-1)^2) ≤ Real.exp (Y t)-1) →
        let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
        let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • M', u x
        let bad (t : ℕ) (S : RowPair m N) := ¬upperRankRepair D (univ.map σ) (b t) (k+l) upper
          (J*b t/q) (embedParts σ τ S)
        let pTilt (t : ℕ) := (𝔼 π, 𝔼 ρ, W π*Z ρ*(if bad t (π • P t,ρ • P' t) then (1 : ℝ) else 0))/
          ((𝔼 π, W π)*(𝔼 ρ, Z ρ))
        (∑ t ∈ range d, pTilt t) ≤
          80*(δ/(q : ℝ)^(J-1))+((C*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c 1)+
          (τ₀*Real.sqrt (V*δ))*
            (B*(Real.sqrt ((B : ℝ)*(16+C*B+18*(B : ℝ)^2))*Real.exp (V*B*T^2/2))+2) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,hpool⟩ := marked_completed_pool_failure J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,?_⟩
  intro m N n k l upper d B hk hl hkm hlN hupper σ τ D hD hdis hσ hτ b hsize hidx hroom
    M M' P P' hP w u hw hu δ hδ hδ₁ hδsmall hδpow hB V τ₀ T hV hτ₀ hτT hsm X Y hXY hX hY W Z bad pTilt
  let p (t : ℕ) := 𝔼 S ∈ productSlice m N (b t*k) (b t*l), if bad t S then (1 : ℝ) else 0
  have hnode (t : ℕ) (ht : t ∈ range d) :
      p t ≤ 16*(δ/(b t : ℝ)^(J-1))+C*b t*δ^(1+c)+18*(b t : ℝ)^2*δ^2 ∧
      p t ≤ δ^(κ*b t) ∧
      pTilt t ≤ p t+Real.sqrt (p t)*Real.sqrt (Real.exp (V*b t*τ₀^2)-1) := by
    have hb : q ≤ b t := by
      have hfactor : (1 : ℝ) ≤ (5/4 : ℝ)^t := one_le_pow₀ (by norm_num)
      exact_mod_cast ((le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) q) hfactor).trans (hsize t ht))
    let i := (M∩P t).card
    let i' := (M'∩P' t).card
    have hM : M ∈ slice m ((M.card-i)+i) := by
      rw [Nat.sub_add_cancel (card_le_card inter_subset_left)]
      exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    have hM' : M' ∈ slice N ((M'.card-i')+i') := by
      rw [Nat.sub_add_cancel (card_le_card inter_subset_left)]
      exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    obtain ⟨hpoly,hexp,hTilt⟩ := hpool hk hl hkm hlN hb (hroom t ht).1 (hroom t ht).2 hupper
      σ τ D hD hdis hσ hτ M (P t) M' (P' t) hM (hP t ht).1 rfl hM' (hP t ht).2 rfl
      w u hw hu (X t) (Y t) (hX t ht) (hY t ht)
    refine ⟨hpoly,hexp hδsmall,hTilt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))⟩
    exact Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr (hXY t ht)) 1)
  exact tilted_branch_failure_sum (by omega) (by omega) b p pTilt C c κ δ V τ₀ T hC.le hc hκ
    hδ hδ₁ hV hτ₀ hτT hδpow hB hsm hsize hidx (fun t ht => (hnode t ht).1)
    (fun t ht _ => (hnode t ht).2.1) (fun t ht => (hnode t ht).2.2)

end WindowTree
