module

public import Joined.WindowHomogeneous.FixedMoments
public import Joined.WindowHomogeneous.TieTest

@[expose] public section

/-! Lemma 15.3 for the merge of two tests of constant size. The result is again a coin over tests
of the pool. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The cutoff of the successful split. -/
def cutS {N d a b : ℕ} {v : Fin N → ℝ} {P₁ P₂ : Finset (Fin N) → Prop} (g : Geo N d a b) (H : ℝ)
    (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (x : mSpace N d a b (c₁.C × c₂.C)) : ℝ :=
  cutA g H c₁ c₂ x+cutB g H c₁ c₂ (cutA g H c₁ c₂ x) x

theorem cutA_mem {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (x) :
    cutA h.geo H c₁ c₂ x ∈ Icc (-(a*H)) (a*H) :=
  parent_clip_cutoff_mem _ _ _ (by
    have : (0:ℝ) ≤ a*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
    linarith)

theorem cutB_mem {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (s) (x) :
    cutB h.geo H c₁ c₂ s x ∈ Icc (-(b*H)) (b*H) :=
  parent_clip_cutoff_mem _ _ _ (by
    have : (0:ℝ) ≤ b*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
    linarith)

/-- The finite conditions of 15.3 and the law of the score. -/
theorem score_law {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    ∃ K i o : ℕ, ∃ H' cl : ℝ, Nonempty (PoolPositions K (Fin i) (Fin o) ≃ Fin N) ∧
      12 ≤ N ∧ 0 ≤ H' ∧ 0 < cl ∧ lev d a b = cl*((a+b:ℕ):ℝ)*d ∧
      ((K+i : ℕ) : ℝ) = ((a+b:ℕ):ℝ)*d ∧ ((a+b:ℕ):ℝ)*d < N ∧ 4*τ ≤ 1 ∧
      ⌊lev d a b+lev d a b⌋₊ ≤ K ∧ 4*⌊lev d a b+lev d a b⌋₊ ≤ N ∧
      a*H+b*H ≤ 4*((a+b:ℕ):ℝ)*H' ∧ H'*τ ≤ cl/64 ∧ H'*τ ≤ 1 ∧ 16*H'^2 ≤ cl*d ∧
      ∀ z, |z| ≤ a*H+b*H → ∀ F : ℝ → ℝ,
        (∫ x, F (parentScore h c₁ c₂ x z) ∂pairLaw h.geo H c₁ c₂) =
        tiltedPoolExpect (K := K) (I := Fin i) (O := Fin o) v (lev d a b) (-z*d)
          (fun S => F (∑ j ∈ S, v j)) := by
  have g := h.geo
  haveI := g.order
  haveI := g.neL
  haveI := g.neR
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := g.facts
  have hp := h.range_nonneg
  have hl := h.lev_pos
  have hH := h.H_pos
  have hτ := h.tau_pos
  have hs := h.win.small
  have hd : (0:ℝ) < d := by exact_mod_cast h.win.d_pos
  have hm₀ := pairsOf_mul d (a+b)
  have hm : ((a+b:ℕ):ℝ) = a+b := by push_cast; ring
  have hmH : ((a+b:ℕ):ℝ)*H = a*H+b*H := by rw [hm]; ring
  have hf : ⌊lev d a b+lev d a b⌋₊ = (a+b)*d/20 := nodeRate_floor d (a+b)
  refine ⟨pairsOf d (a+b),(a+b)*d-pairsOf d (a+b),N-(a+b)*d-pairsOf d (a+b),H,1/40,
    pool_order g.size,by omega,hH.le,by norm_num,by unfold lev nodeRate; ring,?_,?_,h.quarter,
    by rw [hf]; omega,by rw [hf]; omega,by nlinarith,by nlinarith,by nlinarith,
    by linarith [h.deep],fun z hz F => ?_⟩
  · have : pairsOf d (a+b)+((a+b)*d-pairsOf d (a+b)) = (a+b)*d := by omega
    exact_mod_cast this
  · have : (a+b)*d < N := by omega
    exact_mod_cast this
  · have hz' := abs_le.mp hz
    have k := aggregate_slot_law (K := pairsOf d (a+b)) (I := InRest d (a+b))
      (O := OutRest N d (a+b)) (pairCoin c₁ c₂) (pairCoin_nonneg _ _) (pairCoin_sum _ _) v
      (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) z (lev d a b) d F rfl
      (slotA (pairsOf d a) (InRest d a)) (slotA (pairsOf d b) (InRest d b))
      (fun i => .inl (slotA (pairsOf d a) (Fin 0) i)) (slotA_inj' g.floor_lt)
      (slotA_inj' g.floor_lt')
      (fun _ hx _ hy h => slotA_inj' (I := Fin 0) g.floor_lt hx hy (Sum.inl_injective h)) hl
      (div_nonneg hd.le hl.le) (by linarith) hp.le (by linarith [hz'.1]) (by linarith [hz'.2])
      (by rw [hf]; omega) h.num.jump g.cards.1 g.cards.2
    refine k (fun x => parentScore h c₁ c₂ x z) ?_
    filter_upwards [nullSet_ae h c₁ c₂] with x hx
    unfold parentScore
    rw [if_neg hx]
    have h₁ := pool_sum (v := v) g x z 0
    rw [add_zero] at h₁
    have h₂ := pool_scores g v x z 0
    rw [h₂.1,h₂.2] at h₁
    exact h₁

end
end WindowHomogeneous
