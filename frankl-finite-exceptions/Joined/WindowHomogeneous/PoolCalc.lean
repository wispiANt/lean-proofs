module

public import Joined.WindowHomogeneous.Child
public import Joined.WindowHomogeneous.NodeTail

@[expose] public section

/-! Elementary properties of `P_z(E)` at a node. -/

open MeasureTheory WindowMerge
open scoped BigOperators
namespace WindowHomogeneous

theorem pool_continuous {N K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    [DecidableEq O] (v : Fin N → ℝ) (l d : ℝ) (f : Finset (Fin N) → ℝ) :
    Continuous fun z : ℝ => tiltedPoolExpect (K := K) (I := I) (O := O) v l (-z*d) f := by
  have h (n : ℕ) : Continuous fun z : ℝ => poolExpect (K := K) (I := I) (O := O) f
      (∏ j ∈ Finset.range n, (1+(-z*d/l) • poolSlot v j)) := by
    have h₁ : Continuous fun z : ℝ => (∑ p : PoolPositions K I O ≃ Fin N, f (referencePool p)*
        ∏ j ∈ Finset.range n, (1+-z*d/l*poolSlot v j p))/
          (Fintype.card (PoolPositions K I O ≃ Fin N):ℝ) := by fun_prop
    refine h₁.congr fun z => ?_
    change _ = (∑ p, f (referencePool p)*(∏ j ∈ Finset.range n,
      (1+(-z*d/l) • poolSlot (K := K) (I := I) (O := O) v j)) p)/_
    simp only [Finset.prod_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  have gen (s : Finset ℕ) (c : ℝ) (q : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ n, Continuous (g n)) :
      Continuous fun z => c+∑ n ∈ s, q n*(g n z-c) := by fun_prop
  exact gen (Finset.range (⌊l+l⌋₊+1)) (poolExpect (K := K) (I := I) (O := O) f 1) (poissonMass l) _ h

variable {N d a b n : ℕ} {v : Fin N → ℝ} {τ H z : ℝ}

theorem poolProb_continuous (d n : ℕ) (v : Fin N → ℝ) (E : Finset (Fin N) → Prop) :
    Continuous fun z => poolProb d n v z E := pool_continuous _ _ _ _

theorem poolProb_nodeProb (d n : ℕ) (v : Fin N → ℝ) (z : ℝ) (E : Finset (Fin N) → Prop) :
    poolProb d n v z E = nodeProb (pairsOf d n) (InRest d n) (OutRest N d n) v (1/40) n d z E := rfl

theorem win_clip (w : ScoreWin N d v τ H) (hn : 0 < n) (hz : |z| ≤ n*H) (i j : Fin N) :
    |-z*d/nodeRate d n*(v i-v j)| ≤ 1 := by
  refine node_clip (γ := 1/40) (H := H) (τ := τ) (by norm_num) hn w.d_pos w.bound
    (by nlinarith [w.small]) (hz.trans ?_) i j
  have : (0:ℝ) ≤ n*H := mul_nonneg (Nat.cast_nonneg _) w.H_nonneg
  linarith

theorem poolProb_nonneg (w : ScoreWin N d v τ H) (hn : 0 < n) (hz : |z| ≤ n*H)
    (E : Finset (Fin N) → Prop) : 0 ≤ poolProb d n v z E := by
  have hl : 0 < nodeRate d n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  exact pool_nonneg hl (win_clip w hn hz) fun U => by split_ifs <;> norm_num

theorem poolProb_or (w : ScoreWin N d v τ H) (hn : 0 < n) (hz : |z| ≤ n*H)
    (E F : Finset (Fin N) → Prop) :
    poolProb d n v z (fun S => E S ∨ F S) ≤ poolProb d n v z E+poolProb d n v z F := by
  classical
  have hl : 0 < nodeRate d n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  unfold poolProb
  rw [← sub_le_iff_le_add,← pool_sub,← sub_nonneg,← pool_sub]
  refine pool_nonneg hl (win_clip w hn hz) fun U => ?_
  by_cases h₁ : E U <;> by_cases h₂ : F U <;> simp [h₁,h₂]

end WindowHomogeneous
