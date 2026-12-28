module

public import Joined.NodeEvalParent
public import Joined.NodeParentRoom
public import Joined.NodePoolUniform
public import Joined.NodeTrialSingle
public import Joined.TrialReadMarginal

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_trial_domination {m N n b r : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I F : Row n) (A : Row m) (B : Row N)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (f : ℤ → Row m → Row N → Bool) (hb : b < q)
    (hf : NodeTrialSound σ τ I F (modifiedRows I c K h₀ δ ε P D) K g L M b A B f)
    (ha : A.card = b*K) (hb' : B.card = b*g-F.card)
    (hrows : 5*b ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hF : 4*F.card ≤ b*g) :
    let O := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let Y := nodeRaw O F b
    (∀ π, Y π ∈ Icc (O.lo b) (O.hi b)) ∧
    ∀ i ∈ Ioc (O.lo b) (O.hi b),
      trialAtRank A B i (fun X U => if f i X U then (1:ℝ) else 0) ≤
        𝔼 π, if i ≤ Y π then (1:ℝ) else 0 := by
  classical
  intro O Y
  constructor
  · exact fun π => mem_Icc.mpr (lastPassing_bounds (artificial_clip_ordered O b) _)
  intro i hi
  have hi' := Ioc_subset_Icc_self hi
  have h := node_parent_room hrows hLM hMK hMg hI hO hF i
    (by rw [← neg_mul];exact (mem_Icc.mp hi').1) (mem_Icc.mp hi').2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  let G (X : Row n) := if O.test b X then (1:ℝ) else 0
  have hu := node_pool_uniform σ τ F (b*K) (b*g-F.card) i G (by omega) (by omega)
  refine le_trans ?_ (hu.symm.trans_le ?_)
  · unfold trialAtRank LastTools.smean
    rw [ha,hb']
    refine expect_le_expect fun X hx => expect_le_expect fun U hu => ?_
    have hx' := (mem_powersetCard.mp hx).2
    have hu' := (mem_powersetCard.mp hu).2
    by_cases hp : f i X U = true
    · have hc := hf i hi' X U (by omega) (by omega) hp
      have hp' : O.test b ((X.map σ ∪ U.map τ) ∪ F) := Or.inr (by rw [ite_eq_left hb];exact hc)
      simp only [G,ite_eq_left hp,ite_eq_left hp',le_refl]
    · simp only [G,ite_eq_right hp];split <;> norm_num
  · refine expect_le_expect fun π _ => ?_
    unfold G
    split
    · next hp =>
        have hy : i ≤ Y π := by
          unfold Y nodeRaw lastPassing
          exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hi,hp⟩))
        simp [hy]
    · split <;> norm_num

end Window.Pairs
