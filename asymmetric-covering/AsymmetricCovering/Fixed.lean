module
public import AsymmetricCovering.Score
public import AsymmetricCovering.JointBlocksFacts
public import AsymmetricCovering.StreamProduct
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Labeling
open scoped Classical
noncomputable section

theorem fixed : FixedTables := by
  intro F I K _ _ _ _ _ _ _ _ _ T β ξ C s₀ s₁ W W₀ m M Q p ρ hQ _ _ _ _ _ _ _ hp hl
    hsub _ hw hc _ hu L _ τ _ _ Ω _ q P g t hq hs hd hm hn ht ht' hg
  let U := ZMod L
  have h := hu.of_test T q g t hq hs hn ht ht' hg
  let w : W := ⟨hw.choose,hw.choose_spec⟩
  let e : (I × W × U) ≃ Fin (contracted m M β * L) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_coe,hc,U,ZMod.card,contracted,m,M,ρ,mul_assoc])
  let v := fun X : State I K U =>
    (Sum.inl ((X.1,X.2.2),X.2.1) : Nodes F I K U (Choice I W))
  refine ⟨Seed I U W W₀ s₀ s₁, inferInstance, inner p ρ, label T w e,
    fun r X => request T r (v X), h.inner_nonneg hs, h.inner_sum hs, ?_, ?_, ?_⟩
  · intro r X B B' he
    exact congrArg (code w e) (T.paint_local W₀ W r.1 (List.ofFn r.2.1)
      (List.ofFn r.2.2) X B B' he)
  · have ha : (Fintype.card (Action F I K U):ℝ) =
        Fintype.card (I × K) * (Fintype.card (Recode.Move F U):ℝ) := by
      simp only [Action,Dir,Recode.Move,Fintype.card_prod,Nat.cast_mul]
      ring
    have hc' : (Fintype.card Fˣ:ℝ) = (Q:ℝ)-1 := by
      have he : Fintype.card Fˣ = Q-1 := by convert Fintype.card_units F using 2
      rw [he,Nat.cast_sub (by omega : 1 ≤ Q),Nat.cast_one]
    have hx := score T w e (α := reserveRate m β) (τ := τ) hsub hs ⟨hp.1.le,hp.2.le⟩
      ⟨sub_nonneg.mpr hl.2.le,sub_le_self _ hl.1.le⟩ hc h P hd (by
        rw [h.external_expect hs (fun y => ((P y).card:ℝ)),hm,ha,mul_comm])
    rw [factor,ha,hc',mul_right_comm] at hx
    exact hx
  · rw [mul_comm C]
    exact h.all_queries hs v

end
end AsymmetricCovering.Stream
