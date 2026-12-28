module

public import Joined.WindowHomogeneous.ParentLaw
public import Joined.WindowMerge.ResetScoreCap

@[expose] public section

/-! The capped test of 15.3 as a coin over two tests of the pool. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- "Passes `P` and has score at least `-θ`", the coin decides at equality. -/
def tieF {N : ℕ} (v : Fin N → ℝ) (P : Finset (Fin N) → Prop) (θ : ℝ) (c : Bool)
    (S : Finset (Fin N)) : Prop :=
  P S ∧ (-θ < ∑ i ∈ S, v i ∨ (∑ i ∈ S, v i = -θ ∧ c = true))

theorem tieF_shift {N : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} (hP : RightShift v P)
    (θ : ℝ) (c : Bool) : RightShift v (tieF v P θ c) := by
  intro S x y hx hy h hS
  refine ⟨hP S x y hx hy h hS.1,Or.inl ?_⟩
  rw [Finset.sum_insert (fun h => hy (Finset.mem_of_mem_erase h)),Finset.sum_erase_eq_sub hx]
  rcases hS.2 with h₁ | h₁ <;> linarith [h₁]

/-- The coin over the two tests. -/
def tieTest {N : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} (hP : RightShift v P)
    (θ : ℝ) (u : unitInterval) : CoinTest N v P where
  C := Bool
  fC := inferInstance
  α c := if c then (u:ℝ) else 1-u
  nonneg c := by split_ifs <;> [exact u.2.1; linarith [u.2.2]]
  sum := by simp
  F := tieF v P θ
  shift := tieF_shift hP θ
  cert _ _ h := h.1

theorem coin_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : unitInterval) (E : Ω → Bool → Prop) (hE : ∀ c, MeasurableSet {x | E x c}) :
    (μ.prod (bernoulliMeasure true false u)).real {x | E x.1 x.2} =
      u*μ.real {x | E x true}+(1-u)*μ.real {x | E x false} := by
  have hm : MeasurableSet {x : Ω × Bool | E x.1 x.2} := by
    have : {x : Ω × Bool | E x.1 x.2} =
        {x | E x true} ×ˢ {true} ∪ {x | E x false} ×ˢ {false} := by
      ext ⟨x,c⟩; cases c <;> simp
    rw [this]
    exact ((hE true).prod (measurableSet_singleton _)).union
      ((hE false).prod (measurableSet_singleton _))
  have h₁ := integral_bernoulliMeasure true false u fun c => μ.real {x | E x c}
  have h₂ : (μ.prod (bernoulliMeasure true false u)).real {x | E x.1 x.2} =
      ∫ c, μ.real {x | E x c} ∂bernoulliMeasure true false u := by
    unfold Measure.real
    rw [Measure.prod_apply_symm hm,integral_toReal
      (measurable_of_finite _).aemeasurable (ae_of_all _ fun c => measure_lt_top _ _)]
    rfl
  rw [h₂,h₁]
  simp [smul_eq_mul]

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H θ z : ℝ} {P₁ P₂ P : Finset (Fin N) → Prop}

/-- The capped test along the path, off the null set. -/
theorem tie_read (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    {x : mSpace N d a b (c₁.C × c₂.C)} (hx : x ∉ nullSet h c₁ c₂) (c : Bool) (t : ℝ) :
    scoreTieTest (parentPass h c₁ c₂ P x) (parentScore h c₁ c₂ x) (-θ) c t ↔
      tieF v P θ c (poolU h.geo x t) := by
  unfold scoreTieTest parentPass parentScore tieF
  simp only [hx,not_false_eq_true,true_and,if_false]

/-- The cutoff of the capped test has the tail of the coin over the two tests. -/
theorem tie_tail (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hP : RightShift v P) (u : unitInterval) (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    measuredCutoffTail ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u))
      (fun x => parentClipCutoff (scoreTieTest (parentPass h c₁ c₂ P x.1)
        (parentScore h c₁ c₂ x.1) (-θ) x.2) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) z =
      (tieTest hP θ u).pass d (a+b) z := by
  haveI := pairLaw_prob h c₁ c₂
  have h₁ : measuredCutoffTail ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u))
      (fun x => parentClipCutoff (scoreTieTest (parentPass h c₁ c₂ P x.1)
        (parentScore h c₁ c₂ x.1) (-θ) x.2) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) z =
      ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u)).real
        {x | tieF v P θ x.2 (poolU h.geo x.1 z)} := by
    refine measureReal_congr ?_
    have hn : ∀ᵐ x ∂(pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u),
        x.1 ∉ nullSet h c₁ c₂ :=
      Measure.quasiMeasurePreserving_fst.ae (nullSet_ae h c₁ c₂)
    filter_upwards [hn] with x hx
    have hr := (nullSet_spec h c₁ c₂).2.2 x.1 hx
    have he : scoreTieTest (parentPass h c₁ c₂ P x.1) (parentScore h c₁ c₂ x.1) (-θ) x.2 =
        fun t => tieF v P θ x.2 (poolU h.geo x.1 t) :=
      funext fun t => propext (tie_read h c₁ c₂ hx x.2 t)
    change z ≤ parentClipCutoff (scoreTieTest (parentPass h c₁ c₂ P x.1)
      (parentScore h c₁ c₂ x.1) (-θ) x.2) _ _ ↔ tieF v P θ x.2 (poolU h.geo x.1 z)
    rw [he]
    exact hr.cut (tieF_shift hP θ x.2) hz
  rw [h₁,coin_real _ u (fun x c => tieF v P θ c (poolU h.geo x z)) fun c => poolU_event _ _ _,
    parent_law h c₁ c₂ (tieF_shift hP θ true) hz,parent_law h c₁ c₂ (tieF_shift hP θ false) hz]
  unfold CoinTest.pass tieTest
  simp

theorem xor_law (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    {Q E : Finset (Fin N) → Prop} (hQ : RightShift v Q) (hE : RightShift v E)
    (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    (pairLaw h.geo H c₁ c₂).real {x | ¬(Q (poolU h.geo x z) ↔ E (poolU h.geo x z))} =
      poolProb d (a+b) v z fun S => ¬(Q S ↔ E S) := by
  classical
  haveI := pairLaw_prob h c₁ c₂
  have k₁ := parent_law h c₁ c₂ (Q := fun S => Q S ∨ E S)
    (fun S x y hx hy k => Or.imp (hQ S x y hx hy k) (hE S x y hx hy k)) hz
  have k₂ := parent_law h c₁ c₂ (Q := fun S => Q S ∧ E S)
    (fun S x y hx hy k => And.imp (hQ S x y hx hy k) (hE S x y hx hy k)) hz
  have k₃ : poolProb d (a+b) v z (fun S => ¬(Q S ↔ E S)) =
      poolProb d (a+b) v z (fun S => Q S ∨ E S)-poolProb d (a+b) v z fun S => Q S ∧ E S := by
    unfold poolProb
    rw [← pool_sub]
    congr 1; funext S
    by_cases h₁ : Q S <;> by_cases h₂ : E S <;> simp [h₁,h₂]
  rw [k₃,← k₁,← k₂,← measureReal_diff_add_inter (s := {x | Q (poolU h.geo x z) ∨
    E (poolU h.geo x z)}) (poolU_event h.geo z fun S => Q S ∧ E S)]
  have k₄ : ({x : mSpace N d a b (c₁.C × c₂.C) | Q (poolU h.geo x z) ∨ E (poolU h.geo x z)} ∩
      {x | Q (poolU h.geo x z) ∧ E (poolU h.geo x z)}) =
      {x | Q (poolU h.geo x z) ∧ E (poolU h.geo x z)} := by
    ext x; simp only [mem_inter_iff,mem_setOf_eq]; tauto
  have k₅ : ({x : mSpace N d a b (c₁.C × c₂.C) | Q (poolU h.geo x z) ∨ E (poolU h.geo x z)} \
      {x | Q (poolU h.geo x z) ∧ E (poolU h.geo x z)}) =
      {x | ¬(Q (poolU h.geo x z) ↔ E (poolU h.geo x z))} := by
    ext x; simp only [mem_diff,mem_setOf_eq]; tauto
  rw [k₄,k₅,add_sub_cancel_right]

/-- The capped test reads the sign of the score as in the experiment. -/
theorem tie_miss (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hP : RightShift v P) (u : unitInterval) (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u)).real
      {x | ¬(scoreTieTest (parentPass h c₁ c₂ P x.1) (parentScore h c₁ c₂ x.1) (-θ) x.2 z ↔
        0 ≤ parentScore h c₁ c₂ x.1 z)} = (tieTest hP θ u).miss d (a+b) z := by
  haveI := pairLaw_prob h c₁ c₂
  have h₁ : ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u)).real
      {x | ¬(scoreTieTest (parentPass h c₁ c₂ P x.1) (parentScore h c₁ c₂ x.1) (-θ) x.2 z ↔
        0 ≤ parentScore h c₁ c₂ x.1 z)} =
      ((pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u)).real
      {x | ¬(tieF v P θ x.2 (poolU h.geo x.1 z) ↔ NonnegScore v (poolU h.geo x.1 z))} := by
    refine measureReal_congr ?_
    have hn : ∀ᵐ x ∂(pairLaw h.geo H c₁ c₂).prod (bernoulliMeasure true false u),
        x.1 ∉ nullSet h c₁ c₂ :=
      Measure.quasiMeasurePreserving_fst.ae (nullSet_ae h c₁ c₂)
    filter_upwards [hn] with x hx
    change ¬(_ ↔ _) ↔ ¬(_ ↔ _)
    rw [tie_read h c₁ c₂ hx x.2 z]
    unfold parentScore NonnegScore
    rw [if_neg hx]
  rw [h₁,coin_real _ u (fun x c => ¬(tieF v P θ c (poolU h.geo x z) ↔
      NonnegScore v (poolU h.geo x z)))
      fun c => poolU_event h.geo z fun S => ¬(tieF v P θ c S ↔ NonnegScore v S),
    xor_law h c₁ c₂ (tieF_shift hP θ true) (nonneg_shift v) hz,
    xor_law h c₁ c₂ (tieF_shift hP θ false) (nonneg_shift v) hz]
  unfold CoinTest.miss tieTest NonnegScore
  simp

end
end WindowHomogeneous
