module

public import Joined.WindowHomogeneous.FixedAgree
public import Joined.WindowHomogeneous.FixedParent

@[expose] public section

/-! The law of a right closed event of the parent pool, and the version of the parent test and of
its score used in 15.3. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}

theorem poolU_event (g : Geo N d a b) {C : Type} (z : ℝ) (Q : Finset (Fin N) → Prop) :
    MeasurableSet {x : mSpace N d a b C | Q (poolU g x z)} := by
  change MeasurableSet[⨅ r, MeasurableSpace.map (Sigma.mk r) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  exact fun r => splitU_event (mSlot g r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) z Q

set_option maxHeartbeats 1600000 in
theorem parent_law (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    {Q : Finset (Fin N) → Prop} (hQ : RightShift v Q) {z : ℝ}
    (hz : z ∈ Set.Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    (pairLaw h.geo H c₁ c₂).real {x | Q (poolU h.geo x z)} = poolProb d (a+b) v z Q := by
  have g := h.geo
  haveI := g.order
  haveI := g.neL
  haveI := g.neR
  haveI := pool_order (N := N) (d := d) (n := a+b) g.size
  have hp := h.range_nonneg
  have hl := h.lev_pos
  have hk := parent_tail (K := pairsOf d (a+b)) (I := InRest d (a+b)) (O := OutRest N d (a+b))
    c₁.α c₂.α c₁.nonneg c₂.nonneg c₁.sum c₂.sum v (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)
    (lev d a b) Q (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)
    (slotA (pairsOf d a) (InRest d a)) (slotA (pairsOf d b) (InRest d b))
    (fun i => .inl (slotA (pairsOf d a) (Fin 0) i)) (slotA_inj' g.floor_lt)
    (slotA_inj' g.floor_lt')
    (fun _ hx _ hy h => slotA_inj' (I := Fin 0) g.floor_lt hx hy (Sum.inl_injective h))
    (by linarith) (by linarith) hp.le le_rfl le_rfl hl
    (div_nonneg (Nat.cast_nonneg _) hl.le)
    (by unfold lev; rw [nodeRate_floor]; have := pairsOf_mul d (a+b); omega) g.cards.1 g.cards.2
    hQ h.num.jump
  have h₁ := hk.2.2 z hz
  rw [rate_tilt hl z] at h₁
  refine Eq.trans ?_ h₁
  unfold measuredCutoffTail
  refine measureReal_congr ?_
  filter_upwards [regular_ae h (C := c₁.C × c₂.C) (α := pairCoin c₁ c₂)] with x hx
  exact (hx.cut hQ hz).symm

/-- A null set outside which all right closed tests are monotone. -/
theorem exists_null (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    ∃ s : Set (mSpace N d a b (c₁.C × c₂.C)), MeasurableSet s ∧ pairLaw h.geo H c₁ c₂ s = 0 ∧
      ∀ x, x ∉ s → Regular h.geo v x := by
  obtain ⟨s,hs,hm,h₀⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (regular_ae h (C := c₁.C × c₂.C) (α := pairCoin c₁ c₂)))
  exact ⟨s,hm,h₀,fun x hx => by_contra fun k => hx (hs k)⟩

def nullSet (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    Set (mSpace N d a b (c₁.C × c₂.C)) := Classical.choose (exists_null h c₁ c₂)

theorem nullSet_spec (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    MeasurableSet (nullSet h c₁ c₂) ∧ pairLaw h.geo H c₁ c₂ (nullSet h c₁ c₂) = 0 ∧
      ∀ x, x ∉ nullSet h c₁ c₂ → Regular h.geo v x := Classical.choose_spec (exists_null h c₁ c₂)

theorem nullSet_ae (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    ∀ᵐ x ∂pairLaw h.geo H c₁ c₂, x ∉ nullSet h c₁ c₂ := by
  rw [ae_iff]; simpa using (nullSet_spec h c₁ c₂).2.1

/-- The parent test along the path. -/
def parentPass (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (P : Finset (Fin N) → Prop) (x : mSpace N d a b (c₁.C × c₂.C)) (z : ℝ) : Prop :=
  x ∉ nullSet h c₁ c₂ ∧ P (poolU h.geo x z)

open Classical in
/-- The score of the parent along the path. -/
def parentScore (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (x : mSpace N d a b (c₁.C × c₂.C)) (z : ℝ) : ℝ :=
  if x ∈ nullSet h c₁ c₂ then 0 else ∑ i ∈ poolU h.geo x z, v i

theorem scoreGe_shift (v : Fin N → ℝ) (c : ℝ) : RightShift v fun S => c ≤ ∑ i ∈ S, v i := by
  intro S x y hx hy h hS
  rw [sum_insert (fun h => hy (mem_of_mem_erase h)),sum_erase_eq_sub hx]
  linarith

theorem parentPass_antitone (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) {P : Finset (Fin N) → Prop} (hP : RightShift v P) (x) :
    Antitone (parentPass h c₁ c₂ P x) := fun _ _ hs hx =>
  ⟨hx.1,(nullSet_spec h c₁ c₂).2.2 x hx.1 P hP hs hx.2⟩

theorem parentScore_antitone (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (x) : Antitone (parentScore h c₁ c₂ x) := by
  intro s t hst
  unfold parentScore
  split_ifs with hx
  · rfl
  · exact (nullSet_spec h c₁ c₂).2.2 x hx _ (scoreGe_shift v (∑ i ∈ poolU h.geo x t, v i)) hst
      le_rfl

theorem parentPass_event (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (P : Finset (Fin N) → Prop) (z : ℝ) :
    MeasurableSet {x | parentPass h c₁ c₂ P x z} :=
  (nullSet_spec h c₁ c₂).1.compl.inter (poolU_event h.geo z P)

theorem parentScore_measurable (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (z : ℝ) : Measurable fun x => parentScore h c₁ c₂ x z := by
  classical
  refine Measurable.ite (nullSet_spec h c₁ c₂).1 measurable_const ?_
  refine measurable_of_Ici fun c => ?_
  exact poolU_event h.geo z fun S => c ≤ ∑ i ∈ S, v i

/-- The values of the score. -/
def scoreValues (v : Fin N → ℝ) : Finset ℝ := insert 0 (univ.image fun S : Finset (Fin N) => ∑ i ∈ S, v i)

theorem parentScore_mem (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (x) (z : ℝ) : parentScore h c₁ c₂ x z ∈ scoreValues v := by
  unfold parentScore scoreValues
  split_ifs
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)

end
end WindowHomogeneous
