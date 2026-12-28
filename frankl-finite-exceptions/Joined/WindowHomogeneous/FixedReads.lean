module

public import Joined.WindowHomogeneous.ChildTails
public import Joined.WindowHomogeneous.FixedSpace

@[expose] public section

/-! The reads of the two groups in the merge experiment have the laws of the children, for every
start of the second group. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}

/-- The coin of the merge. -/
def pairCoin (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (q : c₁.C × c₂.C) : ℝ :=
  c₁.α q.1*c₂.α q.2

theorem pairCoin_nonneg (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (q) :
    0 ≤ pairCoin c₁ c₂ q := mul_nonneg (c₁.nonneg _) (c₂.nonneg _)

theorem pairCoin_sum (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    ∑ q, pairCoin c₁ c₂ q = 1 := by
  unfold pairCoin
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,c₂.sum,mul_one,c₁.sum]

/-- The experiment of the merge of two tests. -/
def pairLaw (g : Geo N d a b) (H : ℝ) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    Measure (mSpace N d a b (c₁.C × c₂.C)) := mLaw g v H _ (pairCoin c₁ c₂)

theorem pairLaw_prob (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    IsProbabilityMeasure (pairLaw h.geo H c₁ c₂) :=
  h.law_prob (pairCoin_nonneg c₁ c₂) (pairCoin_sum c₁ c₂)

/-- The cutoff of the first group. -/
def cutA (g : Geo N d a b) (H : ℝ) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (x : mSpace N d a b (c₁.C × c₂.C)) : ℝ :=
  parentClipCutoff (fun s => c₁.F x.1.2.1 (poolA g x s)) (-(a*H)) (a*H)

/-- The cutoff of the second group started at `s`. -/
def cutB (g : Geo N d a b) (H : ℝ) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (s : ℝ)
    (x : mSpace N d a b (c₁.C × c₂.C)) : ℝ :=
  parentClipCutoff (fun t => c₂.F x.1.2.2 (poolB g x s t)) (-(b*H)) (b*H)

def readErr (d a b : ℕ) : ℝ :=
  Real.exp (-lev d a b/12)+Real.exp (-nodeRate d a/12)+Real.exp (-nodeRate d b/12)

theorem rest_cards (g : Geo N d a b) : pairsOf d a+Fintype.card (InRest d a) = a*d ∧
    pairsOf d a+Fintype.card (OutRest N d a) = N-a*d ∧
    pairsOf d b+Fintype.card (InRest d b) = b*d ∧
    pairsOf d b+Fintype.card (OutRest N d b) = N-b*d := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := g.facts
  have h₇ := pairsOf_mul d a
  have h₈ := pairsOf_mul d b
  simp only [Fintype.card_fin]; omega

set_option maxHeartbeats 1600000 in
theorem cut_tails (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    (∀ w ∈ Set.Ioc (-(a*H)) (a*H),
      |measuredCutoffTail (pairLaw h.geo H c₁ c₂) (cutA h.geo H c₁ c₂) w-c₁.pass d a w| ≤
        readErr d a b) ∧
    ∀ s ∈ Set.Icc (-(a*H)) (a*H), ∀ w ∈ Set.Ioc (-(b*H)) (b*H),
      |measuredCutoffTail (pairLaw h.geo H c₁ c₂) (cutB h.geo H c₁ c₂ s) w-c₂.pass d b w| ≤
        readErr d a b := by
  have g := h.geo
  haveI := g.order
  haveI := g.neL
  haveI := g.neR
  have M := h.num
  have hd : (0:ℝ) < d := by exact_mod_cast h.win.d_pos
  have ha : (0:ℝ) < a := by exact_mod_cast g.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast g.b_pos
  have hm : ((a+b:ℕ):ℝ) = a+b := by push_cast; ring
  have hA := mul_pos ha h.H_pos
  have hB := mul_pos hb h.H_pos
  have hmH : ((a+b:ℕ):ℝ)*H = a*H+b*H := by rw [hm]; ring
  have hl := h.lev_pos
  have hκ : 0 ≤ (d:ℝ)/lev d a b := div_nonneg hd.le hl.le
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rest_cards g
  have cc₁ := g.child_cards r₁ r₂
  have cc₂ := g.child_cards' r₃ r₄
  have tz (z : ℝ) : -lev d a b*((d:ℝ)/lev d a b)*z = -z*d := rate_tilt hl z
  have f₁ : ⌊nodeRate d a+nodeRate d a⌋₊ < pairsOf d a := by
    have := g.facts; rw [nodeRate_floor]; unfold pairsOf; omega
  have f₂ : ⌊nodeRate d b+nodeRate d b⌋₊ < pairsOf d b := by
    have := g.facts; rw [nodeRate_floor]; unfold pairsOf; omega
  have key := child_tails (K₃ := pairsOf d a) (K₄ := pairsOf d b) (I₃ := InRest d a)
    (I₄ := InRest d b) (O₃ := OutRest N d a) (O₄ := OutRest N d b) c₁.α c₂.α c₁.nonneg c₂.nonneg
    c₁.sum c₂.sum (2*τ) M.sigma v (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) (lev d a b)
    (nodeRate d a) (nodeRate d b) c₁.F c₂.F (-(a*H)) (a*H) (-(b*H)) (b*H)
    (slotA (pairsOf d a) (InRest d a)) (slotA (pairsOf d b) (InRest d b))
    (fun i => .inl (slotA (pairsOf d a) (Fin 0) i)) (slotA_inj' g.floor_lt)
    (slotA_inj' g.floor_lt')
    (fun _ hx _ hy h => slotA_inj' (I := Fin 0) g.floor_lt hx hy (Sum.inl_injective h))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hl
    (by unfold nodeRate; positivity) (by unfold nodeRate; positivity) hκ g.floor_lt g.floor_lt'
    f₁ f₂ cc₁.1 cc₂.1 cc₁.2 cc₂.2
    (fun z hz => by
      have := M.clip z 0 (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
        (by rw [abs_zero]; linarith)
      simp only [mul_zero,abs_zero,add_zero] at this
      exact ⟨this.2.1,this.2.2.1⟩)
    (fun z hz => by
      have := M.clip 0 z (by rw [abs_zero]; linarith)
        (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      simp only [mul_zero,abs_zero,zero_add] at this
      exact ⟨this.2.1,this.2.2.2⟩)
    c₁.shift c₂.shift M.gap M.jump
  obtain ⟨k₁,k₂⟩ := key
  have e₁ := Real.exp_pos (-nodeRate d a/12)
  have e₂ := Real.exp_pos (-nodeRate d b/12)
  constructor
  · intro w hw
    have := k₁ w hw
    simp only [tz] at this
    refine le_trans this ?_
    unfold readErr; linarith
  · intro s hs w hw
    have := k₂ s hs w hw
    simp only [tz] at this
    refine le_trans this ?_
    unfold readErr; linarith

end
end WindowHomogeneous
