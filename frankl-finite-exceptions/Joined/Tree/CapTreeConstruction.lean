module

public import Joined.Tree.GroupedMoments
public import Joined.Tree.MergerMomentBudget

@[expose] public section

open WindowMerge

namespace WindowTree

/-- Simultaneous choice of capped laws on a binary tree. A local law
uses the chosen cap at each child and carries both its mean and its
moment. The moment bound is propagated on the same choices as the
mean comparison. -/
theorem construct_capped_tree_when_controlled {α : Type*} (t : MergeShape)
    (fits : MergeShape → Prop) (ht : fits t)
    (hchildren : ∀ l r, fits (.split l r) → fits l ∧ fits r)
    (valid : MergeShape → α → Prop) (mean moment : α → ℝ)
    (cost : MergeShape → ℝ) (pairs leafCost : ℕ → ℝ)
    (μ gain base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ extra, fits (.leaf extra) → ∃ s : α, valid (.leaf extra) s ∧
      μ*(.leaf extra : MergeShape).rows + gain*pairs extra ≤ mean s + leafCost extra ∧
      moment s ≤ base*(.leaf extra : MergeShape).rows)
    (hstep : ∀ l r s u, fits (.split l r) → valid l s → valid r u →
      moment s ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows →
      moment u ≤ ((base+2*charge)*(3/2 : ℝ)^r.height-2*charge)*r.rows → ∃ v : α,
      valid (.split l r) v ∧ mean s + mean u ≤ mean v + cost (.split l r) ∧
      moment v ≤ (3/2)*(moment s + moment u) + charge*(.split l r : MergeShape).rows) :
    ∃ s : α, valid t s ∧
      μ*t.rows + gain*groupedLeafSum pairs t ≤ mean s + t.capBudget cost + groupedLeafSum leafCost t ∧
      moment s ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  have mono (i j : ℕ) (hij : i ≤ j) :
      (base+2*charge)*(3/2 : ℝ)^i-2*charge ≤
        (base+2*charge)*(3/2 : ℝ)^j-2*charge :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hij) (by positivity)) _
  induction t with
  | leaf n =>
    obtain ⟨s,hs,hm,hR⟩ := hleaf n ht
    exact ⟨s,hs,by simpa [MergeShape.capBudget,groupedLeafSum] using hm,
      by simpa [MergeShape.height] using hR⟩
  | split l r ihl ihr =>
    obtain ⟨s,hs,hms,hRs⟩ := ihl (hchildren l r ht).1
    obtain ⟨u,hu,hmu,hRu⟩ := ihr (hchildren l r ht).2
    obtain ⟨v,hv,hm,hR⟩ := hstep l r s u ht hs hu hRs hRu
    refine ⟨v,hv,?_,?_⟩
    · rw [show (.split l r : MergeShape).rows = l.rows+r.rows from rfl,Nat.cast_add]
      change μ*((l.rows : ℝ)+(r.rows : ℝ)) + gain*(groupedLeafSum pairs l+groupedLeafSum pairs r) ≤
        mean v+(l.capBudget cost+r.capBudget cost+cost (.split l r))+
          (groupedLeafSum leafCost l+groupedLeafSum leafCost r)
      linarith only [hms,hmu,hm]
    · let d := max l.height r.height
      have hL := hRs.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_left ..))
        (Nat.cast_nonneg l.rows))
      have hR' := hRu.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_right ..))
        (Nat.cast_nonneg r.rows))
      have hrow : (.split l r : MergeShape).rows = l.rows+r.rows := rfl
      rw [hrow,Nat.cast_add] at hR ⊢
      change moment v ≤ ((base+2*charge)*(3/2 : ℝ)^(d+1)-2*charge) *
        ((l.rows : ℝ)+(r.rows : ℝ))
      refine hR.trans ?_
      calc
        _ ≤ (3/2)*(((base+2*charge)*(3/2 : ℝ)^d-2*charge)*l.rows +
            ((base+2*charge)*(3/2 : ℝ)^d-2*charge)*r.rows) +
            charge*((l.rows : ℝ)+(r.rows : ℝ)) := by gcongr
        _ = _ := by rw [pow_succ]; ring


/-- Choose one cap at each node when the local estimate already holds
for all valid cap choices. -/
theorem construct_capped_tree_when {α : Type*} (t : MergeShape)
    (fits : MergeShape → Prop) (ht : fits t)
    (hchildren : ∀ l r, fits (.split l r) → fits l ∧ fits r)
    (valid : MergeShape → α → Prop) (mean moment : α → ℝ)
    (cost : MergeShape → ℝ) (pairs leafCost : ℕ → ℝ)
    (μ gain base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ extra, fits (.leaf extra) → ∃ s : α, valid (.leaf extra) s ∧
      μ*(.leaf extra : MergeShape).rows + gain*pairs extra ≤ mean s + leafCost extra ∧
      moment s ≤ base*(.leaf extra : MergeShape).rows)
    (hstep : ∀ l r s u, fits (.split l r) → valid l s → valid r u → ∃ v : α,
      valid (.split l r) v ∧ mean s + mean u ≤ mean v + cost (.split l r) ∧
      moment v ≤ (3/2)*(moment s + moment u) + charge*(.split l r : MergeShape).rows) :
    ∃ s : α, valid t s ∧
      μ*t.rows + gain*groupedLeafSum pairs t ≤ mean s + t.capBudget cost + groupedLeafSum leafCost t ∧
      moment s ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  exact construct_capped_tree_when_controlled t fits ht hchildren valid mean moment cost pairs leafCost
    μ gain base charge hb hc hleaf (fun l r s u ht' hs hu _ _ => hstep l r s u ht' hs hu)


/-- Simultaneous choice of capped laws on a binary tree. A local law
uses the chosen cap at each child and carries both its mean and its
moment. The moment bound is propagated on the same choices as the
mean comparison. -/
theorem construct_capped_tree {α : Type*} (t : MergeShape)
    (valid : MergeShape → α → Prop) (mean moment : α → ℝ)
    (cost : MergeShape → ℝ) (pairs leafCost : ℕ → ℝ)
    (μ gain base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ extra, ∃ s : α, valid (.leaf extra) s ∧
      μ*(.leaf extra : MergeShape).rows + gain*pairs extra ≤ mean s + leafCost extra ∧
      moment s ≤ base*(.leaf extra : MergeShape).rows)
    (hstep : ∀ l r s u, valid l s → valid r u → ∃ v : α,
      valid (.split l r) v ∧ mean s + mean u ≤ mean v + cost (.split l r) ∧
      moment v ≤ (3/2)*(moment s + moment u) + charge*(.split l r : MergeShape).rows) :
    ∃ s : α, valid t s ∧
      μ*t.rows + gain*groupedLeafSum pairs t ≤ mean s + t.capBudget cost + groupedLeafSum leafCost t ∧
      moment s ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  exact construct_capped_tree_when t (fun _ => True) trivial (fun _ _ _ => ⟨trivial,trivial⟩)
    valid mean moment cost pairs leafCost μ gain base charge hb hc
    (fun k _ => hleaf k) (fun l r s u _ => hstep l r s u)

end WindowTree
