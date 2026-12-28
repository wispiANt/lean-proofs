module

public import Joined.Tree.DesignatedAveragedTree

@[expose] public section

open Finset WindowMerge
open scoped BigOperators

namespace WindowTree

/-- Traverse a merge tree with the true first recipient index at
 each node. Equal subtree shapes can have distinct recipient sets. -/
noncomputable def designatedLeafTotal (f : ℕ → ℕ → ℝ) (start : ℕ) : MergeShape → ℝ
  | .leaf extra => f start extra
  | .split l r => designatedLeafTotal f start l + designatedLeafTotal f (start+l.rows) r

/-- Sum the sized charges for all indexed nodes. -/
noncomputable def designatedNodeCharge (cost : ℕ → MergeShape → ℝ) (start : ℕ) : MergeShape → ℝ
  | .leaf extra => cost start (.leaf extra)*(.leaf extra : MergeShape).rows
  | .split l r => cost start (.split l r)*(.split l r : MergeShape).rows +
      designatedNodeCharge cost start l + designatedNodeCharge cost (start+l.rows) r

/-- Largest sum of per-row charges on a branch of the indexed tree. -/
noncomputable def designatedBranchCharge (cost : ℕ → MergeShape → ℝ) (start : ℕ) : MergeShape → ℝ
  | .leaf extra => cost start (.leaf extra)
  | .split l r => cost start (.split l r) +
      max (designatedBranchCharge cost start l) (designatedBranchCharge cost (start+l.rows) r)

/-- The bound on total node charges remains valid when the charges
vary between different occurrences of one subtree shape. -/
theorem indexed_designated_node_bound (cost : ℕ → MergeShape → ℝ) (t : MergeShape) (i : ℕ) :
    designatedNodeCharge cost i t ≤ designatedBranchCharge cost i t*t.rows := by
  induction t generalizing i with
  | leaf extra => rfl
  | split l r ihl ihr =>
    let H := max (designatedBranchCharge cost i l) (designatedBranchCharge cost (i+l.rows) r)
    have h₁ := (ihl i).trans (mul_le_mul_of_nonneg_right
      (le_max_left (designatedBranchCharge cost i l) (designatedBranchCharge cost (i+l.rows) r))
      (Nat.cast_nonneg l.rows : 0 ≤ (l.rows : ℝ)))
    have h₂ := (ihr (i+l.rows)).trans (mul_le_mul_of_nonneg_right
      (le_max_right (designatedBranchCharge cost i l) (designatedBranchCharge cost (i+l.rows) r))
      (Nat.cast_nonneg r.rows : 0 ≤ (r.rows : ℝ)))
    change designatedNodeCharge cost i l ≤ H*l.rows at h₁
    change designatedNodeCharge cost (i+l.rows) r ≤ H*r.rows at h₂
    change cost i (.split l r)*((l.rows+r.rows : ℕ) : ℝ) + designatedNodeCharge cost i l +
      designatedNodeCharge cost (i+l.rows) r ≤ (cost i (.split l r)+H)*((l.rows+r.rows : ℕ) : ℝ)
    push_cast
    linarith only [h₁,h₂]

/-- Telescope the means with the true recipient index at every node. -/
theorem indexed_designated_mean (leaf : ℕ → ℕ → ℝ) (mean cost : ℕ → MergeShape → ℝ)
    (hleaf : ∀ i extra, leaf i extra ≤ mean i (.leaf extra)+cost i (.leaf extra)*(.leaf extra : MergeShape).rows)
    (hstep : ∀ i l r, mean i l+mean (i+l.rows) r ≤ mean i (.split l r)+cost i (.split l r)*(.split l r : MergeShape).rows)
    (t : MergeShape) (i : ℕ) :
    designatedLeafTotal leaf i t ≤ mean i t+designatedNodeCharge cost i t := by
  induction t generalizing i with
  | leaf extra => exact hleaf i extra
  | split l r ihl ihr =>
    simp only [designatedLeafTotal,designatedNodeCharge]
    linarith only [ihl i,ihr (i+l.rows),hstep i l r]

/-- Average the actual position-indexed local charges before summing
along branches. This accommodates different repeat counts at equal
sizes in the designated tree. -/
theorem indexed_designated_averaged_mean {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (leaf : Ω → ℕ → ℕ → ℝ) (mean charge : Ω → ℕ → MergeShape → ℝ)
    (t : MergeShape) (i J q : ℕ) (ht : 0 < t.rows) (hq : 0 < q) (B : ℝ)
    (hleaf : ∀ u ∈ S, ∀ i extra, leaf u i extra ≤
      mean u i (.leaf extra)+charge u i (.leaf extra)*(.leaf extra : MergeShape).rows)
    (hstep : ∀ u ∈ S, ∀ i l r, mean u i l+mean u (i+l.rows) r ≤
      mean u i (.split l r)+charge u i (.split l r)*(.split l r : MergeShape).rows)
    (hroot : ∀ u ∈ S, mean u i t ≤ ((J*t.rows/q : ℕ) : ℝ)+1)
    (hbranch : designatedBranchCharge (fun j v => ∑ u ∈ S, w u*charge u j v) i t ≤ B) :
    (∑ u ∈ S, w u*designatedLeafTotal (leaf u) i t)/(t.rows : ℝ) ≤
      (J : ℝ)/q+1/(t.rows : ℝ)+B := by
  let E (f : Ω → ℝ) := ∑ u ∈ S, w u*f u
  let L j e := E (fun u => leaf u j e)
  let M j v := E (fun u => mean u j v)
  let C j v := E (fun u => charge u j v)
  have hcomm (v : MergeShape) (j : ℕ) : designatedLeafTotal L j v = E (fun u => designatedLeafTotal (leaf u) j v) := by
    induction v generalizing j with
    | leaf extra => rfl
    | split l r hl hr => simp only [designatedLeafTotal,hl,hr,E,mul_add,sum_add_distrib]
  have hl (j e : ℕ) : L j e ≤ M j (.leaf e)+C j (.leaf e)*(.leaf e : MergeShape).rows := by
    simp only [L,M,C,E,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun u hu => by
      simpa only [mul_add,← mul_assoc] using mul_le_mul_of_nonneg_left (hleaf u hu j e) (hw u hu)
  have hs (j : ℕ) (l r : MergeShape) : M j l+M (j+l.rows) r ≤ M j (.split l r)+C j (.split l r)*(.split l r : MergeShape).rows := by
    simp only [M,C,E,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun u hu => by
      simpa only [mul_add,← mul_assoc] using mul_le_mul_of_nonneg_left (hstep u hu j l r) (hw u hu)
  have hr : M i t ≤ ((J*t.rows/q : ℕ) : ℝ)+1 := by
    dsimp only [M,E]
    refine (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hroot u hu) (hw u hu)).trans_eq ?_
    rw [← sum_mul,hn,one_mul]
  have hsum := indexed_designated_mean L M C hl hs t i
  rw [hcomm] at hsum
  have hcost := (indexed_designated_node_bound C t i).trans
    (mul_le_mul_of_nonneg_right hbranch (Nat.cast_nonneg t.rows))
  have ht' : (0 : ℝ) < t.rows := by exact_mod_cast ht
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbudget : ((J*t.rows/q : ℕ) : ℝ) ≤ (J : ℝ)/q*t.rows := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq').mpr
    exact_mod_cast Nat.div_mul_le_self (J*t.rows) q
  apply (div_le_iff₀ ht').mpr
  rw [add_mul,add_mul,div_mul_cancel₀ _ ht'.ne']
  exact (show E (fun u => designatedLeafTotal (leaf u) i t) ≤ _ by linarith only [hsum,hcost,hr,hbudget])

/-- Choose the actual cap at every indexed node. The moment bound
controls the local mean charge on the same choices of the child caps. -/
theorem indexed_designated_cap_construction {χ : Type*} (t : MergeShape) (i : ℕ)
    (fits : ℕ → MergeShape → Prop) (ht : fits i t)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r)
    (valid : ℕ → MergeShape → χ → Prop) (mean moment : ℕ → MergeShape → χ → ℝ)
    (leaf : ℕ → ℕ → ℝ) (cost : ℕ → MergeShape → ℝ)
    (base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ j extra, fits j (.leaf extra) → ∃ s : χ, valid j (.leaf extra) s ∧
      leaf j extra ≤ mean j (.leaf extra) s+cost j (.leaf extra)*(.leaf extra : MergeShape).rows ∧
      moment j (.leaf extra) s ≤ base*(.leaf extra : MergeShape).rows)
    (hstep : ∀ j l r s u, fits j (.split l r) → valid j l s → valid (j+l.rows) r u →
      moment j l s ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows →
      moment (j+l.rows) r u ≤ ((base+2*charge)*(3/2 : ℝ)^r.height-2*charge)*r.rows → ∃ v : χ,
      valid j (.split l r) v ∧ mean j l s + mean (j+l.rows) r u ≤
        mean j (.split l r) v+cost j (.split l r)*(.split l r : MergeShape).rows ∧
      moment j (.split l r) v ≤ (3/2)*(moment j l s+moment (j+l.rows) r u)+charge*(.split l r : MergeShape).rows) :
    ∃ s : χ, valid i t s ∧
      designatedLeafTotal leaf i t ≤ mean i t s+designatedNodeCharge cost i t ∧
      moment i t s ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  have mono (l r : ℕ) (hlr : l ≤ r) :
      (base+2*charge)*(3/2 : ℝ)^l-2*charge ≤ (base+2*charge)*(3/2 : ℝ)^r-2*charge :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hlr) (by positivity)) _
  induction t generalizing i with
  | leaf extra =>
    obtain ⟨s,hs,hmean,hmoment⟩ := hleaf i extra ht
    exact ⟨s,hs,hmean,by simpa [MergeShape.height] using hmoment⟩
  | split l r hl hr =>
    obtain ⟨hfitL,hfitR⟩ := hchildren i l r ht
    obtain ⟨s,hs,hms,hLs⟩ := hl i hfitL
    obtain ⟨u,hu,hmu,hRu⟩ := hr (i+l.rows) hfitR
    obtain ⟨v,hv,hm,hmoment⟩ := hstep i l r s u ht hs hu hLs hRu
    refine ⟨v,hv,?_,?_⟩
    · simp only [designatedLeafTotal,designatedNodeCharge]
      linarith only [hms,hmu,hm]
    · let d := max l.height r.height
      have hL := hLs.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_left ..)) (Nat.cast_nonneg l.rows))
      have hR := hRu.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_right ..)) (Nat.cast_nonneg r.rows))
      have hrow : (.split l r : MergeShape).rows = l.rows+r.rows := rfl
      rw [hrow,Nat.cast_add] at hmoment ⊢
      change _ ≤ ((base+2*charge)*(3/2 : ℝ)^(d+1)-2*charge)*((l.rows : ℝ)+r.rows)
      refine hmoment.trans ?_
      calc
        _ ≤ (3/2)*(((base+2*charge)*(3/2 : ℝ)^d-2*charge)*l.rows+
            ((base+2*charge)*(3/2 : ℝ)^d-2*charge)*r.rows)+charge*((l.rows : ℝ)+r.rows) := by gcongr
        _ = _ := by rw [pow_succ]; ring

end WindowTree
