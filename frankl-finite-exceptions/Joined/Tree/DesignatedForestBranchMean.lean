module

public import Joined.Tree.DesignatedIndexedBranch
public import Joined.Tree.DesignatedInitialGroup

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

private theorem designated_tree_positive (t : MergeShape) : 0 < t.rows := by
  induction t with
  | leaf n => exact Nat.succ_pos n
  | split l r hl hr => exact Nat.add_pos_left hl r.rows

private theorem designated_depth_size {q : ℕ} (v : MergeShape) (h : CompletedDepthFit q v) :
    2^v.height ≤ 2*v.rows := by
  cases v with
  | leaf n => exact h.2.2
  | split l r => exact h.1

set_option maxHeartbeats 1600000 in
/-- The completed designated forest needs only the actual per-node
failure bound and the sum of these failures along each recipient
path. The actual first-group cap and all mean and moment charges
are constructed inside the forest. -/
theorem actual_designated_forest_branch_mean {Ω : Type*} {a : Parameters} {m N z₀ : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N a.n) (hF : Admissible a A.family) (hshift : Shifted A.family)
    (σ : Ω → Fin m ↪ Fin a.n) (τ : Ω → Fin N ↪ Fin a.n)
    (hσ : ∀ u ∈ S, StrictMono (σ u)) (hτ : ∀ u ∈ S, StrictMono (τ u))
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y)
    (holes repeats : Ω → Row a.n)
    (hcover : ∀ u ∈ S, (univ : Row a.n) \ holes u ⊆ (univ.map (σ u) ∪ univ.map (τ u)) ∪ repeats u)
    (hwidth : m ≤ a.r*A.K+z₀) (hg : ∀ u ∈ S, N+z₀+2*(repeats u).card ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hthreshold : z₀ = A.J*a.r/A.q + 1)
    (t s : MergeShape) (hr : t.rows+s.rows = a.r) (hr₀ : 0 < a.r) (hrow : A.K+A.g = a.d)
    (hbudget : ∀ u ∈ S, (holes u).card+A.J*t.rows/A.q+A.J*s.rows/A.q < a.t)
    (hr₁ : t.rows ≤ 4*s.rows) (hr₂ : s.rows ≤ 4*t.rows)
    (hL : 0 < A.L) (hM : A.M = 4*A.q*A.L) (hclip : 20*A.L ≤ A.M) (hq : 2 ≤ A.q)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N) (hrg : 8 ≤ a.r*A.g)
    (hlarge : 8000 ≤ A.K)
    (fits : ℕ → MergeShape → Prop) (ht : fits 0 t) (hs : fits t.rows s)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r)
    (htree : CompletedNodesFit A.q a.r t) (hstree : CompletedNodesFit A.q a.r s)
    (hdepth : CompletedDepthFit A.q t) (hsdepth : CompletedDepthFit A.q s)
    (hgt : GroupBranchGrowth A.q t) (hgs : GroupBranchGrowth A.q s)
    (recip : Ω → ℕ → MergeShape → Row a.n)
    (hrecip : ∀ u ∈ S, ∀ j v, fits j v → Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (recip u j v) ∧
      4*(recip u j v).card ≤ v.rows*A.g)
    (hrepeats : ∀ u ∈ S, recip u 0 t = repeats u ∧ recip u t.rows s = repeats u)
    (hsplit : ∀ u ∈ S, ∀ j l r, fits j (.split l r) →
      Disjoint (recip u j l) (recip u (j+l.rows) r) ∧
        recip u j (.split l r) = recip u j l ∪ recip u (j+l.rows) r)
    (R : ∀ j extra : ℕ, Ω → Fin (extra+1) → Row a.n)
    (hR : ∀ u ∈ S, ∀ j extra, fits j (.leaf extra) →
      univ.biUnion (R j extra u) = recip u j (.leaf extra) ∧
      Pairwise (fun i i' => Disjoint (R j extra u i) (R j extra u i')) ∧
      ∀ i, 4*(R j extra u i).card ≤ A.g)
    (h B : ℝ) (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : let C := 2300000/(A.K : ℝ)
      let U := 2+(A.M : ℝ)+A.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100) :
    let failure (j : ℕ) (v : MergeShape) :=
      ∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j v) v.rows
    let C := 120*(1+(1/260 : ℝ))*(A.M : ℝ)^2
    let base := (1+(1/260 : ℝ))*((A.q : ℝ)+1)*((A.M : ℝ)+A.L)^2
    let charge := 2*C
    let D₀ := (230*(A.M : ℝ)^2/A.K)*((A.q : ℝ)+1)^2
    let D₁ := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*A.K)
    let leaf (j extra : ℕ) := ∑ u ∈ S, w u*(∑ i, 𝔼 π,
      (designatedClippedCutoff (A.withOrders (σ u) (τ u)) (fun _ : Fin 1 => R j extra u i) π : ℝ))
    (∀ j v, fits j v → CompletedNodesFit A.q a.r v →
      C*(v.rows : ℝ)^2*(failure j v)^(2/h : ℝ) ≤ charge*v.rows) →
    (∀ T : MergeShape, (T = t ∨ T = s) → ∀ p : List (ℕ × MergeShape),
      p.map Prod.snd ∈ completedBranches T → (∀ x ∈ p, fits x.1 x.2) →
      (∑ i ∈ range p.length, failure (p.getD i (0,.leaf 0)).1 (p.getD i (0,.leaf 0)).2) ≤ B) →
    (designatedLeafTotal leaf 0 t+designatedLeafTotal leaf t.rows s)/(a.r : ℝ) ≤
      (A.J : ℝ)/A.q+
        ((max D₀ D₁)*(A.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+2*A.M*B) := by
  classical
  intro failure C base charge D₀ D₁ leaf hcharge hbranch
  let fits' (j : ℕ) (v : MergeShape) := fits j v ∧ CompletedDepthFit A.q v
  let D := max D₀ D₁
  let cost (j : ℕ) (v : MergeShape) := D*(v.rows : ℝ)^(-83/200 : ℝ)+2*A.M*failure j v
  have hq₀ : 0 < A.q := by omega
  have hK₀ : 0 < A.K := by omega
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : 0 ≤ charge := mul_nonneg (by norm_num) hC
  have hD : 0 ≤ D := (by dsimp [D₀]; positivity : 0 ≤ D₀).trans (le_max_left ..)
  have hchild (j : ℕ) (l r : MergeShape) (hj : fits' j (.split l r)) :
      fits' j l ∧ fits' (j+l.rows) r :=
    ⟨⟨(hchildren j l r hj.1).1,hj.2.2.1⟩,⟨(hchildren j l r hj.1).2,hj.2.2.2⟩⟩
  have hbranchT (T : MergeShape) (j : ℕ) (hm : T = t ∨ T = s) (hfit : fits' j T)
      (hgro : GroupBranchGrowth A.q T) :=
    designated_indexed_branch_budget T j A.q fits' hfit hchild hgro hq₀ failure D A.M B hD (by positivity)
      (fun p hp hh => hbranch T hm p hp
        (fun x hx => (hh x hx).1))
  have hleaf (j extra : ℕ) (hfit : fits' j (.leaf extra))
      (hnode : CompletedNodesFit A.q a.r (.leaf extra)) (_ : CompletedDepthFit A.q (.leaf extra)) :
      ∃ cap : Ω → AdjacentRankCap,
      leaf j extra ≤ (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u))+
        cost j (.leaf extra)*(.leaf extra : MergeShape).rows ∧
      (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u) (1/260) h) ≤
        base*(extra+1 : ℕ) := by
    have hrep (u : Ω) (hu : u ∈ S) := (hR u hu j extra hfit.1).1
    obtain ⟨cap,hm,hv⟩ := actual_designated_initial_group S w hw hn A σ τ (R j extra) hd hsep hshift
      (fun u hu => by rw [hrep u hu]; exact (hrecip u hu j _ hfit.1).1)
      (fun u hu => (hR u hu j extra hfit.1).2.1) (fun u hu => (hR u hu j extra hfit.1).2.2)
      hq hfit.2.1 hfit.2.2.1 hK₀ hnode.2 hL hM hMK hMg hI hO hrg (1/260) h (by norm_num) hh.le
    dsimp only at hm hv
    have hm' : (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u))
        (univ.biUnion (R j extra u)) (extra+1) (cap u)) =
        ∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u))
        (recip u j (.leaf extra)) (extra+1) (cap u) :=
      sum_congr rfl fun u hu => by rw [hrep u hu]
    have hv' : (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u))
        (univ.biUnion (R j extra u)) (extra+1) (cap u) (1/260) h) =
        ∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u))
        (recip u j (.leaf extra)) (extra+1) (cap u) (1/260) h :=
      sum_congr rfl fun u hu => by rw [hrep u hu]
    have hf' : (∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u))
        (univ.biUnion (R j extra u)) (extra+1)) = failure j (.leaf extra) :=
      sum_congr rfl fun u hu => by rw [hrep u hu,MergeShape.rows]
    rw [hm',hf'] at hm
    rw [hv'] at hv
    refine ⟨cap,?_,?_⟩
    · have he := designated_initial_branch_charge A.q (extra+1) A.M A.K
        (failure j (.leaf extra)) (by omega) hfit.2.2.1 (by exact_mod_cast hK₀)
      have hD₀ := mul_le_mul_of_nonneg_right (le_max_left D₀ D₁)
        (Real.rpow_nonneg (Nat.cast_nonneg (extra+1)) (-83/200 : ℝ))
      have hf := mul_le_mul_of_nonneg_right (add_le_add hD₀ (le_refl (2*(A.M : ℝ)*failure j (.leaf extra))))
        (Nat.cast_nonneg (α := ℝ) (extra+1))
      have he' := he.trans hf
      simp only [leaf,cost,MergeShape.rows,D]
      linarith only [hm,he']
    · simpa only [base] using hv
  have hcost (j : ℕ) (l r : MergeShape) (hfit : fits' j (.split l r))
      (_ : CompletedNodesFit A.q a.r (.split l r)) :
      let b := ((l.rows+r.rows : ℕ) : ℝ)
      let K := 2300000/(b*A.K)
      let L := ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows
      let R := ((base+2*charge)*(3/2 : ℝ)^r.height-2*charge)*r.rows
      (completedMergerMeanError K h/(2*(1/260 : ℝ)))*(L+R) +
        (2*b*A.M)*(∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j (.split l r)) (l.rows+r.rows)) ≤
        cost j (.split l r)*b := by
    intro b K L R
    let p := 2*(A.M : ℝ)*failure j (.split l r)
    have hpow : 0 ≤ b^(-83/200 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have hlocal := designated_centered_branch_charge l r (designated_tree_positive l) (designated_tree_positive r)
      (designated_depth_size l hfit.2.2.1) (designated_depth_size r hfit.2.2.2)
      base charge A.K h p hbase hc (by exact_mod_cast hK₀)
    dsimp only at hlocal
    have hd := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right D₀ D₁) hpow) (le_refl p)) hb
    rw [show (2*b*A.M)*(∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u))
      (recip u j (.split l r)) (l.rows+r.rows)) = p*b by
      dsimp only [p,failure,MergeShape.rows]
      ring]
    exact hlocal.trans hd
  simpa only [zero_add] using actual_weighted_designated_forest_mean S w hw hn A hF hshift σ τ hσ hτ hd hsep holes repeats hcover hwidth hg
    hz₀ hthreshold t s 0 hr hr₀ hrow hbudget hr₁ hr₂ hL hclip hq₀ hMK hMg hI hO hrg hlarge
    fits' ⟨ht,hdepth⟩ ⟨by simpa only [zero_add] using hs,hsdepth⟩ hchild htree hstree hdepth hsdepth recip
    (fun u hu j v h => hrecip u hu j v h.1) (by simpa only [zero_add] using hrepeats)
    (fun u hu j l r h => hsplit u hu j l r h.1) leaf cost _
    (hbranchT t 0 (Or.inl rfl) ⟨ht,hdepth⟩ hgt)
    (by simpa only [zero_add] using hbranchT s t.rows (Or.inr rfl) ⟨hs,hsdepth⟩ hgs)
    h base charge hh hhp hbase hc hsmall hleaf (fun j v hj hv => by
      dsimp only
      have hh := hcharge j v hj.1 hv
      change (120*(1+(1/260 : ℝ))*(v.rows : ℝ)^2*(A.M : ℝ)^2)*(failure j v)^(2/h : ℝ) ≤ _
      convert hh using 1
      dsimp only [C]
      ring) hcost

end WindowTree
