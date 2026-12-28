module

public import Joined.ArtificialDesignTree
public import Joined.ArtificialRankChargeScale
public import Joined.ArtificialTotalCharges

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_leaf_bound {ι Ω α : Type*} [DecidableEq α] [DecidableEq ι]
    (nodes internal leaves : Finset ι) (root : ι) (left right : ι → ι)
    (allRows : Finset α) (block : ι → Finset α) (groups : ι → ℕ) (q J : ℕ)
    (hq : 1 ≤ (q:ℝ))
    (designs : Finset Ω) (mass : Ω → ℝ) (mean risk bottom rank : ι → Ω → ℝ)
    (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (r K C cap M h : ℝ) (hM : 0 ≤ M) (hh : 2 ≤ h)
    (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    (hrows : (allRows.card:ℝ) = r) (hroot : root ∈ nodes) (hcap : (∑ x ∈ designs, mass x * mean root x) ≤ r*cap)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : ∀ f : ι → ℝ, (∑ i ∈ internal, (f (left i) + f (right i))) =
      ∑ i ∈ nodes.erase root, f i)
    (hedge : ∀ i ∈ internal, ∀ j, j = left i ∨ j = right i →
      0 < (block i).card ∧ (block j).card < (block i).card ∧ groups i ≤ (block i).card ∧
      (groups i ≤ 1 → (block i).card ≤ q+2) ∧ 2*groups j ≤ groups i + 1)
    (hrisk : ∀ i, ∀ x ∈ designs, 0 ≤ risk i x)
    (hloss : ∀ i ∈ internal, ∀ x ∈ designs, 0 ≤ bottom i x ∧ 0 ≤ rank i x)
    (hrec : ∀ i ∈ internal, ∀ x ∈ designs, risk i x ≤
      (3/2 : ℝ)*(risk (left i) x + risk (right i) x) +
        (92/3 : ℝ)*((2 * (block i).card * M)^(h-1) * (bottom i x + rank i x))^(2/h))
    (hlocal : ∀ i ∈ internal, ∀ x ∈ designs, mean (left i) x + mean (right i) x ≤
      mean i x + (bottom i x + rank i x) +
        C/K * ((risk (left i) x + risk (right i) x) / (block i).card)) :
    let avg (f : Ω → ℝ) := ∑ x ∈ designs, mass x * f x
    let cost (i : ι) := avg (bottom i) + avg (rank i)
    ∀ (F B δ e S P T : ℝ), 0 ≤ F → 0 ≤ B → 0 ≤ e → h ≤ 3 →
    (∀ i ∈ internal, block i ⊆ allRows) →
    (∀ x ∈ allRows, ∀ i ∈ internal, x ∈ block i → ∀ j ∈ internal, x ∈ block j →
      i ≠ j → (block i).card ≤ (block j).card → 5*(block i).card ≤ 4*(block j).card) →
    (∀ i ∈ internal, cost i ≠ 0 → let b := ((block i).card:ℝ);
      (q:ℝ) ≤ b ∧ cost i/b ≤ F*q^2*B/(δ^2*b^(J+3)) + e*(q/b)^3) →
    (∑ i ∈ leaves, avg (risk i)) ≤ T*(r*S^2 + P^2) →
    let H := F*B/(δ^2*(q:ℝ)^(J+1))+e
    let E := (92/3 : ℝ)*((2*M)^(h-1)*((q:ℝ)^3*H))^(2/h)/q
    (∑ i ∈ leaves, avg (mean i)) / r ≤ cap + 5*H +
      C/K * (8 * 2^(q+2)) * (5*E + T*(S^2 + P^2/r)) := by
  intro avg cost F B δ e S P T hF hB he hh' hsub hsep hc ht H E
  have hm (i) (hi : i ∈ internal) : 0 ≤ cost i :=
    add_nonneg (sum_nonneg fun x hx => mul_nonneg (hmass x hx) (hloss i hi x hx).1)
      (sum_nonneg fun x hx => mul_nonneg (hmass x hx) (hloss i hi x hx).2)
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨hcost,hextra⟩ := artificial_total_charges internal allRows block cost q H M h
    hq hH hM hh hh' hsub hsep hm (fun i hi hn =>
      ⟨(hc i hi hn).1,artificial_rank_charge_scale _ q F B δ e _ J hq (hc i hi hn).1
        hF hB (hc i hi hn).2⟩)
  rw [hrows] at hcost hextra
  refine (artificial_design_tree nodes internal leaves root left right (fun i => (block i).card)
    groups q designs mass mean risk bottom rank hmass hunit r K C cap M h hM hh hr hK hC
    hroot hcap hpart hdisj hchildren hedge hrisk hloss hrec hlocal).trans ?_
  refine add_le_add (add_le_add le_rfl ((div_le_iff₀ hr).mpr (hcost.trans_eq (mul_comm _ _)))) ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (div_le_iff₀ hr).mpr ((add_le_add hextra ht).trans_eq ?_)
  change r*(5*E)+T*(r*S^2+P^2) = (5*E+T*(S^2+P^2/r))*r
  field_simp

end Window.Pairs
