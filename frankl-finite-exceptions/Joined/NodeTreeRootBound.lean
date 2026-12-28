module

public import Joined.ArtificialLeafBound
public import Joined.NodeCapTree

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_tree_root_bound {ι Ω α : Type*} [DecidableEq α] [DecidableEq ι]
    (nodes internal leaves : Finset ι) (root : ι) (left right : ι → ι)
    (allRows : Finset α) (block : ι → Finset α) (groups : ι → ℕ) (q J : ℕ)
    (hq : 1 ≤ (q:ℝ))
    (designs : Finset Ω) (mass : Ω → ℝ) (mean risk price : ι → Ω → ℝ)
    (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (r K C cap M h : ℝ) (hM : 0 ≤ M) (hh : 2 ≤ h)
    (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    (hrows : (allRows.card:ℝ) = r) (hroot : root ∈ internal) (hcap : (∑ x ∈ designs, mass x * (mean (left root) x + mean (right root) x)) ≤ r*cap)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : ∀ f : ι → ℝ, (∑ i ∈ internal, (f (left i) + f (right i))) =
      ∑ i ∈ nodes.erase root, f i)
    (hedge : ∀ i ∈ internal, ∀ j, j = left i ∨ j = right i →
      0 < (block i).card ∧ (block j).card < (block i).card ∧ groups i ≤ (block i).card ∧
      (groups i ≤ 1 → (block i).card ≤ q+2) ∧ 2*groups j ≤ groups i + 1)
    (hrisk : ∀ i, ∀ x ∈ designs, 0 ≤ risk i x)
    (hloss : ∀ i ∈ internal.erase root, ∀ x ∈ designs, 0 ≤ (block i).card * price i x)
    (hrec : ∀ i ∈ internal.erase root, ∀ x ∈ designs, risk i x ≤
      (3/2 : ℝ)*(risk (left i) x + risk (right i) x) +
        (92/3 : ℝ)*((2 * (block i).card * M)^(h-1) * ((block i).card * price i x))^(2/h))
    (hlocal : ∀ i ∈ internal.erase root, ∀ x ∈ designs, mean (left i) x + mean (right i) x ≤
      mean i x + ((block i).card * price i x) +
        C/K * ((risk (left i) x + risk (right i) x) / (block i).card)) :
    let avg (f : Ω → ℝ) := ∑ x ∈ designs, mass x * f x
    ∀ (F B δ e S P T : ℝ), 0 ≤ F → 0 ≤ B → 0 ≤ e → h ≤ 3 →
    (∀ i ∈ internal, block i ⊆ allRows) →
    (∀ x ∈ allRows, ∀ i ∈ internal, x ∈ block i → ∀ j ∈ internal, x ∈ block j →
      i ≠ j → (block i).card ≤ (block j).card → 5*(block i).card ≤ 4*(block j).card) →
    (∀ i ∈ internal.erase root, let b := ((block i).card:ℝ);
      ((q:ℝ) ≤ b ∧ avg (price i) ≤ F*q^2*B/(δ^2*b^(J+3)) + e*(q/b)^3) ∨ avg (price i) = 0) →
    (∑ i ∈ leaves, avg (risk i)) ≤ T*(r*S^2 + P^2) →
    let H := F*B/(δ^2*(q:ℝ)^(J+1))+e
    let E := (92/3 : ℝ)*((2*M)^(h-1)*((q:ℝ)^3*H))^(2/h)/q
    (∑ i ∈ leaves, avg (mean i)) / r ≤ cap + 5*H +
      C/K * (8 * 2^(q+2)) * (5*E + T*(S^2 + P^2/r)) := by
  intro avg F B δ e S P T hF hB he hh' hsub hchain hprice hleaf
  let μ (i : ι) (x : Ω) := if i = root then mean (left i) x + mean (right i) x else mean i x
  let V (i : ι) (x : Ω) := if i = root then 0 else risk i x
  let L (i : ι) (x : Ω) := if i = root then 0 else (block i).card * price i x
  have hne (i : ι) (hi : i ∈ internal) : left i ≠ root ∧ right i ≠ root := by
    let g (j : ι) : ℝ := if j = root then 1 else 0
    have ht := hchildren g
    have hz : (∑ j ∈ nodes.erase root, g j) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (mem_erase.mp hj).1
    have hn (j : ι) : 0 ≤ g j := by unfold g;split <;> norm_num
    have h := (single_le_sum (f := fun j => g (left j)+g (right j))
      (fun j _ => add_nonneg (hn _) (hn _)) hi).trans_eq (ht.trans hz)
    constructor
    · intro e;rw [e,show g root = 1 by simp [g]] at h;linarith [hn (right i)]
    · intro e;rw [e,show g root = 1 by simp [g]] at h;linarith [hn (left i)]
  have hnr (i : ι) (hi : i ∈ leaves) : i ≠ root := fun h => disjoint_left.mp hdisj (h.symm ▸ hroot) hi
  have hv (i : ι) (x : Ω) (hx : x ∈ designs) : 0 ≤ V i x := by
    unfold V; split
    · exact le_rfl
    · exact hrisk i x hx
  have hl (i : ι) (hi : i ∈ internal) (x : Ω) (hx : x ∈ designs) : 0 ≤ L i x := by
    unfold L; split
    · exact le_rfl
    · next h => exact hloss i (mem_erase.mpr ⟨h,hi⟩) x hx
  have hroot' : root ∈ nodes := hpart ▸ mem_union_left _ hroot
  have h := artificial_leaf_bound nodes internal leaves root left right allRows block groups q J
    hq designs mass μ V L (fun _ _ => 0) hmass hunit r K C cap M h hM hh hr hK hC hrows hroot'
    (by simpa only [μ,ite_true] using hcap) hpart hdisj hchildren hedge hv
    (fun i hi x hx => ⟨hl i hi x hx,le_rfl⟩) (by
      intro i hi x hx
      obtain ⟨ha,hb⟩ := hne i hi
      by_cases h : i = root
      · rw [show V i x = 0 by simp [V,h]]
        have h₁ := hv (left i) x hx
        have h₂ := hv (right i) x hx
        have h₃ := hl i hi x hx
        exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg h₁ h₂))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hM) _)
            (add_nonneg h₃ le_rfl)) _))
      · simpa only [V,L,ite_eq_right h,ite_eq_right ha,ite_eq_right hb,add_zero] using
          hrec i (mem_erase.mpr ⟨h,hi⟩) x hx) (by
      intro i hi x hx
      obtain ⟨ha,hb⟩ := hne i hi
      by_cases h : i = root
      · have h₁ := hv (left i) x hx
        have h₂ := hv (right i) x hx
        simp only [μ,ite_eq_right ha,ite_eq_right hb,ite_eq_left h,L,add_zero]
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hC hK.le) (div_nonneg (add_nonneg h₁ h₂) (Nat.cast_nonneg _)))
      · simpa only [μ,V,L,ite_eq_right h,ite_eq_right ha,ite_eq_right hb,add_zero] using
          hlocal i (mem_erase.mpr ⟨h,hi⟩) x hx)
  have hv' : (∑ i ∈ leaves, avg (V i)) = ∑ i ∈ leaves, avg (risk i) := by
    exact sum_congr rfl fun i hi => by simp [V,hnr i hi]
  have hμ : (∑ i ∈ leaves, avg (mean i)) = ∑ i ∈ leaves, avg (μ i) := by
    exact sum_congr rfl fun i hi => by simp [μ,hnr i hi]
  rw [hμ]
  refine h F B δ e S P T hF hB he hh' hsub hchain ?_ (hv'.trans_le hleaf)
  intro i hi hz
  have hnr' : i ≠ root := by intro e;subst i;simp [L] at hz
  have hcost : avg (L i) + avg (fun _ => 0) = (block i).card * avg (price i) := by
    simp only [avg,L,ite_eq_right hnr',mul_zero,sum_const_zero,add_zero,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change avg (L i) + avg (fun _ => 0) ≠ 0 at hz
  rw [hcost] at hz
  change (q:ℝ) ≤ (block i).card ∧ (avg (L i) + avg (fun _ => 0))/((block i).card:ℝ) ≤ _
  rw [hcost,mul_div_cancel_left₀ _ (left_ne_zero_of_mul hz)]
  exact (hprice i (mem_erase.mpr ⟨hnr',hi⟩)).resolve_right (right_ne_zero_of_mul hz)

end Window.Pairs
