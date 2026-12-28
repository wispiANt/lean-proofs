module

public import Joined.ArtificialNodeCharges
public import Joined.ArtificialRowCharge

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_total_charges {ι α : Type*} [DecidableEq α]
    (nodes : Finset ι) (rows : Finset α) (block : ι → Finset α)
    (cost : ι → ℝ) (q H M h : ℝ) (hq : 1 ≤ q) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hh : 2 ≤ h) (hh' : h ≤ 3)
    (hsub : ∀ i ∈ nodes, block i ⊆ rows)
    (hsep : ∀ x ∈ rows, ∀ i ∈ nodes, x ∈ block i → ∀ j ∈ nodes, x ∈ block j →
      i ≠ j → (block i).card ≤ (block j).card → 5*(block i).card ≤ 4*(block j).card)
    (hm : ∀ i ∈ nodes, 0 ≤ cost i)
    (hc : ∀ i ∈ nodes, cost i ≠ 0 → q ≤ (block i).card ∧
      ((block i).card:ℝ)^2*cost i ≤ q^3*H) :
    let extra i := (92/3 : ℝ)*((2*(block i).card*M)^(h-1)*cost i)^(2/h)
    let E := (92/3 : ℝ)*((2*M)^(h-1)*(q^3*H))^(2/h)/q
    (∑ i ∈ nodes, cost i) ≤ rows.card*(5*H) ∧ (∑ i ∈ nodes, extra i) ≤ rows.card*(5*E) := by
  classical
  intro extra E
  have hq' : 0 < q := by linarith
  have hh₀ : 0 < h := by linarith
  let N := nodes.filter (fun i => cost i ≠ 0)
  have sub : N ⊆ nodes := filter_subset _ _
  have charge (f : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
      (hf : ∀ i ∈ nodes, cost i = 0 → f i = 0)
      (hbound : ∀ i ∈ N, f i / (block i).card ≤ B*(q/(block i).card)) :
      ∑ i ∈ nodes, f i ≤ rows.card*(5*B) := by
    rw [← sum_subset sub (fun i hi hn => hf i hi (by
      by_contra hx
      exact hn (mem_filter.mpr ⟨hi,hx⟩)))]
    exact artificial_row_charge N rows block f q B hq' hB (fun i hi => hsub i (sub hi))
      (fun i hi => (hc i (sub hi) (mem_filter.mp hi).2).1)
      (fun x hx i hi hxi j hj => hsep x hx i (sub hi) hxi j (sub hj)) hbound
  have he (i) (hi : i ∈ N) :=
    artificial_node_charges (block i).card q H M h (cost i) hq
      (hc i (sub hi) (mem_filter.mp hi).2).1 hH hM hh hh' (hm i (sub hi))
      (hc i (sub hi) (mem_filter.mp hi).2).2
  refine ⟨charge cost H hH (fun _ _ h => h) (fun i hi => (he i hi).1),
    charge extra E (by unfold E; positivity) ?_ (fun i hi => (he i hi).2)⟩
  intro i _ hzero
  simp [extra,hzero,Real.zero_rpow (by positivity : 2/h ≠ 0)]

end Window.Pairs
