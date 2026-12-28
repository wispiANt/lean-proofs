module

public import Joined.ArtificialEnergyTree
public import Joined.CapDesignAverage

@[expose] public section

open Finset
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_design_tree {ι Ω : Type*} [DecidableEq ι]
    (nodes internal leaves : Finset ι) (root : ι) (left right : ι → ι)
    (rows groups : ι → ℕ) (q : ℕ)
    (designs : Finset Ω) (mass : Ω → ℝ) (mean risk bottom rank : ι → Ω → ℝ)
    (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (r K C cap M h : ℝ) (hM : 0 ≤ M) (hh : 2 ≤ h)
    (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    (hroot : root ∈ nodes) (hcap : (∑ x ∈ designs, mass x * mean root x) ≤ r*cap)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : ∀ f : ι → ℝ, (∑ i ∈ internal, (f (left i) + f (right i))) =
      ∑ i ∈ nodes.erase root, f i)
    (hedge : ∀ i ∈ internal, ∀ j, j = left i ∨ j = right i →
      0 < rows i ∧ rows j < rows i ∧ groups i ≤ rows i ∧
      (groups i ≤ 1 → rows i ≤ q+2) ∧ 2*groups j ≤ groups i + 1)
    (hrisk : ∀ i, ∀ x ∈ designs, 0 ≤ risk i x)
    (hloss : ∀ i ∈ internal, ∀ x ∈ designs, 0 ≤ bottom i x ∧ 0 ≤ rank i x)
    (hrec : ∀ i ∈ internal, ∀ x ∈ designs, risk i x ≤
      (3/2 : ℝ)*(risk (left i) x + risk (right i) x) +
        (92/3 : ℝ)*((2 * rows i * M)^(h-1) * (bottom i x + rank i x))^(2/h))
    (hlocal : ∀ i ∈ internal, ∀ x ∈ designs, mean (left i) x + mean (right i) x ≤
      mean i x + (bottom i x + rank i x) +
        C/K * ((risk (left i) x + risk (right i) x) / rows i)) :
    let avg (f : Ω → ℝ) := ∑ x ∈ designs, mass x * f x
    let cost (i : ι) := avg (bottom i) + avg (rank i)
    let extra (i : ι) := (92/3 : ℝ)*((2 * rows i * M)^(h-1) * cost i)^(2/h)
    (∑ i ∈ leaves, avg (mean i)) / r ≤ cap + (∑ i ∈ internal, cost i) / r +
      C/K * (8 * 2^(q+2)) * ((∑ i ∈ internal, extra i) + ∑ i ∈ leaves, avg (risk i)) / r := by
  intro avg cost extra
  have havg (f : Ω → ℝ) (hf : ∀ x ∈ designs, 0 ≤ f x) : 0 ≤ avg f :=
    sum_nonneg fun x hx => mul_nonneg (hmass x hx) (hf x hx)
  refine artificial_energy_tree nodes internal leaves root left right rows groups q
    (fun i => avg (mean i)) (fun i => avg (risk i)) cost extra r K C cap hr hK hC
    hroot hcap hpart hdisj hchildren hedge (fun i => havg _ (hrisk i)) ?_ ?_ ?_
  · intro i hi
    have ht : 0 ≤ cost i := add_nonneg (havg _ fun x hx => (hloss i hi x hx).1)
      (havg _ fun x hx => (hloss i hi x hx).2)
    unfold extra
    positivity
  · intro i hi
    exact cap_moment_increase_average designs mass (risk (left i)) (risk (right i))
      (risk i) (bottom i) (rank i) hmass hunit h (2 * rows i * M) hh (by positivity)
      (hloss i hi) (hrec i hi)
  · intro i hi
    unfold cost avg
    simp only [← sum_add_distrib, sum_div, mul_sum]
    refine sum_le_sum fun x hx => ?_
    exact le_trans (le_of_eq (by rw [← mul_add]))
      ((mul_le_mul_of_nonneg_left (hlocal i hi x hx) (hmass x hx)).trans_eq (by ring))

end Window.Pairs
