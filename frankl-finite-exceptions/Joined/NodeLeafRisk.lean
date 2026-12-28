module

public import Joined.FiniteLeafBudget
public import Joined.NodeEvalParent

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_leaf_risk {ι Ω : Type*} {m N n : ℕ}
    (leaves : Finset ι) (triple : ι → Bool) (size : ι → ℕ)
    (s : Finset Ω) (mass : Ω → ℝ) (A : Ω → ArtificialOrder m N n)
    (F : ι → Ω → Row n) (cap : ι → Ω → AdjacentRankCap) (h B S P r : ℝ)
    (hh : 2 ≤ h) (hh' : h ≤ 3) (hB : 1 ≤ B) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hm : ∀ x ∈ s, 0 ≤ mass x) (hu : ∑ x ∈ s, mass x = 1)
    (hr : (leaves.card:ℝ) ≤ r) (ht : (leaves.filter fun i => triple i).card ≤ 1) :
    let E (i : ι) (x : Ω) := nodeEval (A x) (F i x) (size i) (cap i x)
    (∀ i ∈ leaves, let t : ℝ := if triple i then 16 else 3;
      let W := if triple i then P else S
      ∑ x ∈ s, mass x*E i x (fun z => |(z:ℝ)|^t) ≤ B*W^t) →
    (∑ i ∈ leaves, ∑ x ∈ s, mass x * rankEnergy (E i x) h) ≤
      (4*(1+1/260)*B)*(r*S^2 + P^2) := by
  intro E hb
  let Λ := Bool × OrderPair m N
  let w (i : ι) (x : Ω) (o : Λ) := capCoinWeight (cap i x).weight o.1/(Fintype.card (OrderPair m N):ℝ)
  let T (i : ι) (x : Ω) (o : Λ) := artificialCappedBlock (A x) (F i x) (size i) (cap i x) o.1 o.2 0 0
  have he (i : ι) (x : Ω) (f : ℤ → ℝ) : (∑ o, w i x o*f (T i x o)) = E i x f := by
    unfold E nodeEval
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    simp only [w,T,← mul_sum]
    ring
  have hw (i : ι) (_ : i ∈ leaves) (x : Ω) (_ : x ∈ s) :
      (∀ o, 0 ≤ w i x o) ∧ ∑ o, w i x o = 1 := by
    obtain ⟨ha,hc⟩ := cap_coin_normalized _ (cap i x).normalized
    refine ⟨fun o => div_nonneg (ha _) (by positivity),?_⟩
    have hh := he i x (fun _ => 1)
    simp only [mul_one,E,nodeEval,sum_const,card_univ,nsmul_eq_mul,
      div_self (by positivity : (Fintype.card (OrderPair m N):ℝ) ≠ 0)] at hh
    exact hh.trans hc
  have hbudget := finite_leaf_budget leaves triple s mass (fun _ _ => Λ) w
    (fun i x o => (T i x o:ℝ)) h (1/260) B S P r hh hh' (by norm_num) hB hS hP hm hu hw hr ht
  refine le_trans (le_of_eq ?_) (hbudget ?_)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    rw [rank_energy_eq _ _ _ _ (he i x)]
  · intro i hi t W
    refine le_trans (le_of_eq ?_) (hb i hi)
    refine sum_congr rfl fun x _ => ?_
    rw [he i x (fun z => |(z:ℝ)|^t)]

end Window.Pairs
