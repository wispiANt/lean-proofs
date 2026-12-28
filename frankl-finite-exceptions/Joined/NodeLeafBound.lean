module

public import Joined.NodeLeafRisk
public import Joined.NodeTreeRootBound

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_leaf_bound (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ι Ω α : Type*} [DecidableEq ι] [DecidableEq α] {m N n r : ℕ}
    (nodes internal leaves : Finset ι) (root : ι) (left right : ι → ι)
    (allRows : Finset α) (block : ι → Finset α) (groups : ι → ℕ) (q : ℕ)
    (designs : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ designs, 0 ≤ mass x)
    (hunit : ∑ x ∈ designs, mass x = 1) (hr : 0 < r) (hrows : allRows.card = r)
    (hroot : root ∈ internal)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : ∀ f : ι → ℝ, (∑ i ∈ internal, (f (left i) + f (right i))) =
      ∑ i ∈ nodes.erase root, f i)
    (hgroup : ∀ i ∈ internal, ∀ j, j = left i ∨ j = right i →
      0 < (block i).card ∧ (block j).card < (block i).card ∧ groups i ≤ (block i).card ∧
      (groups i ≤ 1 → (block i).card ≤ q+2) ∧ 2*groups j ≤ groups i + 1)
    (hsub : ∀ i ∈ internal, block i ⊆ allRows)
    (hchain : ∀ x ∈ allRows, ∀ i ∈ internal, x ∈ block i → ∀ j ∈ internal, x ∈ block j →
      i ≠ j → (block i).card ≤ (block j).card → 5*(block i).card ≤ 4*(block j).card)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F : ι → Ω → Row n)
    (c : Fin n → ℝ) (K g L M J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : ∀ x, univ.map (σ x) ⊆ I) (hσ : ∀ x, StrictMono (σ x)) (hτ : ∀ x, StrictMono (τ x))
    (hc : NodeScore I c) (hD : Shifted D) (hq : 2 ≤ q)
    (hm : M = 10*q*L) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hMK : 8*M ≤ K) (hMg : 8*M ≤ g) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (C : ℝ) (hC : 0 ≤ C) (hcoef : ∀ x, |c x| ≤ C) (hs : 2*C+1 ≤ δ*P/(20*q))
    (hM : 0 < M) (hlarge : 8000 ≤ K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(M:ℝ)+L)/K ≤ η)
    (triple : ι → Bool) (base : ι → Ω → AdjacentRankCap)
    (hcount : leaves.card ≤ r) (htriple : (leaves.filter fun i => triple i).card ≤ 1)
    (S B T e A cap : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hT : 1 ≤ T) (he' : 0 ≤ e)
    (hA : 0 ≤ A) (hJ : 4 ≤ J),
    let size (i : ι) := (block i).card
    let O (x : Ω) := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let E (i : ι) (x : Ω) (p : AdjacentRankCap) := nodeEval (O x) (F i x) (size i) p
    let price (i : ι) (x : Ω) := nodeCost (σ x) (τ x) I (F i x) c K g L M q J h₀ δ ε P D (size i)
    let idR := fun i : ℤ => (i:ℝ)
    let avg (f : Ω → ℝ) := ∑ x ∈ designs, mass x*f x
    (∀ i ∈ internal.erase root, let a := size (left i); let b := size (right i);
      0 < a ∧ 0 < b ∧ size i = a+b ∧ a ≤ 4*b ∧ b ≤ 4*a ∧ 5*(a+b) ≤ 3*r ∧
      ((a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b))) →
    (∀ x, ∀ i ∈ internal.erase root, let R := F (left i) x; let U := F (right i) x;
      F i x = R ∪ U ∧ Disjoint R U ∧ 4*R.card ≤ size (left i)*g ∧ 4*U.card ≤ size (right i)*g ∧
      Disjoint (univ.map (τ x) ∪ F i x) I ∧ Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F i x)) →
    (∀ p u : Ω → AdjacentRankCap, avg (fun x => E (left root) x (p x) idR +
      E (right root) x (u x) idR) ≤ r*cap) →
    (∀ i ∈ internal.erase root, q ≤ size i → let b := (size i:ℝ);
      avg (price i) ≤ A*q^2*B/(δ^2*b^(J-1)) + e*(q/b)^3) →
    (∀ i ∈ leaves, let t : ℝ := if triple i then 16 else 3;
      let W := if triple i then P else S
      avg (fun x => E i x (base i x) (fun z => |(z:ℝ)|^t)) ≤ T*W^t) →
    let H := A*B/(δ^2*(q:ℝ)^(J-3))+e
    let V := (92/3 : ℝ)*((2*(M:ℝ))^(h-1)*((q:ℝ)^3*H))^(2/h)/q
    let C₁ := 130*completedMergerMeanError 2300000 h
    (∑ i ∈ leaves, avg (fun x => E i x (base i x) idR))/r ≤ cap + 5*H +
      C₁/K * (8 * 2^(q+2)) * (5*V + (4*(1+1/260)*T)*(S^2 + P^2/r)) := by
  obtain ⟨η,hη',hcaps⟩ := node_cap_tree h hh hhp
  refine ⟨η,hη',?_⟩
  intro ι Ω α inst inst' m N n r nodes internal leaves root left right allRows block groups q
    designs mass hmass hunit hr hrows hroot hpart hdisj hchildren hgroup hsub hchain σ τ I F c
    K g L M J h₀ δ ε P D hin hσ hτ hc hD hq hm hP he hed hMK hMg hI hO hrg C hC hcoef hs
    hM hlarge hsmall hη triple base hcount htriple S B T e A cap hS hB hT he' hA hJ
    size O E price idR avg hedge hrep htop hprice hleaf H V C₁
  choose p hp hstep using fun x : Ω =>
    hcaps (internal.erase root) size left right (σ x) (τ x) I (fun i => F i x)
      c K g L M q J h₀ δ ε P D (hin x) (hσ x) (hτ x) hc hD hq hm hP he hed hMK hMg
      hI hO hrg C hC hcoef hs hM hlarge hsmall hη hedge (hrep x) (fun i => base i x)
  let μ (i : ι) (x : Ω) := E i x (p x i) idR
  let R (i : ι) (x : Ω) := rankEnergy (E i x (p x i)) h
  have hbase (i : ι) (hi : i ∈ leaves) (x : Ω) : p x i = base i x :=
    hp x i (fun h => disjoint_left.mp hdisj (mem_erase.mp h).2 hi)
  have hmean : (∑ i ∈ leaves, avg (fun x => E i x (base i x) idR)) =
      ∑ i ∈ leaves, avg (μ i) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [μ,hbase i hi]
  have hrisk : (∑ i ∈ leaves, avg (R i)) ≤ 4*(1+1/260)*T*((r:ℝ)*S^2+P^2) := by
    refine node_leaf_risk leaves triple size designs mass O F (fun i x => p x i) h T S P r
      hh.le (by linarith) hT hS hP hmass hunit (by exact_mod_cast hcount) htriple ?_
    intro i hi t W
    simp only [hbase i hi]
    exact hleaf i hi
  have hp' (i : ι) (hi : i ∈ internal.erase root) :
      ((q:ℝ) ≤ (block i).card ∧ avg (price i) ≤
        A*q^2*B/(δ^2*((block i).card:ℝ)^(J-4+3))+e*(q/((block i).card:ℝ))^3) ∨
        avg (price i) = 0 := by
    rcases le_or_gt q (size i) with hqi|hqi
    · rw [show J-4+3 = J-1 by omega]
      exact Or.inl ⟨by change (q:ℝ) ≤ (size i:ℝ);exact_mod_cast hqi,hprice i hi hqi⟩
    · right
      unfold avg price
      exact sum_eq_zero fun x _ => by rw [node_cost_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hqi,mul_zero]
  have hC₁ : 0 ≤ C₁ := by unfold C₁ completedMergerMeanError;positivity
  have res := node_tree_root_bound nodes internal leaves root left right allRows block groups q (J-4)
    (by exact_mod_cast (show 1 ≤ q by omega)) designs mass μ R price hmass hunit r K C₁ cap M h
    (by positivity) hh.le (by positivity) (by positivity) hC₁ (by exact_mod_cast hrows)
    hroot (htop (fun x => p x (left root)) (fun x => p x (right root))) hpart hdisj hchildren
    hgroup (fun i x _ => by unfold R rankEnergy; dsimp only;positivity)
    (fun i hi x _ => (hstep x i hi).1) (fun i hi x _ => (hstep x i hi).2.2)
    (fun i hi x _ => (hstep x i hi).2.1) A B δ e S P (4*(1+1/260)*T) hA hB he' (by linarith)
    hsub hchain hp' hrisk
  rw [show J-4+1 = J-3 by omega] at res
  rw [hmean]
  exact res

end Window.Pairs
