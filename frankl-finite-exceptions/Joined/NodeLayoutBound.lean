module

public import Joined.NodeLayout
public import Joined.NodeLeafBound

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout_bound (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} {m N n r : ℕ}
    (internal leaves : Finset RowVertex) (root : RowVertex) (left right : RowVertex → RowVertex)
    (q : ℕ) (htree : NodeLayout q (r%2) root internal leaves left right)
    (hroot : root ∈ internal) (hrows : root.1.card = r)
    (hbalance : ∀ i ∈ internal.erase root, 5*i.1.card ≤ 3*r)
    (designs : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ designs, 0 ≤ mass x)
    (hunit : ∑ x ∈ designs, mass x = 1) (hr : 0 < r)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F : RowVertex → Ω → Row n)
    (c : Fin n → ℝ) (K g L M J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : ∀ x, univ.map (σ x) ⊆ I) (hσ : ∀ x, StrictMono (σ x)) (hτ : ∀ x, StrictMono (τ x))
    (hc : NodeScore I c) (hD : Shifted D) (hq : 2 ≤ q)
    (hm : M = 10*q*L) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hMK : 8*M ≤ K) (hMg : 8*M ≤ g) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (C : ℝ) (hC : 0 ≤ C) (hcoef : ∀ x, |c x| ≤ C) (hs : 2*C+1 ≤ δ*P/(20*q))
    (hM : 0 < M) (hlarge : 8000 ≤ K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(M:ℝ)+L)/K ≤ η)
    (S B T e A cap : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hT : 1 ≤ T) (he' : 0 ≤ e)
    (hA : 0 ≤ A) (hJ : 4 ≤ J) (goal : RowVertex → ℝ),
    let size (i : RowVertex) := i.1.card
    let O (x : Ω) := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let E (i : RowVertex) (x : Ω) (p : AdjacentRankCap) := nodeEval (O x) (F i x) (size i) p
    let price (i : RowVertex) (x : Ω) := nodeCost (σ x) (τ x) I (F i x) c K g L M q J h₀ δ ε P D (size i)
    let idR := fun i : ℤ => (i:ℝ)
    let avg (f : Ω → ℝ) := ∑ x ∈ designs, mass x*f x
    (∀ x, ∀ i ∈ internal.erase root, let R := F (left i) x; let U := F (right i) x;
      F i x = R ∪ U ∧ Disjoint R U ∧ 4*R.card ≤ size (left i)*g ∧ 4*U.card ≤ size (right i)*g ∧
      Disjoint (univ.map (τ x) ∪ F i x) I ∧ Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F i x)) →
    (∀ p u : Ω → AdjacentRankCap, avg (fun x => E (left root) x (p x) idR +
      E (right root) x (u x) idR) ≤ r*cap) →
    (∀ i ∈ internal.erase root, q ≤ size i → let b := (size i:ℝ);
      avg (price i) ≤ A*q^2*B/(δ^2*b^(J-1)) + e*(q/b)^3) →
    (∀ i ∈ leaves, let t : ℝ := if size i = 3 then 16 else 3
      let W := if size i = 3 then P else S
      ∃ p : Ω → AdjacentRankCap, goal i ≤ avg (fun x => E i x (p x) idR) ∧
        avg (fun x => E i x (p x) (fun z => |(z:ℝ)|^t)) ≤ T*W^t) →
    let H := A*B/(δ^2*(q:ℝ)^(J-3))+e
    let V := (92/3 : ℝ)*((2*(M:ℝ))^(h-1)*((q:ℝ)^3*H))^(2/h)/q
    let C₁ := 130*completedMergerMeanError 2300000 h
    (∑ i ∈ leaves, goal i)/r ≤ cap + 5*H +
      C₁/K * (8 * 2^(q+2)) * (5*V + (4*(1+1/260)*T)*(S^2 + P^2/r)) := by
  obtain ⟨η,hη',bound⟩ := node_leaf_bound h hh hhp
  refine ⟨η,hη',?_⟩
  intro Ω m N n r internal leaves root left right q htree hroot hrows hbalance designs mass hmass
    hunit hr σ τ I F c K g L M J h₀ δ ε P D hin hσ hτ hc hD hq hm hP he hed hMK hMg hI hO hrg
    C hC hcoef hs hM hlarge hsmall hη S B T e A cap hS hB hT he' hA hJ goal size O E price idR avg
    hpool htop hprice hleaf
  letI : Nonempty AdjacentRankCap := ⟨⟨0,0,by simp⟩⟩
  choose! base hlo hpow using hleaf
  obtain ⟨hd,hchildren,_⟩ := node_layout_identities htree hroot
  obtain ⟨hsub,_,hcount,htriple,hchain,hlink,_⟩ := htree
  let triple (i : RowVertex) := decide (size i = 3)
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum hlo) (Nat.cast_nonneg r)) ?_
  apply bound (internal ∪ leaves) internal leaves root left right root.1 Prod.fst Prod.snd q designs mass
    hmass hunit hr hrows hroot rfl hd hchildren ?_ (fun i hi => (hsub i hi).2) ?_
    σ τ I F c K g L M J h₀ δ ε P D hin hσ hτ hc hD hq hm hP he hed hMK hMg hI hO hrg
    C hC hcoef hs hM hlarge hsmall hη triple base (hcount.trans_eq hrows) ?_
    S B T e A cap hS hB hT he' hA hJ ?_ hpool htop hprice ?_
  · intro i hi j hj
    obtain ⟨hd',heq,ha,hb,_,_,hg,hu,h₁,h₂,_⟩ := hlink i hi
    have ht : i.1.card = (left i).1.card + (right i).1.card := by rw [← heq,card_union_of_disjoint hd']
    rcases hj with rfl|rfl <;> exact ⟨by omega,by omega,by omega,fun h => by specialize hu h;omega,by omega⟩
  · intro x _ i hi hx j hj hy hne hle
    exact hchain i hi j hj hne (fun hd' => disjoint_left.mp hd' hx hy) hle
  · simp only [triple,decide_eq_true_eq,size,htriple]
    omega
  · intro i hi
    obtain ⟨hd',heq,ha,hb,h₁,h₂,_,_,_,_,hu,_⟩ := hlink i (mem_erase.mp hi).2
    have ht : i.1.card = (left i).1.card + (right i).1.card := by rw [← heq,card_union_of_disjoint hd']
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) ha,lt_of_lt_of_le (by decide : 0 < 2) hb,ht,h₁,h₂,ht ▸ hbalance i hi,hu⟩
  · intro i hi
    simpa only [triple,decide_eq_true_eq] using hpow i hi

end Window.Pairs
