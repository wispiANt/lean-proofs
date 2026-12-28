module

public import Joined.NodeCapInduction

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cap_tree (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ι : Type*} [DecidableEq ι] {m N n r : ℕ}
    (internal : Finset ι) (size : ι → ℕ) (left right : ι → ι)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n) (F : ι → Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hσ : StrictMono σ) (hτ : StrictMono τ)
    (hc : NodeScore I c) (hD : Shifted D) (hq : 2 ≤ q)
    (hm : M = 10*q*L) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hMK : 8*M ≤ K) (hMg : 8*M ≤ g) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (C : ℝ) (hC : 0 ≤ C) (hcoef : ∀ x, |c x| ≤ C) (hs : 2*C+1 ≤ δ*P/(20*q))
    (hM : 0 < M) (hlarge : 8000 ≤ K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(M:ℝ)+L)/K ≤ η)
    (hedge : ∀ i ∈ internal, let a := size (left i); let b := size (right i);
      0 < a ∧ 0 < b ∧ size i = a+b ∧ a ≤ 4*b ∧ b ≤ 4*a ∧ 5*(a+b) ≤ 3*r ∧
      ((a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b)))
    (hrep : ∀ i ∈ internal, let R := F (left i); let S := F (right i);
      F i = R ∪ S ∧ Disjoint R S ∧ 4*R.card ≤ size (left i)*g ∧ 4*S.card ≤ size (right i)*g ∧
      Disjoint (univ.map τ ∪ F i) I ∧ Disjoint (univ.map σ ∪ univ.map τ) (F i))
    (base : ι → AdjacentRankCap),
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let C₁ := 130*completedMergerMeanError 2300000 h
    let idR := fun i : ℤ => (i:ℝ)
    ∃ cap : ι → AdjacentRankCap, (∀ i ∉ internal, cap i = base i) ∧
      ∀ i ∈ internal, let μ := nodeEval A (F (left i)) (size (left i)) (cap (left i));
                      let ν := nodeEval A (F (right i)) (size (right i)) (cap (right i));
                      let law := nodeEval A (F i) (size i) (cap i);
                      let E := rankEnergy μ h + rankEnergy ν h;
                      let B := (size i:ℝ);
                      let loss := B*nodeCost σ τ I (F i) c K g L M q J h₀ δ ε P D (size i);
                      0 ≤ loss ∧ μ idR + ν idR ≤ law idR + loss + C₁/K*(E/B) ∧
                      rankEnergy law h ≤ (3/2:ℝ)*E + (92/3:ℝ)*((2*B*M)^(h-1)*loss)^(2/h) := by
  obtain ⟨η,hη',hcap⟩ := node_cost_cap h hh hhp
  refine ⟨η,hη',?_⟩
  intro ι inst m N n r internal size left right σ τ I F c K g L M q J h₀ δ ε P D hin hσ hτ
    hc hD hq hm hP he hed hMK hMg hI hO hrg C hC hcoef hs hM hlarge hsmall hη hedge hrep base A C₁ idR
  refine node_cap_induction internal size left right base (fun i p t cap =>
      let μ := nodeEval A (F (left i)) (size (left i)) p;
                      let ν := nodeEval A (F (right i)) (size (right i)) t;
                      let law := nodeEval A (F i) (size i) cap;
                      let E := rankEnergy μ h + rankEnergy ν h;
                      let B := (size i:ℝ);
                      let loss := B*nodeCost σ τ I (F i) c K g L M q J h₀ δ ε P D (size i);
                      0 ≤ loss ∧ μ idR + ν idR ≤ law idR + loss + C₁/K*(E/B) ∧
                      rankEnergy law h ≤ (3/2:ℝ)*E + (92/3:ℝ)*((2*B*M)^(h-1)*loss)^(2/h)) ?_ ?_
  · intro i hi
    obtain ⟨ha,hb,hsize,_⟩ := hedge i hi
    omega
  intro i hi p t
  obtain ⟨ha,hb,hsize,hab,hba,hrows,ht⟩ := hedge i hi
  obtain ⟨heq,hrs,hr,hs',hout,hfree⟩ := hrep i hi
  rw [heq] at hout hfree
  have hl := hlarge.trans (Nat.le_mul_of_pos_left K (Nat.add_pos_left ha (size (right i))))
  obtain ⟨cap,loss,hpos,hle,hmean,henergy⟩ := hcap σ τ I (F (left i)) (F (right i)) c K g L M q J
    h₀ δ ε P D hin hout hfree hrs hc hD hq ht hab hba hm hP he hed hrows hMK hMg hI hO hrg
    hr hs' C hC hcoef hs hσ hτ ha hb hM hl hsmall hη p t
  refine ⟨cap,?_⟩
  rw [hsize,heq]
  refine ⟨hpos.trans hle,hmean.trans (add_le_add (add_le_add le_rfl hle) le_rfl),
    henergy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hpos)
    (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by positivity) _))
    (div_nonneg (by norm_num) (by linarith))

end Window.Pairs
