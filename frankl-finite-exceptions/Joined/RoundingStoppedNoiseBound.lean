module

public import Joined.MatchingLabelOutcomes
public import Joined.PairRoundingExperiment
public import Joined.RoundingNoiseHistoryTransfer
public import Joined.RoundingTerminalResidual

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 1000000 in
/-- Conditional on the label swaps, the recentered field error at
any selected rank is bounded by three rectangle maxima. The nonlinear
maximum is charged to the terminal residual's noise energy. -/
theorem rounding_stopped_noise_bound {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a) (W : ℕ)
    (hW : W ≤ b.K ∧ W ≤ b.g) (hK : b.K+W < b.m) (hG : b.g+W < b.N)
    (hFitI : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.K+W ≤ (F j).insideSize) (b.K+W+(F j).insideSize ≤ b.m) (F j).mode)
    (hFitO : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.g+W ≤ (F j).outsideSize) (b.g+W+(F j).outsideSize ≤ b.N) (F j).mode)
    (σ : ChainOrders b) (β : ℝ) (v : Fin a.n → ℝ)
    (s : ChainOrders b → ℤ) (hs : ∀ o, |s o| ≤ (W : ℤ)) :
    let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
    let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
    let r := roundingTerminalResidual b hm F W β d₁ d₂
    let Z (o : ChainOrders b) := score v ((chainOfOrders o).row 0)
    let Φ (X : Row a.n) := ∑ j, (F j).value b X
    let E (o : ChainOrders b) :=
      Φ ((chainOfOrders (pairRoundingRelabel o σ)).row (s o))-Φ ((chainOfOrders o).row (s o))-
        (Z (pairRoundingRelabel o σ)-Z o)
    let L₁ (t : ℕ) (p : Equiv.Perm (Fin b.m)) :=
      (((b.m-b.K : ℕ) : ℝ)/((b.m-t : ℕ) : ℝ))*score (fun x => d₁ (σ.1 x)-d₁ x) (orderedPrefix p t)
    let L₂ (t : ℕ) (q : Equiv.Perm (Fin b.N)) :=
      (((b.N-b.g : ℕ) : ℝ)/((b.N-t : ℕ) : ℝ))*score (fun x => d₂ (σ.2 x)-d₂ x) (orderedPrefix q t)
    let I (p : Equiv.Perm (Fin b.m)) :=
      (range (2*W+1)).sup' nonempty_range_add_one fun j => |L₁ (b.K-W+j) p-L₁ b.K p|
    let O (q : Equiv.Perm (Fin b.N)) :=
      (range (2*W+1)).sup' nonempty_range_add_one fun j => |L₂ (b.g-W+j) q-L₂ b.g q|
    (𝔼 o : ChainOrders b, (E o)^2) ≤
      48*(𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
        let X := orderedPrefix p (b.K+W)
        let Y := orderedPrefix q (b.g+W)
        (r (X.map σ.1.toEmbedding) (Y.map σ.2.toEmbedding)-r X Y)^2)+
      3*(𝔼 p : Equiv.Perm (Fin b.m), (I p)^2)+3*(𝔼 q : Equiv.Perm (Fin b.N), (O q)^2) := by
  classical
  intro d₁ d₂ r Z Φ E L₁ L₂ I O
  let k := b.K-W
  let l := b.g-W
  let N := 2*W
  let U (i : ℕ) (p : Equiv.Perm (Fin b.m)) := orderedPrefix p (k+i)
  let V (j : ℕ) (q : Equiv.Perm (Fin b.N)) := orderedPrefix q (l+j)
  let φ (X : Row b.m) (Y : Row b.N) := Φ (rankPairRow b hm (X,Y))
  let A (i j : ℕ) (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
    φ ((U i p).map σ.1.toEmbedding) ((V j q).map σ.2.toEmbedding)-φ (U i p) (V j q)-
      (L₁ (k+i) p+L₂ (l+j) q)
  let M (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
    (range (N+1)).sup' nonempty_range_add_one fun i =>
      (range (N+1)).sup' nonempty_range_add_one fun j => |A i j p q|
  have hIEnd : k+N = b.K+W := by dsimp [k,N]; omega
  have hOEnd : l+N = b.g+W := by dsimp [l,N]; omega
  have hMax := rounding_noise_history_transfer b hm F k l N N (hIEnd ▸ hK) (hOEnd ▸ hG)
    (fun j => by rw [hIEnd]; exact hFitI j) (fun j => by rw [hOEnd]; exact hFitO j) σ.1 σ.2 d₁ d₂
  have hScore {n : ℕ} (d : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (X : Row n) :
      score d (X.map π.toEmbedding)-score d X = score (fun x => d (π x)-d x) X := by
    simp only [score,sum_map,Equiv.toEmbedding_apply,sum_sub_distrib]
  have ht (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      A N N p q = r ((U N p).map σ.1.toEmbedding) ((V N q).map σ.2.toEmbedding)-r (U N p) (V N q) := by
    unfold A L₁ L₂ r roundingTerminalResidual φ Φ
    dsimp only [U,V]
    rw [hIEnd,hOEnd,← hScore,← hScore]
    ring
  have hCen (o : ChainOrders b) : Z (pairRoundingRelabel o σ)-Z o = L₁ b.K o.1+L₂ b.g o.2 := by
    unfold Z
    rw [chain_row_as_rank_pair hm,chain_row_as_rank_pair hm]
    simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast]
    rw [central_score_part_sum hm v,central_score_part_sum hm v]
    simp only [pairRoundingRelabel,ordered_prefix_relabel]
    have h₁ : ((b.m-b.K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show b.m-b.K ≠ 0 by omega)
    have h₂ : ((b.N-b.g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show b.N-b.g ≠ 0 by omega)
    unfold L₁ L₂
    simp only [div_self h₁,div_self h₂,one_mul]
    rw [← hScore d₁ σ.1,← hScore d₂ σ.2]
    unfold d₁ d₂
    ring
  have hPt (o : ChainOrders b) : (E o)^2 ≤ 3*((M o.1 o.2)^2+(I o.1)^2+(O o.2)^2) := by
    let i := (((W : ℤ)+s o).toNat)
    let j := (((W : ℤ)-s o).toNat)
    have H := abs_le.mp (hs o)
    have hi : i ∈ range (N+1) := by rw [mem_range]; dsimp [i,N]; omega
    have hj : j ∈ range (N+1) := by rw [mem_range]; dsimp [j,N]; omega
    have hI' : k+i = ((b.K : ℤ)+s o).toNat := by dsimp [k,i]; omega
    have hO' : l+j = ((b.g : ℤ)-s o).toNat := by dsimp [l,j]; omega
    have hA : |A i j o.1 o.2| ≤ M o.1 o.2 :=
      (le_sup' (fun j => |A i j o.1 o.2|) hj).trans
        (le_sup' (fun i => (range (N+1)).sup' nonempty_range_add_one fun j => |A i j o.1 o.2|) hi)
    have hD₁ : |L₁ (k+i) o.1-L₁ b.K o.1| ≤ I o.1 :=
      le_sup' (fun i => |L₁ (k+i) o.1-L₁ b.K o.1|) hi
    have hD₂ : |L₂ (l+j) o.2-L₂ b.g o.2| ≤ O o.2 :=
      le_sup' (fun j => |L₂ (l+j) o.2-L₂ b.g o.2|) hj
    have hEq : E o = A i j o.1 o.2+(L₁ (k+i) o.1-L₁ b.K o.1)+(L₂ (l+j) o.2-L₂ b.g o.2) := by
      unfold E A φ U V
      rw [hCen,chain_row_as_rank_pair hm,chain_row_as_rank_pair hm,hI',hO']
      simp only [pairRoundingRelabel,ordered_prefix_relabel]
      ring
    rw [hEq]
    have hP₁ := pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hP₂ := pow_le_pow_left₀ (abs_nonneg _) hD₁ 2
    have hP₃ := pow_le_pow_left₀ (abs_nonneg _) hD₂ 2
    simp only [sq_abs] at hP₁ hP₂ hP₃
    let x := A i j o.1 o.2
    let y := L₁ (k+i) o.1-L₁ b.K o.1
    let z := L₂ (l+j) o.2-L₂ b.g o.2
    change (x+y+z)^2 ≤ _
    change x^2 ≤ _ at hP₁
    change y^2 ≤ _ at hP₂
    change z^2 ≤ _ at hP₃
    nlinarith only [hP₁,hP₂,hP₃,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have hT : (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N), (M p q)^2) ≤
      16*(𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
        (r ((U N p).map σ.1.toEmbedding) ((V N q).map σ.2.toEmbedding)-r (U N p) (V N q))^2) := by
    simpa only [ht] using (show _ ≤ 16*(𝔼 p : Equiv.Perm (Fin b.m),
      𝔼 q : Equiv.Perm (Fin b.N), (A N N p q)^2) from hMax)
  refine (expect_le_expect (fun o _ => hPt o)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp only [← mul_expect,expect_add_distrib,expect_const univ_nonempty]
  simp only [U,V,hIEnd,hOEnd] at hT
  linarith only [hT]

end WindowRanks
