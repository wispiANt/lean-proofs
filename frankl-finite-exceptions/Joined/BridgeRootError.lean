module

public import Joined.BridgeExactCoupling
public import Joined.BridgePathDecompose

@[expose] public section

/-! Identify the error on the root of the recursion with the exact
bridge error used in the public coupling statement. -/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

def edgeDist (n j : ℕ) := min j (n-j)

def bridgeError {n : ℕ} (a : ℝ) (X : Finset (Fin n)) (g : Vec n) (j : ℕ) : ℝ :=
  (countPrefix X j : ℝ) - a*j -
    Real.sqrt (a*(1-a)) * (∑ i : Fin n, (prefixVec n j).ofLp i * g.ofLp i)

theorem bridgeError_eq_inner {n : ℕ} (a : ℝ) (X : Finset (Fin n)) (g : Vec n) (j : ℕ) :
    bridgeError a X g j =
      (countPrefix X j : ℝ)-a*j-Real.sqrt (a*(1-a))*inner ℝ (prefixVec n j) g := by
  unfold bridgeError
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply',conj_trivial]

private theorem root_countPrefix {n k j : ℕ} (hn : 1 ≤ n) (g : Vec n) :
    countPrefix (cset n hn k g) j =
      cnt n 0 k j (ext0 ((giso n hn).symm g).ofLp) := by
  unfold countPrefix cnt
  rw [← card_map Fin.valEmbedding]
  have he : ((cset n hn k g).filter fun i : Fin n => i.val < j).map Fin.valEmbedding =
      (((cset n hn k g).map Fin.valEmbedding).filter fun i : ℕ => i < j) := by
    ext i
    simp only [mem_map,mem_filter,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x,⟨hx,hj⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hj⟩
    · rintro ⟨⟨x,hx,rfl⟩,hj⟩
      exact ⟨x,⟨hx,hj⟩,rfl⟩
  rw [he,cset_map]
  simp

private theorem root_prefix_inner {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (x : Vec n) :
    inner ℝ (prefixVec n j) (giso n hn x) =
      gsum n 0 (Real.sqrt n*ext0 x.ofLp 0) j (ext0 x.ofLp) -
        j*((Real.sqrt n*ext0 x.ofLp 0)/n) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply',conj_trivial,giso_apply]
  change (∑ i : Fin n, (((if i.val < j then 1 else 0) : ℝ) - j/n)*nvec x.ofLp i) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (((if i < j then 1 else 0) : ℝ) - (j:ℝ)/n)*nvec x.ofLp i) n]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← mul_sum,← sum_filter]
  rw [show ((range n).filter (fun i => i < j)) = range j by
    ext i
    simp only [mem_filter,mem_range]
    omega]
  rw [nvec_sum,nvec_sum,gsum_full n 0 _ _ hn]
  ring

/-- The recursive transport preserves precisely the coefficient and the
centering convention of the public prefix error. -/
theorem bridge_root_error_identity {n k j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (x : Vec n) :
    let g := giso n hn x
    let w := ext0 x.ofLp
    let a := (k : ℝ)/n
    bridgeError a (cset n hn k g) g j =
      bridgeLocalDeviation (Real.sqrt (a*(1-a))) n 0 k j (Real.sqrt n*w 0) w := by
  intro g w a
  rw [bridgeError_eq_inner]
  unfold bridgeLocalDeviation
  rw [root_countPrefix hn]
  rw [show ext0 ((giso n hn).symm g).ofLp = w by dsimp [g,w]; rw [LinearIsometryEquiv.symm_apply_apply]]
  rw [root_prefix_inner hn hj]
  ring

end Diffuse
