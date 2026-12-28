module

public import Joined.Tree.PureTreeGeometry
public import Joined.Tree.RepartitionActualRecurrence

@[expose] public section

open Finset Window WindowRanks WindowSlices Last.Lev
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1300000 in
/-- The finite negative-rank recurrence for actual clipped orders.
The two degree-one terms are expressed in the original and
deleted rank densities. -/
theorem actual_clipped_rejection_recurrence {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D) (hK : v.K ≤ a.d)
    (hk : 0 < v.K) (hg : 0 < v.g) (hr : 1000 ≤ a.r)
    (hlo : a.r*v.K ≤ v.m) (hhi : v.m ≤ 2*a.r*v.K)
    (d J q L M k : ℕ) (hd : 0 < d) (hk₀ : 2 ≤ k) (hkM : k < M) (hMK : M ≤ v.K)
    (hLg : L ≤ v.g) (hLM : L ≤ M)
    (hroomI : 2*v.K+4*M ≤ v.m) (hroomO : 2*v.g+4*M ≤ v.N)
    (hposI : (d+3)*v.K ≤ v.m) (hposO : (d+3)*v.g ≤ v.N)
    (hrowsI : 2^d*v.K ≤ v.m) (hrowsO : 2^d*v.g ≤ v.N)
    (hkj : 2*k ≤ v.K) (hkl : 2*(v.g+k) ≤ v.N)
    (hs₁ : 8000*v.reject D (k-1) ≤ 1) (hs₂ : 8000*v.reject D (k/2-1) ≤ 1) :
    let A := clippedOrderData v hm D L M J q
    let b := 2^d
    let j := k/(8*b)
    let I := initialSegment a.n v.m
    let O := Iᶜ
    let R := I \ initialSegment a.n (a.r/500)
    let δ (z : ℕ) :=
      (𝔼 XY ∈ I.powersetCard (v.K-z) ×ˢ O.powersetCard (v.g+z), if XY.1∪XY.2 ∉ D then (1 : ℝ) else 0)-
      (𝔼 XY ∈ R.powersetCard (v.K-z) ×ˢ O.powersetCard (v.g+z), if XY.1∪XY.2 ∉ D then (1 : ℝ) else 0)
    let Q (z : ℕ) := 2*Real.sqrt 20*(8000*v.reject D (z-1))^(5/8 : ℝ)+Real.sqrt (2*δ z)
    let U := 𝔼 p : OrderPair v.m v.N, if (j : ℤ) < A.clippedCutoff 1 p then (1 : ℝ) else 0
    let E := ∑ i ∈ range d, Real.sqrt (2*(((i*v.K : ℕ) : ℝ)/(v.m-v.K-v.K : ℕ)*((v.K : ℝ)/(v.m-v.K-i*v.K : ℕ))+
      (((i*v.g : ℕ) : ℝ)/(v.N-v.g-v.g : ℕ))*((v.g : ℝ)/(v.N-v.g-i*v.g : ℕ))))
    v.reject D k ≤ 4*Q k*Q (k/2)+((2 : ℝ)^d)⁻¹*Real.sqrt (v.reject D k*v.reject D (k/2))+
      ((2 : ℝ)^d+(2 : ℝ)^(2*d))*(v.reject D j)^2+
      ((d : ℝ)*2^d)*privateDisagreementProbability A+(2 : ℝ)^d*U+(2 : ℝ)^d*E := by
  intro A b j I O R δ Q U E
  obtain ⟨B⟩ := binary_repartition_initial_nonempty v.m v.N v.K v.g d hrowsI hrowsO
  have hparts := pure_tree_label_parts v hm
  have hI : univ.map A.inside = I := hparts.1
  have hO : univ.map A.outside = O := hparts.2.1
  have hd' : Disjoint (univ.map A.inside) (univ.map A.outside) := by
    rw [hI,hO]
    exact disjoint_compl_right
  have hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y := hparts.2.2.2.2.2.1
  have hh := binary_repartition_rejection_recurrence A B hd hk hg hposI hposO hroomI hroomO hLM
    hparts.2.2.1 hparts.2.2.2.1 hd' hsep hshift k
  dsimp only at hh
  simp only [show A.K = v.K from rfl,show A.g = v.g from rfl] at hh
  let F (z : ℕ) := lowPositiveEnergy (univ : Row v.m) (univ : Row v.N) v.K v.g 1 (actualPrivateRejection A z)
  have hmarg (z : ℕ) (hz : z < M) :
      productMean (univ : Row v.m) (univ : Row v.N) v.K v.g (actualPrivateRejection A z) = v.reject D z :=
    actual_private_rejection_mean v hm hK D hD hshift M L J q z hMK hLg hroomI hroomO hLM hz
  have hj : j ≤ k := Nat.div_le_self ..
  rw [hmarg k hkM,hmarg (k/2) (by omega),hmarg j (hj.trans_lt hkM)] at hh
  have hQ₀ (z : ℕ) : 0 ≤ Q z := by
    dsimp only [Q]
    exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by unfold Split.reject; positivity) _))
      (Real.sqrt_nonneg _)
  have hQ (z : ℕ) (hz : 1 ≤ z) (hz' : z ≤ k) (hzs : 8000*v.reject D (z-1) ≤ 1) :
      Real.sqrt (F z) ≤ 2*Q z := by
    have hi := actual_private_rejection_energy v hm D hD hshift hK hg hr hlo hhi M L J q z hz
      (by omega) (by omega) hMK hLg (by omega) (by omega) (hz'.trans_lt hkM) hzs
    change F z ≤ 4*(Q z)^2 at hi
    rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hQ₀ z))]
    apply Real.sqrt_le_sqrt
    nlinarith only [hi]
  have hbound := mul_le_mul (hQ k (by omega) le_rfl hs₁) (hQ (k/2) (by omega) (Nat.div_le_self ..) hs₂)
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hQ₀ k))
  dsimp only [F] at hbound
  convert hh.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hbound le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl) using 1 <;> ring

end WindowTree
