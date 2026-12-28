module

public import Joined.WindowMerge.PoolGaussianError
public import Joined.WindowMerge.RareCountDensity
public import Joined.WindowMerge.ResetRelative
public import Joined.WindowMerge.ResetScales

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

set_option maxHeartbeats 800000 in
theorem reset_pool_gaussian_error {M K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (l s a d τ ε : ℝ) (q : ℕ) (hq : 0 < q) (hl : 0 < l)
    (hM : 1 < M) (hd : 0 < d) (hK : ⌊l+l⌋₊ ≤ K)
    (hk₀ : 0 < K+Fintype.card I) (hk : K+Fintype.card I < M)
    (hj : ⌊l+l⌋₊ ≤ M-(K+Fintype.card I))
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hz : ∑ i, v i = 0) (hnorm : d*(∑ i, (v i)^2) = (M:ℝ)-1)
    (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hε : 0 < ε) (hτε : τ ≤ ε) (hscale : 1 ≤ l*ε^2) (hclip : 12*q ≤ l*ε) :
    let k := K+Fintype.card I
    let j := M-k
    let σ := (k:ℝ)*(M-k)/(M*d)
    let c := -s*d/l
    let θ := -s/σ
    let V := ∑ i, v i^2
    let b := 14*σ*|θ|^3*τ
    let c₂ := σ*θ^2+8*b
    let A := (1+4*τ+2*Real.sqrt (k*(V/j)))*(208*c^2+|θ|+1)
    let H := A*(1+c₂)+14*σ*|θ|^3
    let D := max (16*(2^(2*q)-1)*l*c^2*(V/M)) ((q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2)
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (n : Fin (⌊l+l⌋₊+1)) (p : P) :=
      ∏ i ∈ Finset.range n.val, (1+c*poolSlot v i p)
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (n : Fin (⌊l+l⌋₊+1)) (U : Finset (Fin M)) :=
      ∑ p : P, if referencePool p = U then w*f n p else 0
    let B (U : Finset (Fin M)) := Real.exp (-(s*(∑ i ∈ U, v i)+s^2/2)/σ)
    2*|c| *τ ≤ 1/64 → 8*|θ| *τ ≤ 1 →
    (∀ i, 2*(2^(2*q)-1)*c^2*(v i)^2 ≤ 1) →
    (∀ i, |(2*(q:ℝ)*s/σ)*v i| ≤ 1) →
    2*H*ε*D ≤ 1 → q*H*ε ≤ 1/2 →
    (∑ U, mass U*|((∑ n, resetCountMass l n*num n U)/mass U)/B U-1|^q) ≤
      (2*(q.factorial:ℝ)*Real.exp 7)*(2*q*H*ε)^q*(4*Real.exp (4*(q:ℝ)^2)) := by
  intro k j σ c θ V b c₂ A H D P w f mass num B hu hθ hpow hvθ hD hsmall
  let T := (Finset.univ : Finset (Fin M)).powersetCard k
  let R (n : Fin (⌊l+l⌋₊+1)) (U : Finset (Fin M)) := num n U/mass U/B U
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hM' : 1 < (M:ℝ) := by exact_mod_cast hM
  have hM₀ : 0 < (M:ℝ) := by linarith only [hM']
  have hk' : 0 < (k:ℝ) := by unfold k; exact_mod_cast hk₀
  have hkm : (k:ℝ) < M := by unfold k; exact_mod_cast hk
  have hkj := sub_pos.mpr hkm
  have hj' : (j:ℝ) = M-k := Nat.cast_sub hk.le
  have hj₀ : 0 < (j:ℝ) := by rwa [hj']
  have hσ : 0 < σ := by unfold σ; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  have hA : 0 < A := by unfold A; positivity
  have hH : 0 < H := by unfold H; positivity
  have hgap (i j : Fin M) : |c*(v i-v j)| ≤ 2*|c| *τ := by
    rw [abs_mul]
    have hv' : |v i-v j| ≤ 2*τ := by linarith only [abs_sub (v i) (v j),hv i,hv j]
    exact (mul_le_mul_of_nonneg_left hv' (abs_nonneg c)).trans_eq (by ring)
  have hm (U : Finset (Fin M)) : 0 ≤ mass U :=
    sum_nonneg fun p _ => by split <;> positivity
  have hmean (g : Finset (Fin M) → ℝ) : (∑ U, mass U*g U) = 𝔼 U ∈ T, g U := by
    have he := reference_pool_uniform (K := K) (I := I) (O := O) g
    change (∑ p : P, g (referencePool p)*1)/(Fintype.card P:ℝ) =
      (∑ U ∈ T, g U)/(T.card:ℝ) at he
    rw [expect_eq_sum_div_card,← he]
    unfold mass
    simp only [sum_mul,ite_mul,zero_mul,mul_one]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,w,mul_one,← mul_sum,div_eq_inv_mul]
  have hσeq : (k:ℝ)*(M-k)*V/(M*((M:ℝ)-1)) = σ := by
    have hv' : d*V = (M:ℝ)-1 := hnorm
    have hm₁ : (M:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hM')
    unfold σ
    field_simp
    linear_combination hv'
  have hθeq : c*(l/k+l/j) = θ := by
    unfold θ c σ
    rw [hj']
    field_simp
    ring
  have hB (U : Finset (Fin M)) : Real.exp (θ*(∑ i ∈ U,v i)-σ*θ^2/2) = B U := by
    unfold B θ
    congr 1
    field_simp
    ring
  let C := 2*(q.factorial:ℝ)*Real.exp 7
  have hC : 2 ≤ C := by
    have h₁ : 1 ≤ (q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have h₂ : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
    unfold C
    nlinarith only [h₁,h₂]
  have hnear (n : Fin (⌊l+l⌋₊+1)) (hx : q*H*(ε+|(n.val:ℝ)/l-1|) ≤ 1) :
      (∑ U, mass U*|R n U-1|^q) ≤ C*(H*(ε+|(n.val:ℝ)/l-1|))^q := by
    have hn := Nat.le_of_lt_succ n.isLt
    have hnk : n.val ≤ K := hn.trans hK
    have hnk' : (n.val:ℝ) ≤ k := by
      exact_mod_cast (show n.val ≤ k from hnk.trans (Nat.le_add_right _ _))
    have hnj : n.val ≤ j := hn.trans hj
    let x := ε+|(n.val:ℝ)/l-1|
    let t := A*x
    let G := t*(1+c₂)+b
    obtain ⟨ht,ht',hL,hvar,hqG,hG⟩ := reset_relative_scales k j l n.val V c θ σ τ ε q
      hk' hj₀ hl (by positivity) hnk' (by exact_mod_cast hnj) hV hσ.le hτ hε hτε hq' hθeq hx
    have h := fixed_pool_gaussian_error (I := I) (O := O) v c n.val hnk
      (2*|c| *τ) (by positivity) hu hgap (by simpa using hk) (by simpa [j,k] using hnj)
      τ t θ q hτ hv ht ht' hz (by simpa using hM) hθ
    dsimp only at h
    simp only [Fintype.card_fin,show K+Fintype.card I = k from rfl,
      show (∑ i,v i^2) = V from rfl,hσeq,hB] at h
    rw [hmean]
    have h' : (𝔼 U ∈ T, |R n U-1|^q) ≤ 2*(q.factorial:ℝ)*G^q*Real.exp 7 :=
      h hL hvar hqG
    refine h'.trans ?_
    have hg₀ : 0 ≤ G := by unfold G; positivity
    unfold C
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg₀ hG _) (by positivity)
  have hfar (n : Fin (⌊l+l⌋₊+1)) (hn : 0 < resetCountMass l n) :
      (∑ U, mass U*|R n U-1|^q) ≤ Real.exp D+1 := by
    have h := reset_pool_rare_density_error (K := K) (I := I) (O := O)
      (by omega : 0 < M) v l c s a d σ q hq hl.le hK {n} hd hk.le ha hz hnorm
      (fun i j => (hgap i j).trans (by linarith only [hu])) hpow hvθ
    let D₁ := 16*(2^(2*q)-1)*l*c^2*(V/M)
    let D₂ := (q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2
    have hd₁ := Real.exp_le_exp.mpr (show D₁ ≤ D from le_max_left _ _)
    have hd₂ := Real.exp_le_exp.mpr (show D₂ ≤ D from le_max_right _ _)
    have hd' : (Real.exp D₁+Real.exp D₂)/2+1 ≤ Real.exp D+1 := by linarith only [hd₁,hd₂]
    simp only [sum_singleton,abs_mul,abs_of_pos hn,mul_pow] at h
    apply le_of_mul_le_mul_left _ (pow_pos hn q)
    rw [mul_sum]
    simp_rw [mul_left_comm (resetCountMass l n ^ q) (mass _)]
    exact h.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have h := reset_relative_average mass hm l ε H D C q hq' hl hε hH hC hscale hclip hD R
    hnear hfar hsmall
  simp only [R,← mul_div_assoc,← sum_div] at h
  exact h
end
end WindowMerge
