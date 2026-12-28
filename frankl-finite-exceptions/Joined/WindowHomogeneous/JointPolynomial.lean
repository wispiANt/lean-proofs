module

public import Joined.WindowHomogeneous.JointGaussian
public import Joined.WindowMerge.RelativePolynomial

@[expose] public section

open Finset
namespace WindowMerge
noncomputable section

set_option maxHeartbeats 600000 in
theorem reset_pool_polynomial_joint {M K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (l s a d τ B : ℝ) (q : ℕ) (hq : 0 < q) (hl : 0 < l)
    (hM : 1 < M) (hd : 0 < d) (hK : ⌊l+l⌋₊ ≤ K)
    (hk₀ : 0 < K+Fintype.card I) (hk : K+Fintype.card I < M)
    (hj : ⌊l+l⌋₊ ≤ M-(K+Fintype.card I))
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hz : ∑ i, v i = 0) (hnorm : d*(∑ i, (v i)^2) = (M:ℝ)-1)
    (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hr : 5*((K+Fintype.card I:ℕ):ℝ) ≤ 3*M)
    (hB : 3 ≤ B) (haB : a ≤ B) (hs : |s| ≤ B)
    (hqB : (q:ℝ) ≤ B) (hpB : (2:ℝ)^(2*q) ≤ B)
    (ha₁ : 1 ≤ a) (hlB : d ≤ B*l) (hla : l ≤ a*d)
    (hsmall : 100000000*B^20*τ ≤ 1) :
    let k := K+Fintype.card I
    let σ := (k:ℝ)*(M-k)/(M*d)
    let c := -s*d/l
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (n : Fin (⌊l+l⌋₊+1)) (p : P) :=
      ∏ i ∈ Finset.range n.val, (1+c*poolSlot v i p)
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (n : Fin (⌊l+l⌋₊+1)) (U : Finset (Fin M)) :=
      ∑ p : P, if referencePool p = U then w*f n p else 0
    let proxy (U : Finset (Fin M)) := Real.exp (-(s*(∑ i ∈ U, v i)+s^2/2)/σ)
    (∑ n, resetCountMass l n*∑ U, mass U*|num n U/mass U/proxy U-1|^q) ≤
      8*(q.factorial:ℝ)*Real.exp (7+4*(q:ℝ)^2)*(880000*B^14*τ)^q := by
  intro k σ c P w f mass num proxy
  let j := M-k
  let V := ∑ i, v i^2
  let ε := 2*B*τ
  let θ := -s/σ
  let b := 14*σ*|θ|^3*τ
  let c₂ := σ*θ^2+8*b
  let A := (1+4*τ+2*Real.sqrt (k*(V/j)))*(208*c^2+|θ|+1)
  let H := A*(1+c₂)+14*σ*|θ|^3
  have hM₂ : 2 ≤ (M:ℝ) := by exact_mod_cast hM
  have hM₀ : 0 < (M:ℝ) := by linarith only [hM₂]
  have ha₀ : 0 < a := by linarith only [ha₁]
  have hB₀ : 0 < B := by linarith only [hB]
  have hk' : 0 < (k:ℝ) := by unfold k; exact_mod_cast hk₀
  have hkm : (k:ℝ) < M := by unfold k; exact_mod_cast hk
  have hkj := sub_pos.mpr hkm
  have hj' : (j:ℝ) = M-k := Nat.cast_sub hk.le
  have hj₀ : 0 < (j:ℝ) := by rwa [hj']
  have hσ : 0 < σ := by unfold σ; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  change d*V = (M:ℝ)-1 at hnorm
  change (k:ℝ) = a*d at ha
  change 5*(k:ℝ) ≤ 3*M at hr
  have hσeq : σ = a*(M-k)/M := by unfold σ; rw [ha]; field_simp
  have hσa : σ ≤ a := by
    rw [hσeq,div_le_iff₀ hM₀]
    gcongr
    exact sub_le_self _ hk'.le
  have hσ' : 1/σ ≤ B := by
    rw [div_le_iff₀ hσ]
    have he : 1 ≤ 3*σ := by
      rw [hσeq,← mul_div_assoc,le_div_iff₀ hM₀]
      linarith only [hr,hM₀,le_mul_of_one_le_left hkj.le ha₁]
    exact he.trans (mul_le_mul_of_nonneg_right hB hσ.le)
  have hX : k*(V/j) ≤ 3*a := by
    rw [← mul_div_assoc,div_le_iff₀ hj₀,hj',ha,mul_assoc a d V,hnorm]
    rw [ha] at hr
    linarith only [mul_le_mul_of_nonneg_left hr ha₀.le,mul_pos ha₀ hM₀,ha₀]
  have hY : l*(V/M) ≤ a := by
    rw [← mul_div_assoc,div_le_iff₀ hM₀]
    refine (mul_le_mul_of_nonneg_right hla hV).trans ?_
    rw [mul_assoc,hnorm]
    linarith only [ha₀]
  have hθ : |θ| ≤ B^2 := by
    unfold θ
    rw [abs_div,abs_neg,abs_of_pos hσ,div_eq_mul_one_div,pow_two]
    exact mul_le_mul hs hσ' (by positivity) hB₀.le
  have hc : |c| ≤ B^2 := by
    unfold c
    rw [abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos hl,mul_div_assoc,pow_two]
    exact mul_le_mul hs ((div_le_iff₀ hl).mpr hlB) (by positivity) hB₀.le
  have hτd : 1/2 ≤ d*τ^2 := by
    have he : V ≤ (M:ℝ)*τ^2 := by
      have hv' (i : Fin M) : v i^2 ≤ τ^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      simpa only [V,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => hv' i)
    apply le_of_mul_le_mul_left _ hM₀
    linarith only [hnorm,hM₂,mul_le_mul_of_nonneg_left he hd.le]
  have hτε : τ ≤ ε := by unfold ε; nlinarith only [hτ,hB]
  have hscale : 1 ≤ l*ε^2 := by
    unfold ε
    have h₁ := mul_le_mul_of_nonneg_right hlB (sq_nonneg τ)
    have h₂ := mul_le_mul_of_nonneg_left (hτd.trans h₁) hB₀.le
    linarith only [h₂,hB]
  have hε : 0 < ε := by
    rcases (hτ.trans hτε).eq_or_lt with h|h
    · rw [← h] at hscale; norm_num at hscale
    exact h
  obtain ⟨hu,hθ',hp,he,hlε,hD,hsmall',hbound⟩ := relative_error_polynomial B a σ τ θ c
    (k*(V/j)) (l*(V/M)) s q (by linarith only [hB]) haB ha₀.le hσ hσa hσ' hτ hθ hc hX hY
    (by positivity) hs hqB hpB hsmall
  have hclip : 12*q ≤ l*ε := by
    apply le_of_mul_le_mul_right _ hε
    exact hlε.trans (hscale.trans_eq (by ring))
  have hpow (i : Fin M) : 2*(2^(2*q)-1)*c^2*(v i)^2 ≤ 1 := by
    have h₀ : 0 ≤ (2:ℝ)^(2*q)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine le_trans ?_ hp
    rw [← sq_abs (v i)]
    gcongr
    exact hv i
  have heq : 2*(q:ℝ)*s/σ = -(2*q*θ) := by unfold θ; ring
  have hvθ (i : Fin M) : |(2*(q:ℝ)*s/σ)*v i| ≤ 1 := by
    rw [heq,abs_mul,abs_neg,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*q)]
    exact (mul_le_mul_of_nonneg_left (hv i) (by positivity)).trans he
  have hD' : 2*H*ε*max (16*(2^(2*q)-1)*l*c^2*(V/M)) ((q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2) ≤ 1 := by
    rw [heq,neg_sq,show 16*((2:ℝ)^(2*q)-1)*l*c^2*(V/M) = 16*(2^(2*q)-1)*c^2*(l*(V/M)) by ring]
    exact hD
  have h := reset_pool_gaussian_joint (K := K) (I := I) (O := O) v l s a d τ ε q hq hl
    hM hd hK hk₀ hk hj ha hz hnorm hτ hv hε hτε hscale hclip hu hθ' hpow hvθ hD' hsmall'
  refine h.trans ?_
  have hH : 0 ≤ H := by unfold H A c₂ b; positivity
  have hbase : 2*q*H*ε ≤ 880000*B^14*τ := hbound
  have hh := pow_le_pow_left₀ (by positivity) hbase q
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2*(q.factorial:ℝ)*Real.exp 7))
    (by positivity : 0 ≤ 4*Real.exp (4*(q:ℝ)^2))).trans_eq (by ring)
end
end WindowMerge
