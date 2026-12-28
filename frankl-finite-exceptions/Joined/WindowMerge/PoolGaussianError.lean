module

public import Joined.WindowMerge.FixedPoolMoment
public import Joined.WindowMerge.SliceTiltLog

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge

noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem fixed_pool_gaussian_error {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (c : ℝ) (n : ℕ) (hn : n ≤ K)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/64) (hclip : ∀ i j, |c*(v i-v j)| ≤ u)
    (hk : K+Fintype.card I < Fintype.card α)
    (hn₂ : n ≤ Fintype.card α-(K+Fintype.card I))
    (τ t θ : ℝ) (q : ℕ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hz : ∑ i, v i = 0) (hN : 1 < Fintype.card α) (hθ : 8*|θ| *τ ≤ 1) :
    let P := PoolPositions K I O ≃ α
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ Finset.range n, (1+c*poolSlot v j p)
    let mass (S : Finset α) := ∑ p : P, if referencePool p = S then w else 0
    let num (S : Finset α) := ∑ p : P, if referencePool p = S then w*f p else 0
    let k := K+Fintype.card I
    let l := Fintype.card α-k
    let m₀ := (n:ℝ)/k+(n:ℝ)/l
    let N : ℝ := Fintype.card α
    let σ := (k:ℝ)*(N-k)*(∑ i, v i^2)/(N*(N-1))
    let offset := σ*θ^2/2
    let b := 14*σ*|θ|^3*τ
    let c₂ := σ*θ^2+8*b
    let G := t*(1+c₂)+b
    let B (S : Finset α) := θ*(∑ i ∈ S, v i)-offset
    let T := (Finset.univ : Finset α).powersetCard k
    let L := 52*u*|c| *m₀+|c*m₀-θ|
    4*L*τ ≤ t →
    4*L^2*k*((∑ i, (v i)^2)/l) ≤ t^2 →
    (q:ℝ)*G ≤ 1 →
    (𝔼 S ∈ T, |num S/mass S/Real.exp (B S)-1|^q) ≤
      2*(q.factorial:ℝ)*G^q*Real.exp 7 := by
  intro P w f mass num k l m₀ N σ offset b c₂ G B T L hL hd hq
  have hn₀ : 1 < N := by unfold N; exact_mod_cast hN
  have hnk : (k:ℝ) < N := by unfold N k; exact_mod_cast hk
  have hσ : 0 ≤ σ := by
    have h₁ := sub_pos.mpr hn₀
    have h₂ := sub_pos.mpr hnk
    have h₃ : 0 < N := by linarith
    unfold σ
    positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c₂ := by unfold c₂; positivity
  have hg : t ≤ G := by unfold G; nlinarith
  have hg' := ht.trans_le hg
  let R := G⁻¹+q
  have hr : (q:ℝ) < R := by unfold R; simpa using inv_pos.mpr hg'
  have hr' : R ≤ 2/G := by
    rw [le_div_iff₀ hg']
    unfold R
    rw [add_mul,inv_mul_cancel₀ hg'.ne']
    linarith
  have hr₂ := hr'.trans (div_le_div_of_nonneg_left (by norm_num) ht hg)
  have hr₀ : 0 < R := (show (0:ℝ) ≤ q by positivity).trans_lt hr
  let M (x : ℝ) := 𝔼 S ∈ T, Real.exp (x*(∑ i ∈ S,v i))
  have hm (x : ℝ) : 0 < M x := by
    have hT : T.Nonempty := powersetCard_nonempty.mpr (by simpa [k] using hk.le)
    unfold M
    rw [expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun _ _ => Real.exp_pos _) hT) (by exact_mod_cast card_pos.mpr hT)
  have hp (x : ℝ) : (𝔼 S ∈ T, Real.exp (x*B S)) =
      Real.exp (Real.log (M (x*θ))-x*offset) := by
    rw [Real.exp_sub,Real.exp_log (hm _),div_eq_mul_inv]; unfold M; rw [expect_mul]
    apply expect_congr rfl
    intro S _
    rw [← div_eq_mul_inv,← Real.exp_sub]
    unfold B
    ring_nf
  have hp₁ : (𝔼 S ∈ T, Real.exp (B S)) = Real.exp (Real.log (M θ)-offset) := by
    simpa only [one_mul] using hp 1
  have h₁ : |Real.log (M θ)-offset| ≤ b :=
    slice_tilt_log_bound v k hk hN hz τ θ hτ hv (by nlinarith [mul_nonneg (abs_nonneg θ) hτ])
  have h₂ := slice_tilt_log_bound v k hk hN hz τ (2*θ) hτ hv
    (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  change |Real.log (M (2*θ))-σ*(2*θ)^2/2| ≤ 14*σ*|2*θ|^3*τ at h₂
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  have hsecond : (𝔼 S ∈ T, Real.exp (2*B S)) ≤ Real.exp c₂ := by
    rw [hp,Real.exp_le_exp]
    unfold c₂ offset b
    linarith only [(abs_le.mp h₂).2]
  let d := (2/t)^2*L^2*k*((∑ i,(v i)^2)/l)
  have hd' : d ≤ 1 := by
    unfold d
    rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    norm_num
    exact hd
  have hclip' : (2/t)*(2*L*τ) ≤ 1 := by field_simp; linarith only [hL]
  have H := fixed_pool_relative_moment (I := I) (O := O) v c n hn u hu hu' hclip hk hn₂
    τ t R b c₂ θ offset q hτ hv ht ht' hr hr₂ hclip'
    (by rw [hp₁,Real.exp_le_exp]; exact (abs_le.mp h₁).1)
    (by rw [hp₁,Real.exp_le_exp]; exact (abs_le.mp h₁).2) hsecond
  let E := 2*b+((1-t)*b+t/2*(c₂+d))
  have he : E ≤ 3*G := by
    unfold E G
    nlinarith only [ht, mul_le_mul_of_nonneg_left hd' ht.le,mul_nonneg ht.le hb,mul_nonneg ht.le hc]
  have hfinal : d+R*E ≤ 7 := by
    nlinarith only [hd', mul_le_mul_of_nonneg_left he hr₀.le,(le_div_iff₀ hg').mp hr']
  refine H.trans ?_
  rw [show R-q = G⁻¹ by unfold R; ring,inv_inv]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfinal) (by positivity)
end
end WindowMerge
