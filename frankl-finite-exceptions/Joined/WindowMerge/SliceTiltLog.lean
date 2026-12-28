module

public import Joined.PermutationExchange
public import Joined.WindowMerge.PoolUniform
public import Joined.WindowMerge.SlotTilt
public import Joined.WindowMerge.TiltLogMGF

@[expose] public section

open Finset WindowCompare
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem slice_tilt_log_bound {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (k : ℕ) (hk : k < Fintype.card α) (hN : 1 < Fintype.card α)
    (hz : ∑ i, v i = 0) (τ θ : ℝ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hθ : 4*|θ| *τ ≤ 1) :
    let N : ℝ := Fintype.card α
    let σ := (k:ℝ)*(N-k)*(∑ i, v i^2)/(N*(N-1))
    |Real.log (𝔼 S ∈ (Finset.univ : Finset α).powersetCard k,
      Real.exp (θ*(∑ i ∈ S, v i)))-σ*θ^2/2| ≤ 14*σ*|θ|^3*τ := by
  intro N σ
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr (show k ≤ (Finset.univ : Finset α).card by simpa using hk.le)
  have hs := (mem_powersetCard.mp hS).2
  let a (i : α) : ℝ := if i ∈ S then 1 else 0
  let V := permutationScore a v
  let w := (Fintype.card (Equiv.Perm α):ℝ)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hW : ∑ _p : Equiv.Perm α, w = 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,w]
    exact mul_inv_cancel₀ (by positivity)
  have hV (p : Equiv.Perm α) : V p = ∑ i ∈ S, v (p i) := by
    simp [V,permutationScore,a]
  have hmgf : (𝔼 U ∈ (Finset.univ : Finset α).powersetCard k,
      Real.exp (θ*(∑ i ∈ U, v i))) = finiteTiltMGF (fun _ => w) V θ := by
    have hu := ordered_image_uniform S (fun U => Real.exp (θ*(∑ i ∈ U,v i)))
    rw [hs] at hu
    rw [expect_eq_sum_div_card,← hu,div_eq_inv_mul,finiteTiltMGF,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_image p.injective.injOn,hV]
  have hn : 1 < N := by unfold N; exact_mod_cast hN
  have hnk : (k:ℝ) < N := by unfold N; exact_mod_cast hk
  have hσ : 0 ≤ σ := by
    unfold σ
    have hn' : 0 < N := by linarith
    have hl := sub_pos.mpr hnk
    have hn₁ := sub_pos.mpr hn
    positivity
  rw [hmgf]
  refine (finite_tilt_log_quadratic _ V (fun _ => hw.le) hW σ θ (14*σ*θ^2*τ) ?_).trans_eq
    (by rw [pow_succ (|θ|) 2,sq_abs]; ring)
  intro t ht
  have htθ : |t| ≤ |θ| := by
    rcases Set.mem_uIcc.mp ht with h|h
    · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]; exact h.2
    · rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
  have ht' : 4*|t| *τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right htθ hτ]
  have ha (i j : α) : |a i-a j| ≤ 1 := by unfold a; split_ifs <;> norm_num
  let W (p : Equiv.Perm α) := w*Real.exp (t*V p)
  let Z := ∑ p, W p
  let A := Z*(∑ i,v i^2)/(N-1)
  let X (i j : α) := ∑ p : Equiv.Perm α, W p*(v (p i)-v (p j))
  let Y := ∑ p, W p*V p
  have hZ : 0 < Z := sum_pos (fun p _ => by unfold W; positivity) univ_nonempty
  have hc : (Sᶜ.card:ℝ) = N-k := by
    rw [card_compl,hs,Nat.cast_sub hk.le]
  have hx : (∑ i ∈ S, ∑ j ∈ Sᶜ, X i j) = N*Y := by
    unfold X
    simp_rw [show ∀ i, (∑ j ∈ Sᶜ, ∑ p : Equiv.Perm α, W p*(v (p i)-v (p j))) =
      ∑ p : Equiv.Perm α, ∑ j ∈ Sᶜ, W p*(v (p i)-v (p j)) from fun _ => sum_comm]
    unfold Y
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro p _
    have hz' : (∑ i ∈ S,v (p i))+(∑ i ∈ Sᶜ,v (p i)) = 0 :=
      (sum_add_sum_compl S (fun i => v (p i))).trans ((Equiv.sum_comp p v).trans hz)
    simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,hs,hV]
    rw [eq_neg_of_add_eq_zero_right hz']
    ring
  have hb : |∑ i ∈ S, ∑ j ∈ Sᶜ, (X i j-t*A)| ≤ ∑ _i ∈ S, ∑ _j ∈ Sᶜ, 14*t^2*τ*A := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
    exact slot_tilt_mean a v τ t w hv ha hτ ht' hw.le hz hN i j (by simp [a,hi,mem_compl.mp hj])
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,hs,hx] at hb
  have hn' : 0 < N := by linarith
  have hc' : (k:ℝ)*((N-k)*A) = N*Z*σ := by
    unfold A σ
    field_simp
  have hc'' : N*Y-k*((N-k)*(t*A)) = N*Z*(Y/Z-σ*t) := by
    rw [show (k:ℝ)*((N-k)*(t*A)) = k*((N-k)*A)*t by ring,hc']
    field_simp
  rw [hc'',abs_mul,abs_of_pos (mul_pos hn' hZ)] at hb
  change |Y/Z-σ*t| ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hn' hZ)
  refine hb.trans ?_
  rw [show (k:ℝ)*((N-k)*(14*t^2*τ*A)) = 14*t^2*τ*(k*((N-k)*A)) by ring,hc']
  have ht₂ := pow_le_pow_left₀ (abs_nonneg _) htθ 2
  rw [sq_abs,sq_abs] at ht₂
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht₂ (by norm_num : (0:ℝ) ≤ 14)) hτ)
    (by positivity : 0 ≤ N*Z*σ)).trans_eq (by ring)
end
end WindowMerge
