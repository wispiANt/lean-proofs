module

public import Dow.PeriodFourier
public import Dow.Arc

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow

private lemma bernoulli_four (u : ℝ) (n : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {B : ℝ} (hB : B ≤ (1 + n * (1-u))^4) :
    B * u^(n*4) ≤ 1 := by
  have h := one_add_mul_le_pow (show -2 ≤ 1-u by linarith) n
  have h' := hB.trans (pow_le_pow_left₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) h 4)
  apply le_trans (mul_le_mul_of_nonneg_right h' (pow_nonneg hu _))
  rw [← pow_mul, ← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) hu) (by nlinarith)

private lemma large_power (K : ℕ) (hk : 10^6 ≤ K) :
    let u := 1 - 8 / ((2000*K : ℕ) : ℝ)^2 / ((K^2 : ℕ) : ℝ)
    0 ≤ u ∧ (K : ℝ)^10 * u^(K^8*4) ≤ 1 := by
  push_cast
  have hk' : (10:ℝ)^6 ≤ K := by exact_mod_cast hk
  have kp : 0 < (K:ℝ) := by linarith
  let u := 1 - 8 / (2000*(K:ℝ))^2 / (K:ℝ)^2
  have hu : 0 ≤ u := by
    unfold u
    field_simp
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ K by linarith) (n := 4)]
  refine ⟨hu, bernoulli_four u (K^8) hu (sub_le_self _ (by positivity)) ?_⟩
  have h1 : (K:ℝ)^3 ≤ 1 + ((K^8:ℕ):ℝ)*(1-u) := by
    unfold u
    rw [sub_sub_cancel]
    push_cast
    field_simp
    linarith [show 0 ≤ (K:ℝ)^3 by positivity, mul_le_mul_of_nonneg_right hk' (show 0 ≤ (K:ℝ)^3 by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h1 4)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

private lemma moment_test (N v w u B : ℝ) (hv : 1 ≤ v) (hu : 0 ≤ u)
    (hw : 4*w ≤ B) (hn : B ≤ N) (hp : 0 < N) (ht : B*u ≤ 1) :
    w * (v + u * N) < N * v := by
  nlinarith [mul_le_mul_of_nonneg_right (hw.trans hn) (show 0 ≤ v by linarith),
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hw hu).trans ht) hp.le,
    mul_le_mul_of_nonneg_left hv hp.le]
variable {p : ℕ} [Fact p.Prime]

private lemma high_concentrated (K : ℕ) (hK : 0 < K) {k b : ZMod p} (hk : k ≠ 0) {W : Finset (ZMod p)}
    (h : ∀ a ∈ W, 2000*K * cycDist ((a-b)*k) < p) :
    ∃ (x t : ZMod p) (l : ℕ), W ⊆ arc x t (l+1) ∧ 1000*K*l ≤ p ∧ t ≠ 0 := by
  let m := p / (2000*K)
  refine ⟨b - (m:ZMod p)*k⁻¹, k⁻¹, 2*m, ?_, by rw [show 1000*K*(2*m) = 2000*K*m by ring]; exact Nat.mul_div_le _ _, inv_ne_zero hk⟩
  intro a ha
  rw [mem_arc]
  let y := (a-b)*k
  have ht : min y.val (-y).val ≤ m := by
    have hs := h a ha
    change 2000*K * min y.val (-y).val < p at hs
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2000*K)).mpr (by rw [mul_comm]; exact hs.le)
  rcases min_le_iff.mp ht with h₁ | h₂
  · refine ⟨m+y.val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_mul]
    unfold y
    rw [mul_inv_cancel_right₀ hk]
    abel
  · refine ⟨m-(-y).val, by omega, ?_⟩
    rw [Nat.cast_sub h₂, ZMod.natCast_zmod_val, sub_neg_eq_add, add_mul]
    unfold y
    rw [mul_inv_cancel_right₀ hk]
    abel

theorem high_short_arc (X V : Finset (ZMod p)) (K : ℕ) (hk : 10^6 ≤ K)
    (hlo : K^10 ≤ #X) (hhi : K^10 + #X ≤ p) (hv : 2 ≤ #V)
    (h : ∀ i ∈ V, ∀ j ∈ V, loss X (i-j) ≤ K) :
    ∃ (x t : ZMod p) (l : ℕ), V ⊆ arc x t (l+1) ∧ 1000*K*l ≤ p ∧ t ≠ 0 := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #V by omega)
  let j := K^8 * 4
  have hkp : 0 < K := by omega
  have hbound : 4 * (1 + 8 * ((j+1)*K)) ≤ K^10 := by
    have h1 := Nat.mul_le_mul_right (K^9) hk
    have h2 : K ≤ K^9 := Nat.le_self_pow (by decide) _
    unfold j
    linarith
  have hsmall : 4 * ((j+1)*K) ≤ K^10 := by omega
  have hb := card_iterated X V y (j := j+1) (w := K)
    (fun i hi => h i hi y hy) (by positivity) (by omega) (by omega)
  have hw : 4 * #((j+1) • V) ≤ K^10 := by omega
  let u := 1 - 8 / ((2000*K : ℕ) : ℝ)^2 / ((K^2 : ℕ) : ℝ)
  obtain ⟨hu,ht⟩ := large_power K hk
  obtain ⟨k,hk',hspec⟩ := exists_large_spectrum V ⟨y,hy⟩ j u hu
    (moment_test _ _ _ _ ((K:ℝ)^10) (by exact_mod_cast (show 1 ≤ #V by omega))
      (pow_nonneg hu _) (by exact_mod_cast hw)
      (by exact_mod_cast (show K^10 ≤ p by omega))
      (by exact_mod_cast (Fact.out : p.Prime).pos) ht)
  obtain ⟨b,_,W,hW,hc,hs⟩ := spectrum_concentration V k (2000*K) (K^2)
    (by positivity) (by positivity) hspec
  have hK := Nat.le_mul_of_pos_left K (show 0 < j+1 by omega)
  have hcard := card_iterated X V y (j := 1) (w := K)
    (fun i hi => h i hi y hy) (by positivity) (by omega) (by omega)
  simp only [one_smul, one_mul] at hcard
  have hV : #V ≤ K^2 := by nlinarith
  have he : W = V := by
    apply eq_of_subset_of_card_le hW
    by_contra! hlt
    have hh := Nat.mul_le_mul_left (K^2) (show #W + 1 ≤ #V by omega)
    rw [Nat.sub_mul, one_mul] at hc
    rw [mul_add, mul_one] at hh
    omega
  rw [he] at hs
  exact high_concentrated K hkp hk' hs
end Dow
