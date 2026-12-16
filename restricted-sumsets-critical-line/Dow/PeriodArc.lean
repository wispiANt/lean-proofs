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

variable {p : ℕ} [Fact p.Prime]

theorem concentrated_arc {k b : ZMod p} (hk : k ≠ 0) {W : Finset (ZMod p)}
    (h : ∀ a ∈ W, 2000 * cycDist ((a-b)*k) < p) :
    ∃ (x t : ZMod p) (l : ℕ), W ⊆ arc x t (l+1) ∧ 1000*l ≤ p ∧ t ≠ 0 := by
  let m := p / 2000
  refine ⟨b - (m:ZMod p)*k⁻¹, k⁻¹, 2*m, ?_, by unfold m; omega, inv_ne_zero hk⟩
  intro a ha
  rw [mem_arc]
  let y := (a-b)*k
  have ht : min y.val (-y).val ≤ m := by
    have hs := h a ha
    change 2000 * min y.val (-y).val < p at hs
    unfold m
    omega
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

private lemma spectral_test (v N w u : ℝ) (hv : 0 < v) (hw : w ≤ 10^17*v)
    (hn : 10^25*v ≤ N) (hn' : 0 ≤ N) (hu : 0 ≤ u) (ht : 10^18*u ≤ 1) :
    w * (v + u*N) < N*v := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right ht (mul_nonneg hn' hv.le),
    mul_le_mul_of_nonneg_right hn hv.le, sq_pos_of_pos hv]

private lemma spectral_test_nat (V : Finset (ZMod p)) (hv : V.Nonempty)
    (j : ℕ) (u : ℝ) (hu : 0 ≤ u) (hw : ((j+1) • V).card ≤ 10^17 * V.card)
    (hp : 10^25*V.card ≤ p) (ht : 10^18*u^j ≤ 1) :
    ∃ k : ZMod p, k ≠ 0 ∧ u * (V.card : ℝ)^2 < ‖spectrumSum V k‖^2 := by
  obtain ⟨k,hk,hk'⟩ := exists_large_spectrum V hv j u hu
    (spectral_test V.card p ((j+1) • V).card (u^j) (by exact_mod_cast (card_pos.mpr hv))
      (by exact_mod_cast hw) (by exact_mod_cast hp)
      (by positivity) (pow_nonneg hu j) ht)
  exact ⟨k,hk,hk'⟩

theorem short_arc (H V : Finset (ZMod p)) (hv : 2 ≤ V.card)
    (hlo : 10^25*V.card ≤ H.card) (hhi : 10^25*V.card + H.card ≤ p)
    (h : ∀ x ∈ V, ∀ y ∈ V, 1000 * loss H (x-y) ≤ 1002 * (V.card-1)) :
    ∃ (W : Finset (ZMod p)) (x t : ZMod p) (l : ℕ), W ⊆ V ∧
      999*V.card < 1000*W.card ∧ W ⊆ arc x t (l+1) ∧ 1000*l ≤ p ∧ t ≠ 0 := by
  have hv' : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := hv'
  let j : ℕ := 1000000000000000*4
  let u : ℝ := 1 - 8 / (2000 : ℕ)^2 / (1000 : ℕ)
  have hu : 0 ≤ u := by unfold u; norm_num
  have ht : 10^18*u^j ≤ 1 := bernoulli_four u 1000000000000000 hu
    (by unfold u; norm_num) (by unfold u; norm_num)
  have hb := card_iterated H V y (j := j+1) (w := 2*V.card)
    (fun x hx => by specialize h x hx y hy; omega) (by unfold j; omega)
    (by unfold j; omega) (by unfold j; omega)
  have hw : ((j+1) • V).card ≤ 10^17 * V.card := by unfold j at *; omega
  obtain ⟨k,hk,hk'⟩ := spectral_test_nat V ⟨y,hy⟩ j u hu hw (by omega) ht
  obtain ⟨b,_,W,hW,hc,hs⟩ := spectrum_concentration V k 2000 1000 (by decide) (by decide) hk'
  obtain ⟨x,t,l,ha,hl,ht'⟩ := concentrated_arc hk hs
  exact ⟨W,x,t,l,hW,hc,ha,hl,ht'⟩

end Dow
