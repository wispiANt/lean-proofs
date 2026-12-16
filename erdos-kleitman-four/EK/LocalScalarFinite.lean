module

public import EK.LocalScalar
public import EK.Structure

@[expose] public section


open Finset EMC EMC.Cert
noncomputable section
namespace EK.LocalSpec

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

theorem finite_data (hk : 4 ≤ k) (hz : k ≤ 63) :
    b k < 1 ∧ top k < 1/2 ∧ 40*ωmax k < 9 ∧ ceilingD k < 2/3 ∧
    ceilingU k < 2/9 ∧ 13/15 < wmin k/p k ∧ top k*(1-top k)/p k < 11/10 := by
  have h := EK.Structure.certificate k hk hz
  dsimp only at h
  have e : ((k:ℝ)-1)*(k-2)/(2*k*(2*k-1)) = t k := by
    unfold t d
    rw [div_mul_eq_mul_div, div_div]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,e] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,h₇⟩
  have e' : wmin k = p₁ k*(1-p₁ k) - (1+ρ k-gap k)/gap k*
      ((C k-ρ k-(1-2*p₁ k)*gap k)/(2*(1+ρ k-gap k)))^2 := by
    obtain ⟨_,_,_,h₀,h₀'⟩ := rho_bounds (by omega : 3 ≤ k)
    have hp := sub_pos.mpr h₀'
    unfold wmin
    field_simp
    ring
  rw [e']
  exact h₆

theorem finite_case (hk : 4 ≤ k) (hz : k ≤ 63) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    (hfail : J k G < C k * (z k G - p₁ k)) :
    (∀ i, |coeff k G i| < 1/3) ∧ 13/15 < ∑ i, coeff k G i ^ 2 ∧
    (∑ i, coeff k G i ^ 2) < 11/10 ∧ ω k G < ωmax k ∧ 40*ωmax k < 9 := by
  have hk' : 3 ≤ k := by omega
  have h := failure hk' hn hg hfail
  obtain ⟨hb,ht,hw,hd,hu,hl,hr⟩ := finite_data hk hz
  have hp := (p_bounds (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).2.2.2
  have hn' : 2 < N k := by
    unfold N
    have h₄ : (4:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hvar : z k G*(1-z k G) ≤ top k*(1-top k) := by
    have h₁ : z k G < top k := by unfold top; linarith only [h.small]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1-top k-z k G by linarith)]
  refine ⟨fine hk' hn hg h hb hd ?_, ?_, ?_, h.upper,hw⟩
  · intro i
    refine lt_of_le_of_lt ?_ hu
    rw [ceilingU,le_div_iff₀ (mul_pos (by linarith) hp),mul_comm]
    exact (S_rewrite hk' hn hg i).trans
      (add_le_add (mul_le_mul_of_nonneg_left h.upper.le (by linarith)) hvar)
  · rw [lt_div_iff₀ hp] at hl
    rw [← mul_lt_mul_iff_right₀ hp, ← sum_sq hn hk',mul_comm]
    exact hl.trans h.lower
  · refine lt_of_le_of_lt ?_ hr
    rw [le_div_iff₀ hp, mul_comm, ← sum_sq hn hk']
    have h₀ : 0 ≤ ω k G := Spec.nonneg _ _
    linarith only [hvar,h₀,variance hk' hn hg]

end EK.LocalSpec
