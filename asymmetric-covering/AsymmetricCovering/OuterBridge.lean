module
public import AsymmetricCovering.OuterScale
public import AsymmetricCovering.PrefixLimit
public import AsymmetricCovering.SupportNumeric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AsymmetricCovering.Liu
open Filter

theorem binary_fields {R : ℕ} (hr : 2 ≤ R) {ε : ℝ} (he : 0 < ε)
    (ht : ∀ᶠ t : ℕ in atTop, ∃ (M : ℕ) (u b : ℝ), 0 < M ∧ 0 < u ∧ u ≤ 1 ∧
      ((t^R:ℕ):ℝ) + b ≤ meanBound M R ((t^R)^R) ∧
      (((t^R)^R:ℕ):ℝ) * Real.exp (M*u^2-u*b) < 1 ∧
      |(M:ℝ)^R / ((((t^R)^R:ℕ):ℝ) * ((t^R:ℕ):ℝ)) - R.factorial| ≤ ε) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Finset (Finset D)),
      0 < Fintype.card D ∧ |Prefix.norm A R - (R.factorial:ℝ)| ≤ ε ∧ Prefix.error A R ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  obtain ⟨a,ha⟩ := exists_nat_gt (4/ε)
  let i := N+a+4
  let t := 2^i
  let q := t^R
  have hi : i < t := Nat.lt_two_pow_self
  have htq : t ≤ q := Nat.le_self_pow (by omega) _
  have hq : 4 ≤ q := by unfold i at hi; omega
  have hl : 4 / (q:ℝ) ≤ ε := by
    have h : (a:ℝ) ≤ q := by exact_mod_cast (show a ≤ q by unfold i at hi; omega)
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < q by omega) : (0:ℝ) < q),mul_comm]
    exact (div_le_iff₀ he).mp (ha.le.trans h)
  obtain ⟨M,u,b,hM,hu,hu',hm,hs,hb⟩ := hN t (by unfold i at hi; omega)
  let K := GaloisField 2 (i*R)
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 _ (Nat.mul_ne_zero (by unfold i; omega)
      (by omega)),pow_mul]
  have hk : ∀ x : K, x + x = 0 := by
    intro x
    have hh : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    rw [← two_mul,hh,zero_mul]
  obtain ⟨D,_,_,A,hD,hd,hm'⟩ := fields K hk (by omega : 0 < R) hM hq hc u b hu hu' hm hs
  exact ⟨D,inferInstance,inferInstance,A,hD,by rw [hd]; exact hb,hm'.trans hl⟩

end AsymmetricCovering.Liu

public section
namespace AsymmetricCovering
theorem outer_approx (R : ℕ) (hr : 2 ≤ R) : Prefix.OuterApprox R :=
  fun _ he => Liu.binary_fields hr he (Liu.numeric_labels hr he)

theorem target_of_step (hc : Labeling.Compression) : Target :=
  Prefix.target_of_compression hc outer_approx
end AsymmetricCovering
