module

public import EK.Fourier
public import EK.TrigMean
public import EK.PhaseLower
public import EK.LocalScalarFinite

@[expose] public section


open Finset EMC EMC.Spec EMC.Cert EK.Trig
namespace EK.LocalSpec

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

/-- An indicator cannot have both the residual variance and the distribution
of linear coefficients forced by a violation of supersaturation. -/
theorem finite_supersaturation (hk : 4 ≤ k) (hz : k ≤ 63)
    (hn : Fintype.card α = 3*k+1) (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) :
    C k * (z k G - p₁ k) ≤ J k G := by
  by_contra! h
  obtain ⟨hc,hl,hu,ho,ht⟩ := finite_case hk hz hn hg h
  have lo := phase_lower (by omega : k ≤ Fintype.card α) hg ho.le ht.le
  rw [hn] at lo
  have hr := radius_bound (coeff k G) hn (by omega) (fun i => (hc i).le)
    (sum_coeff k G) hl.le hu.le
  have hp : 0 < p₁ k := by
    unfold p₁
    have : 0 < k := by omega
    positivity
  have hp' : p₁ k < 1 := by
    unfold p₁
    rw [div_lt_one (by positivity)]
    linarith
  have up := Fourier.upper hn (by omega : k ≤ 3*k+1) (by omega) hp hp'
    (fun i => phase (coeff k G i)) (fun _ => phase_norm _) hr
  have cert := EK.Structure.certificate k hk hz
  dsimp only at cert
  have e : ((k:ℝ)-1)*(k-2)/(2*k*(2*k-1)) = t k := by
    unfold t d
    rw [div_mul_eq_mul_div, div_div]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,e] at cert
  obtain ⟨_,_,_,_,_,_,_,margin⟩ := cert
  have neg : EK.Structure.fourierUpper (3*k+1) k (p₁ k) (radius (3*k+1)) <
      Trig.T (40*ωmax k) :=
    sub_pos.mp (lt_trans (by norm_num : (0:ℝ) < 608/10000) margin)
  push_cast at up
  exact neg.not_ge (lo.trans up)

end EK.LocalSpec
