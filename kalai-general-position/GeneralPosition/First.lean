module

public import GeneralPosition.Depth

@[expose] public section

open Finset
namespace Cascade.Scalar
variable {a b q n B T P F Z i t E num den : ℕ}

theorem affine_endpoints {A C L R : ℕ}
    (h0 : A < C) (hT : A+T*L < C+T*R) (ht : t ≤ T) : A+t*L < C+t*R := by
  rcases le_total L R with h|h
  · exact Nat.add_lt_add_of_lt_of_le h0 (Nat.mul_le_mul_left _ h)
  have hh := Nat.mul_le_mul_right (L-R) ht
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  omega

theorem first_endpoints (h0 : first a b q n B T P F Z i 0 E num den = true)
    (hT : first a b q n B T P F Z i T E num den = true) (ht : t ≤ T) :
    first a b q n B T P F Z i t E num den = true := by
  simp only [first,decide_eq_true_eq] at h0 hT ⊢
  obtain ⟨h1,h2,h3,h4,h5,h0⟩ := h0
  refine ⟨h1,h2,h3,h4,h5,?_⟩
  replace hT := hT.2.2.2.2.2
  let G := n+a-1-q*T-P
  let W := F*Z
  let K := num*scale*scale
  let A := cap b i*K+i*W*(i+1)*num
  let C := i*n*K + W*(G+q*T)*den
  let L := W*q*den
  let R := i*min W (E*scale*scale)*num
  have he (j : ℕ) (hj : j ≤ T) :
      (A < i*n*K + W*(G+q*(T-j))*den + i*j*min W (E*scale*scale)*num) ↔
      A+j*L < C+j*R := by
    rw [← add_lt_add_iff_left (j*L)]
    have hh : C = i*n*K + W*(G+q*(T-j))*den + j*L := by
      unfold C L
      calc
        _ = i*n*K + W*(G+q*((T-j)+j))*den := by rw [Nat.sub_add_cancel hj]
        _ = _ := by ring
    rw [hh]
    unfold R
    ring_nf
  apply (he t ht).mpr
  exact affine_endpoints (by simpa using (he 0 (by omega)).mp h0) ((he T le_rfl).mp hT) ht

theorem first_contra {S W M C N K : ℕ} {z : ℝ}
    (hs : (C:ℝ)*den*Z ≤ num*(i:ℝ)*z)
    (hw : (F:ℝ)*z + (t:ℝ)*M ≤ (S:ℝ)^2*N + (W:ℝ) + (i:ℝ)*W)
    (he : W = F*Z) (hk : i*(n+N) ≤ K)
    (h : K*(num*S*S) + i*W*(i+1)*num <
      i*n*(num*S*S) + W*C*den + i*t*M*num) : False := by
  subst W
  have hu : (K:ℝ)*(num*(S:ℝ)*S) + i*((F:ℝ)*Z)*(i+1)*num <
      i*(n:ℝ)*(num*(S:ℝ)*S) + (F:ℝ)*Z*C*den + (i:ℝ)*t*M*num := by exact_mod_cast h
  have hk' : (i:ℝ)*(n+(N:ℝ)) ≤ K := by exact_mod_cast hk
  push_cast at hw
  linarith only [hu,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) F),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ (i:ℝ)*num by positivity),
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ (num:ℝ)*S*S by positivity)]

end Cascade.Scalar
