module
public import UI3.Bridge
public import UI3.Subspace

/-! The shared Ky Fan dominance argument adapts weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs.
Three ordered factors, over either scalar field. The exponent applies to
the matrix mean before taking the norm. -/
@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1400000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

theorem comparison₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (th₃ ha) k ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    (ky (th₃ ha) k = ky (cube_pos (Spos ha)).posSemidef.isHermitian k ↔ TopCommon₃ ha k) :=
  compare_of_trace (trace_of_identity Slot.certificate) hn ha hk

theorem ky₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (th₃ ha) k ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k := by
  simpa only [ky,fan,min_assoc,min_self] using
    (comparison₃ hn ha (min_le_right k (Fintype.card d))).1

theorem kyFan₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (F₃ A) k ≤ Cubic.coeff n * kyFanNorm (S A ^ 3) k := by
  have e : F₃ A = Cubic.coeff n • T₃ A := (smul_inv_smul₀ (rate₃_pos hn).ne' _).symm
  rw [e,singular_scale (th₃ ha) (rate₃_pos hn).le,
    singular_eq (cube_pos (Spos ha)).posSemidef.isHermitian]
  exact mul_le_mul_of_nonneg_left (ky₃ hn ha k) (rate₃_pos hn).le

theorem kyFan₃_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₃ A) k = Cubic.coeff n * kyFanNorm (S A ^ 3) k ↔ TopCommon₃ ha k := by
  have e : F₃ A = Cubic.coeff n • T₃ A := (smul_inv_smul₀ (rate₃_pos hn).ne' _).symm
  rw [e,singular_scale (th₃ ha) (rate₃_pos hn).le,
    singular_eq (cube_pos (Spos ha)).posSemidef.isHermitian,mul_right_inj' (rate₃_pos hn).ne']
  exact (comparison₃ hn ha hk).2

theorem kyFan₃_averages (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) k ≤
      kyFanNorm ((avg n • S A)^3) k := by
  obtain ⟨r,e,f⟩ := normalize hn A
  rw [e,f,singular_scale (th₃ ha) r.le,singular_scale (cube_pos (Spos ha)).posSemidef.isHermitian r.le]
  exact mul_le_mul_of_nonneg_left (ky₃ hn ha k) r.le

theorem kyFan₃_averages_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) k =
      kyFanNorm ((avg n • S A)^3) k ↔ TopCommon₃ ha k := by
  obtain ⟨r,e,f⟩ := normalize hn A
  rw [e,f,singular_scale (th₃ ha) r.le,singular_scale (cube_pos (Spos ha)).posSemidef.isHermitian r.le,
    mul_right_inj' r.ne']
  exact (comparison₃ hn ha hk).2

theorem trace₃_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) (Fintype.card d) =
      kyFanNorm ((avg n • S A)^3) (Fintype.card d) ↔ ∀ i j, A i = A j := by
  rw [kyFan₃_averages_eq_iff hn ha le_rfl]
  constructor
  · rintro ⟨P,p,t,_,h⟩ i j
    have e : P = 1 := (sub_eq_zero.mp (tr_zero p.compl.pos (by rw [tr_sub,Two.trace_one,t,sub_self]))).symm
    simpa [e] using (h i).trans (h j).symm
  · intro h
    obtain ⟨P,p,t,e⟩ := positive_attain (cube_pos (Spos ha)) le_rfl
    refine ⟨P,p,t,e,fun i => ?_⟩
    have a : S A = (n:ℝ) • A i := by
      unfold S
      rw [sum_congr rfl (fun j _ => h j i),sum_const,card_univ,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    have b : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [a,smul_mul_assoc,avg,inv_smul_smul₀ b]

theorem invariant₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    {N : Mat d K → ℝ} (g : Two.Invariant N) :
    N (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) ≤ N ((avg n • S A)^3) := by
  obtain ⟨c,e,f⟩ := normalize hn A
  rw [e,f,g.hom _ c,g.hom _ c]
  exact mul_le_mul_of_nonneg_left
    (dominance g (th₃ ha) (cube_pos (Spos ha)).posSemidef.isHermitian (ky₃ hn ha)) c.le

theorem recht_re₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) ≤ N ((avg n • S A)^3) := by
  exact invariant₃ hn ha (Two.Invariant.ofSeminorm N hN)

/-- Exact equality with an explicit cutoff on the spectrum of S. -/
theorem kyFan₃_spectral_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (kp : 0 < k) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₃ A) k = Cubic.coeff n * kyFanNorm (S A ^ 3) k ↔ SpectralCommon ha k :=
  (kyFan₃_eq_iff hn ha hk).trans (spectral_iff ha hk kp)
