module

public import Four.Restored
public import Four.SmallAxis
public import Four.SmallTrace

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Path
noncomputable section
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} [NeZero n] {A : Fin n → Mat d K}
set_option maxHeartbeats 2100000

omit [NeZero n] in
lemma clipped_compression {B : Fin n → Mat d ℂ} (hb : ∀ i, 0 ≤ B i)
    (U : unitaryGroup d ℂ) (f : d → ℝ) :
    let D := colMap B
    let R := spec U f
    let Y := fun i => R*B i*R
    S Y = (D*R)ᴴ * (D*R) ∧ Small.compressed (D*R) = scaled Y := by
  dsimp only
  constructor
  · rw [conjTranspose_mul,spec_adj,← Matrix.mul_assoc,Matrix.mul_assoc _ (colMap B)ᴴ,
      col_gram hb]
    simp only [S,Matrix.mul_sum,Matrix.sum_mul]
  · apply compress_multiplier
    intro i
    rw [conjTranspose_mul,spec_adj,Matrix.mul_assoc _ _ (coord d ℂ i),
      ← Matrix.mul_assoc,Matrix.mul_assoc _ _ (colMap B),col_coord hb]

theorem fourier
    (hn : 8 ≤ n) (p : Cyclic n) : FourierGoal p d := by
  intro D P Q k hp hq _ et hk
  let l := posSemidef_conjTranspose_mul_self D
  let U := l.isHermitian.eigenvectorUnitary
  let x := l.isHermitian.eigenvalues
  have e : Dᴴ*D = spec U x := spectral _
  have f : (Dᴴ*D)^4 = (1:ℝ) • spec U (fun i => x i^4) := by
    rw [e,one_smul]
    simp only [pow_succ,pow_zero,spec_mul,one_mul]
  have b := spec_fan U (f := fun i => x i^4) (fun i => pow_nonneg (l.eigenvalues_nonneg i) 4)
    1 zero_le_one f (Small.fourth D) hk
  rw [← p.cubic_eq (by omega),Matrix.sub_mul,tr_sub,trace_lift,trace_lift,← tr_sub,
    ← Matrix.sub_mul,b,one_mul]
  exact (restored p hn e l.eigenvalues_nonneg hp hq et hk).1

theorem compare_iff
    (hn : 8 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k ∧
    (ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k) := by
  obtain ⟨p⟩ := cyclic_exists n
  obtain ⟨P,Q,hp,hq,o,et,t,_⟩ := select (scaledHerm ha) hk
  rw [← tr_sub,← Matrix.sub_mul] at t
  let B := fun i => Three.cm (A i)
  let D := colMap B
  have hb : ∀ i, 0 ≤ B i := fun i => Three.cm_pos (ha i)
  let hs := (Spos ha).posSemidef
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  let V := Three.cmU U
  have hx : ∀ i, 0 ≤ x i := hs.eigenvalues_nonneg
  have s : S A = spec U x := spectral _
  have e : Dᴴ*D = spec V x := by
    rw [show Dᴴ * D = S B from col_gram hb,show S B = Three.cm (S A) by simp [S,B],
      s,Three.cm_spec]
  have f : S A^4 = (1 : ℝ) • spec U (fun i => x i^4) := by
    rw [s,one_smul]
    simp only [pow_succ,pow_zero,spec_mul,one_mul]
  have y : ky (fourthHerm ha) k = fan (fun i => x i^4) k := by
    simpa only [one_mul] using spec_fan U (f := fun i => x i^4)
      (fun i => pow_nonneg (hx i) 4) 1 zero_le_one f (fourthPos ha) hk
  have z : tr ((Three.cm P-Three.cm Q)*Small.compressed D) = ky (scaledHerm ha) k := by
    rw [show Small.compressed D = scaled B from compress_multiplier _ _ (col_coord hb),
      show scaled B = _ from complex_scaled A,← map_sub,← map_mul,Three.cm_tr,t]
  obtain ⟨b,w⟩ := restored p hn e hx (Three.cm_proj hp) (Three.cm_proj hq)
    (by rw [Three.cm_tr,Three.cm_tr,et]) hk
  rw [z,← y] at b
  refine ⟨b,fun eq => ?_,fun h => le_antisymm b (common_lower (by omega) ha hk h)⟩
  obtain ⟨h,hh,high,g,hg,u,v⟩ := w (z.trans (eq.trans y))
  refine Small.large_top_complex (by omega) ha hk hp hq o et (t.symm.trans eq) U x hx s hh ?_ ?_
  · intro j
    change B j * spec V _ = avg n • (S B * spec V _)
    rw [spec_sum,Matrix.mul_sum,Matrix.mul_sum,Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : h < x i
    · obtain ⟨r,hr,zero⟩ := high i a
      simp only [ite_eq_left a,one_smul]
      exact Small.axis_equal p hb e hx (hh.trans_lt a) hr zero j
    · simp [a]
  · intro _
    obtain ⟨l,r⟩ := clipped_compression hb V g
    refine ⟨g,hg,?_⟩
    exact ⟨l.le.trans u,by rw [← r]; exact v⟩

end
end UI4.Path
