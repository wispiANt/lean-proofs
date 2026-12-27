module

public import Four.SmallTop
public import Four.SmallRecover

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1500000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n : ℕ} [NeZero n] {k : ℕ}
variable {P Q : Mat d K} {A : Fin n → Mat d K}

/-- Pull the equality condition back from signed tests over ℂ. -/
theorem top_of_signed (hn : 4 ≤ n) (hu : n ≤ 7) (g : Goal (Fin n × d) n T)
    (sh : Sharp (Fin n × d) n T) (ha : ∀ i, 0 ≤ A i)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr P + tr Q = k)
    (hk : k ≤ Fintype.card d)
    (eq : tr ((P-Q)*scaled A) = ky (fourthHerm ha) k) :
    TopCommon ha k := by
  let B := fun i => Three.cm (A i)
  have hb : ∀ i, 0 ≤ B i := fun i => Three.cm_pos (ha i)
  have y : S B = Three.cm (S A) := by simp [B,S]
  have hs := (fourthPos ha).posSemidef
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  have e : S A ^ 4 = spec U x := spectral _
  have f : S B ^ 4 = (1:ℝ) • spec (Three.cmU U) x := by
    rw [one_smul,← Three.cm_spec,← e,map_pow,y]
  have r := spec_fan (Three.cmU U) hs.eigenvalues_nonneg 1 zero_le_one f (fourthPos hb) hk
  have s := spec_fan U hs.eigenvalues_nonneg 1 zero_le_one
    (by rw [one_smul,e] : S A ^ 4 = (1:ℝ) • spec U x) (fourthPos ha) hk
  have c := recover hn hu g sh hb (Three.cm_proj p) (Three.cm_proj q)
    (by rw [← map_mul,o,map_zero]) (by rw [Three.cm_tr,Three.cm_tr,et]) hk
    (by rw [show scaled B = _ from complex_scaled A,← map_sub,← map_mul,Three.cm_tr,eq,s,r])
  refine attain_common hn ha hk p q o et eq ?_
  rcases c with ⟨z,a⟩|a
  · left
    refine ⟨Three.cm_inj ?_,fun i => Three.cm_inj ?_⟩
    · rw [map_mul,← y,z,map_zero]
    · rw [map_mul,Three.cm_scale,map_mul,← y]
      exact a i
  · right
    intro i
    apply Three.cm_inj
    rw [Three.cm_scale,← y]
    exact a i

theorem compare_iff (hn : 4 ≤ n) (hu : n ≤ 7) (g : Goal (Fin n × d) n T)
    (sh : Sharp (Fin n × d) n T) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k ∧
    (ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k) := by
  obtain ⟨u⟩ := cyclic_exists n
  have l := ky_of_complex (trace_of_fourier hn (fourier_of_goal hn hu g u)) ha k
  refine ⟨l,fun eq => ?_,fun h => le_antisymm l (common_lower hn ha hk h)⟩
  obtain ⟨P,Q,p,q,o,t,e,_⟩ := select (scaledHerm ha) hk
  rw [← tr_sub,← Matrix.sub_mul] at e
  exact top_of_signed hn hu g sh ha p q o t hk (e.symm.trans eq)

end
end UI4.Small
