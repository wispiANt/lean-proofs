module

public import Badea


@[expose] public section

/-! Badea, arXiv:2612.11974v1, Remark 4.4, page 18.
The complexification is written in real coordinates, with its product topology
and scalar action (a+ib)(x,y) = (ax-by,bx+ay). -/

open Filter Topology TopologicalSpace
namespace Badea

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A quasinilpotent real Hilbert space operator with trivial real invariant lattice.
Its complexification has a nontrivial closed invariant subspace, but its real
commutant contains no square root of minus the identity. There are exactly two
minimal nonzero closed invariant subspaces of its complexification. -/
theorem badea_extended :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H ∧
      ∃ T : H →L[ℝ] H,
        Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        (∀ W : Submodule ℝ H, IsClosed (W : Set H) →
          (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        (¬ ∃ S : H →L[ℝ] H, Commute S T ∧ S ^ 2 = -1) ∧
        letI := pairModule H
        letI := pairContinuous H
        ∃ A : H × H →L[ℂ] H × H, (∀ x y, A (x,y) = (T x,T y)) ∧
          spectrum ℂ A = {0} ∧
          (∃ W : Submodule ℂ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set (H × H)) ∧
            ∀ z ∈ W, A z ∈ W) ∧
          ∃ P N : Submodule ℂ (H × H), P ≠ N ∧
            ∀ W, MinimalInvariant A W ↔ W = P ∨ W = N := by
  have h := canStep_proof
  obtain ⟨H, hgroup, hip, hcomplete, hsep, J, P, hj, hd, hP, hp, _⟩ :=
    exists_completion (EAt h) (inc h)
  have hi := completion_infinite J (fun m => ⟨m,stage_dim h m⟩)
  have : Nontrivial H := by
    by_contra! hs
    exact hi (by infer_instance)
  obtain ⟨T,ht,_,_⟩ := stage_transfer (inc h) J P hj hd hP hp (U h) 0
    (loss h) (loss_sum h) (fun n => (loss_pos h n).le)
    (fun n _ => (U_step h n).1) (fun n _ => (U_step h n).2)
  obtain ⟨C,hc,_,_⟩ := stage_transfer (inc h) J P hj hd hP hp (D h) 0
    (loss h) (loss_sum h) (fun n => (loss_pos h n).le)
    (fun n _ => (D_step h n).1) (fun n _ => (D_step h n).2)
  have hq := tower_quasinilpotent h J P hP hp T ht
  obtain ⟨hTC,hC⟩ := limit_relations (stage h) J P hp T C
    (extended_U h J P hP hp) (extended_D h J P hP hp) ht hc
  have hm := tower_monomials h J P hj hd hP hp T C ht hc
  obtain ⟨hinj,htr⟩ := separation_transitive hm (separation h J P hj hd hP hp T C ht hc)
  have hJ := unbounded_witness (inc h) J P hj hp (U h) (D h)
    (fun n => rotation (stage h n)) (fun n => rot_gen _) (fun n => (edge h n).compat)
    (fun n => (edge h n).stretch) T C ht hc
  have hmin := exactly_two_minimal hinj hTC hC htr hm
  rw [← hTC.eq] at hm
  have hno := no_commuting_structure htr hinj hTC hC hm hJ
  refine ⟨H,hgroup,hip,hcomplete,hsep,hi,T,hq,htr,hno,?_⟩
  let _ := pairModule H
  let _ := pairContinuous H
  obtain ⟨A,ha,hw⟩ := complex_invariant_submodule hinj hTC hC hJ
  exact ⟨A,ha,complexification_spectrum T hq A ha,hw,hmin A ha⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A quasinilpotent real Hilbert space operator with trivial real invariant lattice.
Its complexification has a nontrivial closed invariant subspace, but its real
commutant contains no square root of minus the identity. -/
theorem badea :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H ∧
      ∃ T : H →L[ℝ] H,
        Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        (∀ W : Submodule ℝ H, IsClosed (W : Set H) →
          (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        (¬ ∃ S : H →L[ℝ] H, Commute S T ∧ S ^ 2 = -1) ∧
        letI := pairModule H
        letI := pairContinuous H
        ∃ A : H × H →L[ℂ] H × H, (∀ x y, A (x,y) = (T x,T y)) ∧
          spectrum ℂ A = {0} ∧
          ∃ W : Submodule ℂ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set (H × H)) ∧
            ∀ z ∈ W, A z ∈ W := by
  obtain ⟨H,hg,hi,hc,hs,hd,T,hq,htr,hno,hA⟩ := badea_extended
  refine ⟨H,hg,hi,hc,hs,hd,T,hq,htr,hno,?_⟩
  let _ := pairModule H
  let _ := pairContinuous H
  obtain ⟨A,ha,hsp,hw,_⟩ := hA
  exact ⟨A,ha,hsp,hw⟩

end Badea
