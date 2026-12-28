module

public import Chord.VertexDirection
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

open Set

namespace Chord

theorem quotaPolytope_closed {ι : Type*} [Fintype ι] (accepted : Finset (Finset ι)) :
    IsClosed (quotaPolytope accepted) := by
  let box := (Set.pi univ (fun _ : ι => Icc (0 : ℝ) 1)) ×ˢ Icc 0 (Fintype.card ι : ℝ)
  let halfSpace (A : Finset ι) := {p : (ι → ℝ) × ℝ | (∑ i ∈ A, p.1 i) ≤ p.2}
  have he : quotaPolytope accepted = box ∩ ⋂ A ∈ accepted, halfSpace A := by
    ext p
    simp only [quotaPolytope, box, halfSpace, mem_ofPred_eq, mem_inter_iff, mem_prod,
      mem_pi, mem_univ, true_implies, mem_iInter]
    tauto
  rw [he]
  apply IsClosed.inter ((isClosed_set_pi fun _ _ => isClosed_Icc).prod isClosed_Icc)
  refine isClosed_iInter fun A => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)
    continuous_snd

theorem quotaPolytope_compact {ι : Type*} [Fintype ι] (accepted : Finset (Finset ι)) :
    IsCompact (quotaPolytope accepted) := by
  let box := (Set.pi univ (fun _ : ι => Icc (0 : ℝ) 1)) ×ˢ Icc 0 (Fintype.card ι : ℝ)
  have hb : IsCompact box := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  apply hb.of_isClosed_subset (quotaPolytope_closed accepted)
  intro p hp
  exact ⟨fun i _ => hp.1 i,hp.2.1⟩

end Chord
