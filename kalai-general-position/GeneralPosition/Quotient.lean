module

public import GeneralPosition.Stability
public import GeneralPosition.Conic

@[expose] public section

open Set Filter Topology
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

abbrev H := vectorSpan ℝ (cell f.X f.x)
abbrev W (i : Fin r) := vectorSpan ℝ (f.A i)

scoped instance : IsClosed (f.H : Set (Point d)) := f.H.isClosed_of_finiteDimensional
scoped instance (i : Fin r) : IsClosed (f.W i : Set (Point d)) := (f.W i).isClosed_of_finiteDimensional

abbrev V := Point d ⧸ f.H
abbrev E (i : Fin r) := Point d ⧸ f.W i

theorem H_le (i : Fin r) : f.H ≤ f.W i := by
  unfold H
  rw [← f.pack.directions f.maximal]
  exact iInf_le _ i

def block (i : Fin r) : f.V →L[ℝ] f.E i :=
  LinearMap.toContinuousLinearMap (f.H.liftQ (f.W i).mkQ (by
    rw [Submodule.ker_mkQ]; exact f.H_le i))

def data : Data f.V ↥f.U f.E := (f.block, fun l => f.H.mkQ (l.val - f.x))

theorem block_apply (i : Fin r) (z : Point d) :
    f.block i (f.H.mkQ z) = (f.W i).mkQ z := rfl

theorem stable (J : Fin r → Set (Point d)) (hj : ∀ i, J i ⊆ f.U)
    (hd : Pairwise (Function.onFun Disjoint J))
    (hc : ∀ i, (J i).ncard ≤ rowRank (f.A i)) [∀ i, Fintype ↥(J i)] :
    ∀ᶠ q in 𝓝 f.data, ∀ w, Solves (fun i => Set.inclusion (hj i)) q w → w = 0 := by
  apply stable_assignment
  · intro i
    exact f.label_independent i (J i) (hj i) (hc i)
  · rintro ⟨z,b⟩ hw
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective f.H z
    apply (Submodule.Quotient.mk_eq_zero f.H).mpr
    apply f.no_transverse J hj hd b (fun i => (hw i).1)
    intro i
    apply (Submodule.Quotient.mk_eq_zero (f.W i)).mp
    rw [← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
    simp only [map_smul]
    exact (hw i).2

def NoMotion (p : Data f.V ↥f.U f.E) : Prop :=
  ∀ (J : Fin r → Set (Point d)) (hj : ∀ i, J i ⊆ f.U),
    Pairwise (Function.onFun Disjoint J) → ∀ [_inst : ∀ i, Fintype ↥(J i)],
    ∀ w, Solves (fun i => inclusion (hj i)) p w → w.1 = 0

/-- Independent perturbations of the quotient
maps and unused vectors. The same neighbourhood handles all assignments. -/
theorem stable_no_motion : ∀ᶠ p in 𝓝 f.data, f.NoMotion p := by
  classical
  let assignments := {J : Fin r → Set (Point d) | ∀ i, J i ⊆ f.U}
  have hf : assignments.Finite := Set.Finite.pi' (fun _ => f.finite.powerset)
  have hall : ∀ᶠ p in 𝓝 f.data, ∀ J ∈ assignments,
      ∀ (hj : ∀ i, J i ⊆ f.U), Pairwise (Function.onFun Disjoint J) →
        (∀ i, (J i).ncard ≤ rowRank (f.A i)) →
        ∀ [_inst : ∀ i, Fintype ↥(J i)], ∀ w, Solves (fun i => inclusion (hj i)) p w → w = 0 := by
    apply (eventually_all_finite hf).mpr
    intro J _
    apply eventually_all.mpr
    intro hj
    apply eventually_all.mpr
    intro hd
    apply eventually_all.mpr
    intro hc
    apply eventually_all.mpr
    intro inst
    exact f.stable J hj hd hc
  filter_upwards [hall] with p hp
  intro J hj hd inst w hw
  have red (i) := conic_reduce (J i) (fun u => p.1 i (p.2 (inclusion (hj i) u)))
    (w.2 i) (hw i).1
  choose T ht ft b hc hb he using red
  let _ : ∀ i, Fintype ↥(T i) := ft
  have hs (i) := (ht i).trans (hj i)
  have hdis : Pairwise (Function.onFun Disjoint T) :=
    fun i j hij => Disjoint.mono (ht i) (ht j) (hd hij)
  have hsize (i) : (T i).ncard ≤ rowRank (f.A i) :=
    (hc i).trans_eq (f.pack.supp i).rank
  have hsol : Solves (fun i => inclusion (hs i)) p (w.1,b) :=
    fun i => ⟨hb i, ((hw i).2).trans (he i).symm⟩
  exact congrArg Prod.fst (hp T hs hs hdis hsize (w.1,b) hsol)

end
end Cascade.Failure
