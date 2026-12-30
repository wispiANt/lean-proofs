module

public import Spanning.Separation

@[expose] public section
namespace Spanning

/-- After reversing x → y, use a surviving two-edge route through a vertex of L.
If all these interior vertices were deleted then the longer route survives. -/
theorem tight_path {n k : Nat} {T : Digraph n} {x y u w z : Fin n} {L : List (Fin n)}
    (t : Tournament T) (nd : L.Nodup) (len : L.length + 1 = k) (safe : ∀ v ∈ [u,w,z], v ∉ L)
    (short : ∀ v ∈ L, T x v ∧ T v y)
    (xw : T x w) (wz : T w z) (zu : T z u) (uy : T u y)
    (wy : w ≠ y) (ux : u ≠ x) (zx : z ≠ x) (zy : z ≠ y)
    (r : List (Fin n)) (hr : r.length < k) (i : Fin n)
    (p : Reach (flip T x y) r i x) (alive : y ∉ r) : Reach (flip T x y) r i y := by
  apply Classical.byContradiction
  intro bad
  have blocked : L ⊆ r := by
    intro v hv
    obtain ⟨xv,vy⟩ := short v hv
    have vx : v ≠ x := fun eq => t.1.1 x (eq ▸ xv)
    have vy' : v ≠ y := fun eq => t.1.1 y (eq ▸ vy)
    apply Classical.byContradiction
    intro surv
    have q : Reach (flip T x y) r i v :=
      .step p (.inr ⟨xv,fun e => vy' e.2⟩) surv
    exact bad (.step q (.inr ⟨vy,fun e => vx e.1⟩) alive)
  have free (v) (hv : v ∈ [u,w,z]) : v ∉ r := by
    intro deleted
    have dist := List.nodup_cons.mpr ⟨safe v hv,nd⟩
    have sub : v :: L ⊆ r := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact deleted
      · exact blocked mem
    have := dist.length_le_of_subset sub
    rw [List.length_cons,len] at this
    omega
  have pw : Reach (flip T x y) r i w :=
    .step p (.inr ⟨xw,fun e => wy e.2⟩) (free w (by simp))
  have pz : Reach (flip T x y) r i z :=
    .step pw (.inr ⟨wz,fun e => zy e.2⟩) (free z (by simp))
  have pu : Reach (flip T x y) r i u :=
    .step pz (.inr ⟨zu,fun e => zx e.1⟩) (free u (by simp))
  exact bad (.step pu (.inr ⟨uy,fun e => ux e.1⟩) alive)

end Spanning
