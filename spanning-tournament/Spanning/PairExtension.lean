module

public import Spanning.Cuts

@[expose] public section
namespace Spanning

/-- Attach a pair to a core that withstands one fewer deletion.
With both endpoints present a reverse two-edge path closes the triangle.
After an endpoint deletion both kinds of intermediate vertex survive. -/
theorem pair_extension {n k : Nat} {T : Digraph n} {x y : Fin n}
    (hn : k < n) (xy : T x y) (_ne : x ≠ y)
    (core : ∀ r : List (Fin n), r.Nodup → r.length < k-1 → Crosses T (x :: y :: r))
    (pattern : ∀ z, z ≠ x → z ≠ y → (T x z ∧ T z y) ∨ (T y z ∧ T z x))
    (first : ∀ r : List (Fin n), r.length < k-1 →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T x z ∧ T z y)
    (second : ∀ r : List (Fin n), r.length < k →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T y z ∧ T z x) : Strong T k := by
  apply strong_iff_cuts.mpr
  refine ⟨hn,?_⟩
  intro r nd hr A a b ha hb aa ab
  apply Classical.byContradiction
  intro fail
  have cl {u v} (hu : u ∉ r) (hv : v ∉ r) (e : T u v) (au : A u) : A v :=
    Classical.byContradiction fun av => fail ⟨u,v,hu,hv,au,av,e⟩
  obtain ⟨w,wx,wy,hw,yw,wx'⟩ := second r hr
  by_cases hit : x ∈ r ∨ y ∈ r
  · obtain ⟨d,hd,endpoint⟩ : ∃ d ∈ r, d = x ∨ d = y := by
      rcases hit with h|h
      · exact ⟨x,h,.inl rfl⟩
      · exact ⟨y,h,.inr rfl⟩
    have short : (r.erase d).length < k-1 := by
      rw [List.length_erase_of_mem hd]
      have := List.length_pos_of_mem hd
      omega
    have surviving (u) : u ∉ x :: y :: r.erase d ↔ u ≠ x ∧ u ≠ y ∧ u ∉ r := by
      simp only [List.mem_cons,nd.mem_erase_iff]
      grind
    obtain ⟨v,vx,vy,hv',xv,vy'⟩ := first _ short
    have hv : v ∉ r := ((surviving v).mp (by simp [vx,vy,hv'])).2.2
    have same {u z} (hu : u ≠ x ∧ u ≠ y ∧ u ∉ r) (hz : z ≠ x ∧ z ≠ y ∧ z ∉ r)
        (au : A u) : A z := by
      apply Classical.byContradiction
      intro az
      obtain ⟨i,j,hi,hj,ai,aj,e⟩ := core _ (nd.erase d) short A u z
        ((surviving u).mpr hu) ((surviving z).mpr hz) au az
      exact aj (cl ((surviving i).mp hi).2.2 ((surviving j).mp hj).2.2 e ai)
    have vv : v ≠ x ∧ v ≠ y ∧ v ∉ r := ⟨vx,vy,hv⟩
    have ww : w ≠ x ∧ w ≠ y ∧ w ∉ r := ⟨wx,wy,hw⟩
    have uniform (u) (hu : u ∉ r) : A u ↔ A v := by
      by_cases ux : u = x
      · subst u
        exact ⟨cl hu hv xv,fun av => cl hw hu wx' (same vv ww av)⟩
      by_cases uy : u = y
      · subst u
        exact ⟨fun ay => same ww vv (cl hu hw yw ay),cl hv hu vy'⟩
      exact ⟨same ⟨ux,uy,hu⟩ vv,same vv ⟨ux,uy,hu⟩⟩
    exact ab ((uniform b hb).mpr ((uniform a ha).mp aa))
  · obtain ⟨hx,hy⟩ := not_or.mp hit
    have eq : A x ↔ A y := ⟨cl hx hy xy,fun ay => cl hw hx wx' (cl hy hw yw ay)⟩
    have uniform (u) (hu : u ∉ r) : A u ↔ A x := by
      by_cases ux : u = x
      · exact ux ▸ Iff.rfl
      by_cases uy : u = y
      · exact uy.symm ▸ eq.symm
      rcases pattern u ux uy with ⟨xu,uy'⟩|⟨yu,ux'⟩
      · exact ⟨fun au => eq.mpr (cl hu hy uy' au),cl hx hu xu⟩
      · exact ⟨cl hu hx ux',fun ax => cl hy hu yu (eq.mp ax)⟩
    exact ab ((uniform b hb).mpr ((uniform a ha).mp aa))

end Spanning
