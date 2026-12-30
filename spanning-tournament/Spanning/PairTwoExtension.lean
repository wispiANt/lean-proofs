module

public import Spanning.Mark

@[expose] public section
namespace Spanning

/-- The two new endpoints are marked by their opposite path families.
Exceptional vertices attach to the surviving regular vertices if neither
endpoint is deleted. If an endpoint is lost, the core remains connected. -/
theorem pair_two_extension {n k : Nat} {T : Digraph n} {x y : Fin n} {E : Fin n → Prop}
    (hn : k < n) (t : Tournament T) (xy : T x y) (_ne : x ≠ y)
    (core : ∀ r : List (Fin n), r.Nodup → r.length < k-1 → Crosses T (x :: y :: r))
    (pattern : CompatibleOff T x y E)
    (first : ∀ r : List (Fin n), r.length < k →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T x z ∧ T z y)
    (second : ∀ r : List (Fin n), r.length ≤ k →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T y z ∧ T z x)
    (small : ∃ L : List (Fin n), L.length ≤ 2 ∧ ∀ i, E i → i ∈ L)
    (exception : ∀ z, E z → ∀ r : List (Fin n), r.length < k →
      (∃ i, i ≠ x ∧ i ≠ y ∧ i ∉ r ∧ T i z) ∧
      (∃ j, j ≠ x ∧ j ≠ y ∧ j ∉ r ∧ T z j)) :
    Strong T k ∧ Mark T k x ∧ Mark T k y := by
  have after (r : List (Fin n)) (hr : r.length ≤ k) (d) (hd : d ∈ r) (hit : d = x ∨ d = y) :
      ∃ z, z ∉ r ∧ T x z ∧ T z y := by
    have short : (r.erase d).length < k := by
      rw [List.length_erase_of_mem hd]
      have := List.length_pos_of_mem hd
      omega
    obtain ⟨z,zx,zy,hz,xz,zy'⟩ := first _ short
    have zd : z ≠ d := by grind
    exact ⟨z,fun h => hz ((List.mem_erase_of_ne zd).mpr h),xz,zy'⟩
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    intro r hr
    obtain ⟨w,_,_,hw,_,wx⟩ := second r hr
    refine ⟨⟨w,hw,wx⟩,?_⟩
    by_cases hy : y ∈ r
    · obtain ⟨z,hz,xz,_⟩ := after r hr y hy (.inr rfl)
      exact ⟨z,hz,xz⟩
    exact ⟨y,hy,xy⟩
  case refine_3 =>
    intro r hr
    obtain ⟨w,_,_,hw,yw,_⟩ := second r hr
    refine ⟨?_,w,hw,yw⟩
    by_cases hx : x ∈ r
    · obtain ⟨z,hz,_,zy⟩ := after r hr x hx (.inl rfl)
      exact ⟨z,hz,zy⟩
    exact ⟨x,hx,xy⟩
  apply strong_iff_cuts.mpr
  refine ⟨hn,?_⟩
  intro r nd hr A a b ha hb aa ab
  apply Classical.byContradiction
  intro fail
  have cl {u v} (hu : u ∉ r) (hv : v ∉ r) (e : T u v) (au : A u) : A v :=
    Classical.byContradiction fun av => fail ⟨u,v,hu,hv,au,av,e⟩
  obtain ⟨w,wx,wy,hw,yw,wx'⟩ := second r (Nat.le_of_lt hr)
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
    obtain ⟨v,vx,vy,hv,xv,vy'⟩ := first r hr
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
    have regular (u) (hu : u ∉ r) (ok : ¬ E u) : A u ↔ A x := by
      by_cases ux : u = x
      · exact ux ▸ Iff.rfl
      by_cases uy : u = y
      · exact uy.symm ▸ eq.symm
      rcases pattern u ux uy ok with ⟨xu,uy'⟩|⟨yu,ux'⟩
      · exact ⟨fun au => eq.mpr (cl hu hy uy' au),cl hx hu xu⟩
      · exact ⟨cl hu hx ux',fun ax => cl hy hu yu (eq.mp ax)⟩
    have third (u v w) (eu : E u) (ev : E v) (uv : T u v) (vw : T v w) : ¬ E w := by
      intro ew
      obtain ⟨L,sz,cover⟩ := small
      have nd : [u,v,w].Nodup := by
        have h1 : u ≠ v := fun eq => t.1.1 v (eq ▸ uv)
        have h2 : v ≠ w := fun eq => t.1.1 w (eq ▸ vw)
        have h3 : u ≠ w := fun eq => t.2 u v uv (eq.symm ▸ vw)
        simp [h1,h2,h3]
      have sub : [u,v,w] ⊆ L := by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl
        · exact cover _ eu
        · exact cover _ ev
        exact cover _ ew
      have := nd.length_le_of_subset sub
      simp at this
      omega
    have uniform (u) (hu : u ∉ r) : A u ↔ A x := by
      by_cases eu : E u
      · obtain ⟨⟨i,_,_,hi,iu⟩,⟨j,_,_,hj,uj⟩⟩ := exception u eu r hr
        constructor
        · intro au
          have aj := cl hu hj uj au
          by_cases ej : E j
          · obtain ⟨v,_,_,hv,jv⟩ := (exception j ej r hr).2
            exact (regular v hv (third u j v eu ej uj jv)).mp (cl hj hv jv aj)
          exact (regular j hj ej).mp aj
        intro ax
        apply cl hi hu iu
        by_cases ei : E i
        · obtain ⟨v,_,_,hv,vi⟩ := (exception i ei r hr).1
          have ev : ¬ E v := fun e => third v i u e ei vi iu eu
          exact cl hv hi vi ((regular v hv ev).mpr ax)
        exact (regular i hi ei).mpr ax
      exact regular u hu eu
    exact ab ((uniform b hb).mpr ((uniform a ha).mp aa))

end Spanning
