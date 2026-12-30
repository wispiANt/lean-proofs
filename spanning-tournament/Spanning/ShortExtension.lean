module

public import Spanning.Mark
public import Spanning.Internal
public import Spanning.Dual

@[expose] public section
namespace Spanning.Short
open Classical

/-- In a closed exceptional set, each vertex needs two internal
predecessors, except for the weak vertices which need one. -/
private theorem no_closed {n k : Nat} {T : Digraph n} {r : List (Fin n)}
    {E : Fin n → Prop} {N : Fin n → Nat} {A : Fin n → Prop} {a : Fin n}
    (t : Tournament T) (hr : r.length < k) (ha : a ∉ r) (aa : A a)
    (small : ∃ L W : List (Fin n), L.length ≤ 4 ∧ W.length ≤ 2 ∧
      (L.length = 4 → W.length = 0) ∧ (∀ i, E i → i ∈ L) ∧ (∀ i, E i → N i < 2 → i ∈ W))
    (pos : ∀ i, E i → 1 ≤ N i)
    (inside : ∀ i, i ∉ r → A i → E i)
    (closed : ∀ i j, i ∉ r → j ∉ r → T i j → A j → A i)
    (exception : ∀ z, E z → ∀ s : List (Fin n), s.length ≤ k-1+N z-1 →
      ∃ i, i ∉ s ∧ T i z) : False := by
  obtain ⟨L,W,ll,lw,four,cover,weak⟩ := small
  let C := (List.finRange n).filter fun i => decide (i ∉ r ∧ A i)
  have mem (i) : i ∈ C ↔ i ∉ r ∧ A i := by simp [C]
  have nd : C.Nodup := (List.nodup_finRange n).filter _
  have cp := List.length_pos_of_mem ((mem a).mpr ⟨ha,aa⟩)
  have exc (i) (ic : i ∈ C) := inside i ((mem i).mp ic).1 ((mem i).mp ic).2
  have size := nd.length_le_of_subset (l₂ := L) (fun {i} h => cover i (exc i h))
  have row (z) (zc : z ∈ C) : N z ≤ entries T C z := by
    by_cases ge : N z ≤ entries T C z
    · exact ge
    unfold entries at ge
    obtain ⟨i,hi,iz⟩ := exception z (exc z zc) (r ++ C.filter fun i => decide (T i z))
      (by rw [List.length_append]; omega)
    have ir : i ∉ r := fun h => hi (List.mem_append.mpr (.inl h))
    obtain ⟨zr,az⟩ := (mem z).mp zc
    have ic := (mem i).mpr ⟨ir,closed i z ir zr iz az⟩
    exact False.elim (hi (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨ic,decide_eq_true iz⟩))))
  let w (i : Fin n) := decide (i ∈ W)
  have total (S : List (Fin n)) (sub : S ⊆ C) :
      2*S.length ≤ (S.map (entries T C)).sum + (S.filter w).length := by
    induction S with
    | nil => simp
    | cons i S ih =>
      specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have ic := sub (List.mem_cons_self ..)
      have lo := pos i (exc i ic)
      have ge := row i ic
      by_cases iw : i ∈ W
      · simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,w,
          iw,decide_true,ite_true] at *
        omega
      have high : 2 ≤ N i := Nat.le_of_not_lt (fun h => iw (weak i (exc i ic) h))
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,w,
        iw,decide_false,Bool.false_eq_true,ite_false] at *
      omega
  have bound := total C (fun _ h => h)
  have win := (show (C.filter w).Nodup from nd.filter w).length_le_of_subset (l₂ := W)
    (fun {_} h => of_decide_eq_true (List.mem_filter.mp h).2)
  have ww := List.length_filter_le w C
  have count := internal_count t nd
  have cases : C.length = 1 ∨ C.length = 2 ∨ C.length = 3 ∨ C.length = 4 := by omega
  rcases cases with h|h|h|h <;> rw [h] at count <;> omega

/-- The two new endpoints are marked by their opposite path families.
Exceptional vertices attach to the surviving regular vertices if neither
endpoint is deleted. If an endpoint is lost, the core remains connected. -/
theorem short_extension {n k : Nat} {T : Digraph n} {x y : Fin n} {E : Fin n → Prop} {N : Fin n → Nat}
    (hn : k < n) (t : Tournament T) (xy : T x y) (_ne : x ≠ y)
    (core : ∀ r : List (Fin n), r.Nodup → r.length < k-1 → Crosses T (x :: y :: r))
    (pattern : CompatibleOff T x y E)
    (first : ∀ r : List (Fin n), r.length < k →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T x z ∧ T z y)
    (second : ∀ r : List (Fin n), r.length ≤ k →
      ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ T y z ∧ T z x)
    (small : ∃ L W : List (Fin n), L.length ≤ 4 ∧ W.length ≤ 2 ∧
      (L.length = 4 → W.length = 0) ∧ (∀ i, E i → i ∈ L) ∧ (∀ i, E i → N i < 2 → i ∈ W))
    (pos : ∀ i, E i → 1 ≤ N i)
    (exception : ∀ z, E z → ∀ r : List (Fin n), r.length ≤ k-1+N z-1 →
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
    by_cases ax : A x
    · apply no_closed (A := fun i => ¬ A i) t hr hb ab small pos
      · intro i hi ai
        exact byContradiction fun ne => ai ((regular i hi ne).mpr ax)
      · intro i j hi hj ij aj ai
        exact aj (cl hi hj ij ai)
      intro z ez s sz
      obtain ⟨i,_,_,hs,iz⟩ := (exception z ez s sz).1
      exact ⟨i,hs,iz⟩
    apply no_closed (rev_tournament t) hr ha aa small pos
    · intro i hi ai
      exact byContradiction fun ne => ax ((regular i hi ne).mp ai)
    · intro i j hi hj ji aj
      exact cl hj hi ji aj
    intro z ez s sz
    obtain ⟨i,_,_,hs,zi⟩ := (exception z ez s sz).2
    exact ⟨i,hs,zi⟩

end Spanning.Short
