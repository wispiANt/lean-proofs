module

public import GeneralPosition.Statements

@[expose] public section

open Filter Topology Polynomial
namespace Cascade

variable {P : Type} [AddCommGroup P] [Module ℝ P]

/-- Polynomial dependence along every affine line suffices both for
generic choices and continuation of frozen determinant identities. -/
def LinePoly (f : P → ℝ) : Prop :=
  ∀ x y, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (x + t • y)

namespace LinePoly
variable {f g : P → ℝ}

theorem const (a : ℝ) : LinePoly (fun _ : P => a) :=
  fun _ _ => ⟨C a, by simp⟩

theorem linear (L : P →ₗ[ℝ] ℝ) : LinePoly L :=
  fun x y => ⟨C (L x) + X * C (L y), by simp; exact fun t => mul_comm _ _⟩

theorem add (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun z => f z + g z) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p+q,by simp [hp,hq]⟩

theorem sub (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun z => f z - g z) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p-q,by simp [hp,hq]⟩

theorem mul (hf : LinePoly f) (hg : LinePoly g) : LinePoly (fun z => f z * g z) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p*q,by simp [hp,hq]⟩

theorem sum {I : Type} (s : Finset I) (v : I → P → ℝ) (h : ∀ i, LinePoly (v i)) :
    LinePoly (fun z => ∑ i ∈ s, v i z) := by
  intro x y
  choose p hp using fun i => h i x y
  exact ⟨∑ i ∈ s, p i, by simp [eval_finsetSum,hp]⟩

theorem det {I : Type} [Fintype I] [DecidableEq I] (M : P → Matrix I I ℝ)
    (h : ∀ i j, LinePoly (fun z => M z i j)) : LinePoly (fun z => (M z).det) := by
  intro x y
  choose p hp using fun i j => h i j x y
  refine ⟨(Matrix.of p).det, fun t => ?_⟩
  change evalRingHom t _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact hp i j t

private theorem nonzero_along (hf : LinePoly f) {y : P} (x : P) (hy : f y ≠ 0 ∨ f x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f (x + t • (y-x)) ≠ 0 := by
  obtain ⟨p,hp⟩ := hf x (y-x)
  have hn : p ≠ 0 := by
    intro h
    exact hy.elim (fun hn => hn (by simpa [h] using (hp 1).symm))
      (fun hn => hn (by simpa [h] using (hp 0).symm))
  have hfin := (finite_setOfPred_isRoot hn).sdiff (t := {0})
  have ho := hfin.isClosed.isOpen_compl
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ho.mem_nhds (show (0:ℝ) ∈ _ by simp))] with t ht h
  exact fun h0 => h ⟨(hp t).trans h0,ht⟩

variable [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]

theorem dense_ne (hf : LinePoly f) (hn : ∃ y, f y ≠ 0) : Dense {z | f z ≠ 0} := by
  obtain ⟨y,hy⟩ := hn
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have ht : Tendsto (fun t : ℝ => x + t • (y-x)) (𝓝[≠] 0) (𝓝 x) := by
    have hc : ContinuousWithinAt (fun t : ℝ => x + t • (y-x)) {0}ᶜ 0 := by fun_prop
    simpa using hc.tendsto
  obtain ⟨t,ht',hf'⟩ := ((ht.eventually hU).and (hf.nonzero_along x (Or.inl hy))).exists
  exact ⟨_,ht',hf'⟩

theorem global {x : P} (hf : LinePoly f) (hg : LinePoly g)
    (he : f =ᶠ[𝓝 x] g) : f = g := by
  funext y
  by_contra hn
  have hd := (hf.sub hg).dense_ne ⟨y,sub_ne_zero.mpr hn⟩
  obtain ⟨z,hz,hne⟩ := mem_closure_iff_nhds.mp (hd x) _ he
  exact hne (sub_eq_zero.mpr hz)

theorem simultaneous {I : Type} [Finite I] (v : I → P → ℝ)
    (h : ∀ i, LinePoly (v i)) (hn : ∀ i, ∃ y, v i y ≠ 0) :
    Dense {z | ∀ i, v i z ≠ 0} := by
  classical
  let _ := Fintype.ofFinite I
  have ex (s : Finset I) : ∃ z, ∀ i ∈ s, v i z ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := hn i
      have hold : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ j ∈ s, v j (x+t • (y-x)) ≠ 0 := by
        apply (eventually_all_finite s.finite_toSet).mpr
        intro j hj
        exact (h j).nonzero_along x (Or.inr (hx j hj))
      obtain ⟨t,hi,ht⟩ := (((h i).nonzero_along x (Or.inl hy)).and hold).exists
      exact ⟨_,by rw [Finset.forall_mem_insert]; exact ⟨hi,ht⟩⟩
  obtain ⟨y,hy⟩ := ex Finset.univ
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have ht : Tendsto (fun t : ℝ => x + t • (y-x)) (𝓝[≠] 0) (𝓝 x) := by
    have hc : ContinuousWithinAt (fun t : ℝ => x + t • (y-x)) {0}ᶜ 0 := by fun_prop
    simpa using hc.tendsto
  have hall := eventually_all.mpr (fun i => (h i).nonzero_along x (Or.inl (hy i (Finset.mem_univ i))))
  obtain ⟨t,ht',hf'⟩ := ((ht.eventually hU).and hall).exists
  exact ⟨_,ht',hf'⟩
end LinePoly
end Cascade
