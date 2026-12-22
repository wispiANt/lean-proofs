module

public import EH26.JointAnswer

/-! Elementary sequential compactness for bounded rational vectors.
The indexing map dominates the identity, which suffices here. -/

@[expose] public section
noncomputable section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni EH26.Geo.RealPlane
open R (rat)

private theorem cluster (f : Nat → Rat) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∃ s : Nat → Nat, (∀ i, i ≤ s i) ∧ Cauchy (fun n => f (s n)) := by
  let g := fun x : R => ∀ n, ∃ m ≥ n, x ≤ rat (f m)
  have zero : g 0 := fun n => ⟨n,Nat.le_refl _,(le_rat ..).mpr (b _).1⟩
  have up : R.Upper g (rat 1) := by
    intro x h
    obtain ⟨i,_,a⟩ := h 0
    have u := (le_rat ..).mpr (b i).2
    grind
  obtain ⟨z,a,r⟩ := R.complete g ⟨_,zero⟩ ⟨_,up⟩
  have near (n : Nat) : ∃ m ≥ n,
      z-rat (R.mesh n) < rat (f m) ∧ rat (f m) < z+rat (R.mesh n) := by
    have p : 0 < rat (R.mesh n) := (R.lt_rat 0 _).mpr (R.mesh_pos _)
    have l : ¬R.Upper g (z-rat (R.mesh n)) := fun h => by have := r _ h; grind
    have u : ¬g (z+rat (R.mesh n)) := fun h => by have := a _ h; grind
    apply Classical.byContradiction
    intro no
    apply l
    intro x hx
    by_cases w : x ≤ z-rat (R.mesh n)
    · exact w
    apply False.elim
    apply u
    intro i
    obtain ⟨m,t,v⟩ := hx (i+n)
    have r : ¬rat (f m) < z+rat (R.mesh n) := fun q => no ⟨m,by omega,by grind,q⟩
    exact ⟨m,by omega,by grind⟩
  let s := fun n => (near n).choose
  have d (n : Nat) : n ≤ s n ∧
      z-rat (R.mesh n) < rat (f (s n)) ∧ rat (f (s n)) < z+rat (R.mesh n) :=
    (near n).choose_spec
  refine ⟨s,fun n => (d n).1,?_⟩
  intro ε p
  obtain ⟨u,e⟩ := Seq.half p
  obtain ⟨N,h⟩ := R.fine u
  refine ⟨N,fun i hi j hj => (R.lt_rat ..).mp ?_⟩
  rw [← R.sub_rat]
  have v := (R.lt_rat ..).mpr (h i hi)
  have w := (R.lt_rat ..).mpr (h j hj)
  have t := (R.add_rat (ε/2) (ε/2)).trans (congrArg rat e)
  have l := (d j).2.1
  have g := (d i).2.2
  grind

theorem sub_cauchy {f : Nat → Rat} (c : Cauchy f) {s : Nat → Nat}
    (b : ∀ i, i ≤ s i) : Cauchy (fun i => f (s i)) := by
  intro ε p
  obtain ⟨n,h⟩ := c ε p
  exact ⟨n,fun i a j w => h _ (Nat.le_trans a (b i)) _ (Nat.le_trans w (b j))⟩

theorem vector_cluster {I : Type} (is : List I) (f : I → Nat → Rat)
    (b : ∀ x ∈ is, ∀ i, 0 ≤ f x i ∧ f x i ≤ 1) :
    ∃ s : Nat → Nat, (∀ i, i ≤ s i) ∧ ∀ x ∈ is, Cauchy (fun n => f x (s n)) := by
  induction is with
  | nil => exact ⟨id,fun _ => Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨s,u,c⟩ := ih (fun i m => b i (List.mem_cons_of_mem _ m))
    obtain ⟨t,w,d⟩ := cluster (fun i => f x (s i)) (fun i => b x List.mem_cons_self _)
    refine ⟨s ∘ t,fun i => Nat.le_trans (w i) (u _),?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|m
    · exact d
    exact sub_cauchy (c _ m) w

end EH26.Joint
