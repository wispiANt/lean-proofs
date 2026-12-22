module

public import EH26.Det48
public import EH26.Seed48Uniform

/-! Start from the raw indiscernible profile and polynomial
columns containing 1. Obtain one minimized frame with copyable cells. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 Field47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] {n : Nat}
variable (d : Data C F) (J : Window) (terms : Fin n → Term)

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem col_named (is : List Index) (i : Index) (h : i ∈ is) (j : Fin n) :
    Defined (raw d is) (col d terms i j) := by
  obtain ⟨k,hk⟩ := List.getElem?_of_mem h
  unfold col
  rw [← at_row d is k i hk]
  exact term_def _ _

variable (coh : Coherent d) (paint : Index.painted d.color) (full : ∀ c, c ∈ d.colors)
  (unit : ∃ j, terms j = .int 1)
include coh paint full unit

theorem samples :
    ∃ l r, Profile d l r J ∧ ∃ s : ∀ b, Samples d J terms b,
      ∀ b, (s b).Named (raw d (l++r)) := by
  have point (b : C) : ∃ x i, columns d terms b x i ≠ 0 := by
    obtain ⟨x,_,_,e⟩ := paint.1 _ _ J.lt b
    obtain ⟨j,hj⟩ := unit
    refine ⟨⟨x,e⟩,j,?_⟩
    simp only [columns,col,hj,Term.eval,ops,Lean.Grind.Ring.intCast_one]
    exact Lean.Grind.Field.zero_ne_one.symm
  obtain ⟨rows,h⟩ := Classical.axiomOfChoice
    (fun b => Det48.rank (columns d terms b) (point b) (signs d terms coh b))
  obtain ⟨sgn,rank⟩ := Classical.axiomOfChoice h
  obtain ⟨l,r,exterior,ext⟩ := Det48.exterior d.color paint d.colors full
    (fun b => (rows b).length) J
  refine ⟨l,r,⟨paint,full,exterior,coh⟩, ?_⟩
  refine Classical.axiomOfChoice (β := fun b => Samples d J terms b) (r := fun _ s => s.Named (raw d (l++r))) ?_
  intro b
  obtain ⟨L,R,hr,left,right⟩ := ext b
  let V := columns d terms b
  let f := Det48.embed d.color J b
  have data := (rank b).data hr (fun _ _ h => h) (cross d terms coh b)
  have span (i : Slice d J b) : Det48.Span (L.map V) (V (f i)) :=
    (rank b).span L hr.left hr.inc (f i) (fun x hx => hr.before _ hx i)
  refine ⟨⟨_,_,_,_,_,data,span⟩,?_,?_,?_⟩
  · change Defined (raw d (l++r)) (sgn b)
    rcases (rank b).sign with e|e
    · rw [e]; exact one (defined_closed _)
    rw [e]
    simpa [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
      using (defined_closed (raw d (l++r))).int (-1)
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact col_named d terms _ x.val (List.mem_append_left _ (left x hx))
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact col_named d terms _ x.val (List.mem_append_right _ (right x hx))

attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable [DecidableEq C]

theorem frame (iv : P.IVT F) :
    ∃ m, ∃ L : Layout C n m, ∃ a : Fin m → F, L.terms = terms ∧ Works d L a J ∧
    ∃ t, (∀ ys, Increasing ys → J.On (ys.map (copy t))) ∧
      ∃ g N, Reach (model d L a iv t g) N ∧ Minimal N ∧ N.vs.length ≤ m ∧
        ∀ cuts : Nat → Index → Prop, (∀ u i, cuts u i → cuts (u+1) i) →
          (∀ i, i < N.vs.length → Room (cuts i) (cuts (i+1))) →
          (∃ z, ∀ i, i < z → cuts 0 i) → Cell48.Reserved N cuts := by
  obtain ⟨l,r,h,s,names⟩ := samples d J terms coh paint full unit
  exact from_samples d J terms l r h s names iv

omit coh paint full unit in
/-- A successful bounded tuple decodes to one common matrix table for
the empty word, every single column and every ordered same-color pair. -/
theorem recover {m : Nat} (L : Layout C n m) (vs : List F)
    (allColors : ∀ c, c ∈ d.colors)
    (h : ∀ is, J.On is → ∀ p ∈ L.tests d.colors (is.map d.color),
      (swap m true p).holds (ops F) (env (world d (L.tests d.colors)) vs is)) :
    ∃ a : Fin m → F, (∀ j : Fin m, vs[j.val]?.getD 0 = box (a j)) ∧ Works d L a J := by
  have empty : J.On [] := ⟨.nil,by simp⟩
  have base (b : C) := h [] empty (L.inverse b) (List.mem_map.mpr ⟨b,allColors b,rfl⟩)
  obtain ⟨a,ha,_⟩ := (swap_iff _ _ _ _ _).mp (base (d.color J.a))
  have read (is : List Index) (p : Sentence)
      (hp : (swap m true p).holds (ops F) (env (world d (L.tests d.colors)) vs is)) :
      p.holds (ops F) (env (world d (L.tests d.colors)) (List.ofFn a) is) := by
    obtain ⟨b,hb,u⟩ := (swap_iff _ _ _ _ _).mp hp
    have e : a = b := by
      funext j
      exact inj ((show _ = box (a j) from ha j).symm.trans (hb j))
    rwa [e]
  refine ⟨a,ha,fun b => (L.inv_ok b d a _).mp (read _ _ (base b)),?_,?_⟩
  · intro i hi
    exact (L.col_ok _ d a _ i).mp (read _ _ (h [i] ⟨by simp [Increasing],by simp [hi]⟩
      _ (List.mem_singleton.mpr rfl)))
  · intro i j hi hj lt same
    apply (L.grow_ok (d.color i) d a (L.tests d.colors) i j).mp
    apply read
    apply h _ ⟨by simp [Increasing,lt],by simp [hi,hj]⟩
    simp [Layout.tests,Word46.frameTargets,same]

end EH26.Frame.Seed48
