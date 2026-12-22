module

public import EH26.BandBuild

/-! Each cut defines a strict total order. Pick a local separating
time at each point. A triangle of comparisons would persist at the
median of its three local times. -/

@[expose] public section
namespace EH26.Band.Frame
open Erdos838.Geometry Geo EH25.Geo.Separation

variable {k d : Nat} (F : Frame k d) {a b c : Point} {i : Nat}

def Precedes (i : Nat) (a b : Point) :=
  (a.x < b.x ∧ i ≤ F.edge a b) ∨ (b.x < a.x ∧ F.edge a b < i)

theorem change (i : Nat) (a b : Point) :
    F.Precedes i a b ∧ F.Precedes (i+1) b a ↔ a.x < b.x ∧ F.edge a b = i := by
  unfold Precedes
  rw [F.symm b a]
  grind

theorem flip (i : Nat) (a b : Point) (ne : a.x ≠ b.x) :
    F.Precedes i a b ↔ ¬ F.Precedes i b a := by
  unfold Precedes
  rw [F.symm b a]
  grind

theorem distinct {xs : List Point} (o : Ordered xs)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) : a.x ≠ b.x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨l,t⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp ha with rfl|ha'
    · have := l b ((List.mem_cons.mp hb).resolve_left ne.symm)
      grind
    rcases List.mem_cons.mp hb with rfl|hb
    · have := l a ha'; grind
    exact ih t ha' hb

theorem total (ha : a ∈ F.pts) (hb : b ∈ F.pts) (ne : a ≠ b) (i : Nat) :
    F.Precedes i a b ∨ F.Precedes i b a := by
  rw [F.flip _ _ _ (distinct F.valid.order ha hb ne)]
  exact Classical.or_iff_not_imp_left.mpr (fun h => Classical.byContradiction h)

def Cut (i : Nat) (a : Point) (t : Rat) :=
  ∀ b ∈ F.pts, a.x ≠ b.x →
    (F.edge a b < i → -slope a b < t) ∧ (i ≤ F.edge a b → t < -slope a b)

theorem cut_exists (ha : a ∈ F.pts) (i : Nat) : ∃ t, F.Cut i a t := by
  let f := fun b => -slope a b
  let L := F.pts.filter fun b => decide (a.x ≠ b.x ∧ F.edge a b < i)
  let U := F.pts.filter fun b => decide (a.x ≠ b.x ∧ i ≤ F.edge a b)
  have ord : ∀ l ∈ L.map f, ∀ u ∈ U.map f, l < u := by
    intro l hl u hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    simp only [L,U,List.mem_filter,decide_eq_true_eq] at hb hc
    have := F.slopes a ha b hb.1 c hc.1 hb.2.1 hc.2.1 (by omega)
    unfold f
    grind
  obtain ⟨t,l,u,_⟩ := EH25.Geo.Separation.gap _ _ [] ord
  refine ⟨t,fun b hb ne => ⟨fun h => l _ ?_,fun h => u _ ?_⟩⟩
  · exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ⟨ne,h⟩⟩,rfl⟩
  · exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ⟨ne,h⟩⟩,rfl⟩

private theorem geometry {t : Rat} (h : F.Precedes i a b)
    (e : (F.edge a b < i → -slope a b < t) ∧ (i ≤ F.edge a b → t < -slope a b)) :
    value b t < value a t := by
  have z : b.x-a.x ≠ 0 := by unfold Precedes at h; grind
  have y : slope a b * (b.x-a.x) = b.y-a.y := Rat.div_mul_cancel z
  unfold value
  rcases h with ⟨l,h⟩|⟨l,h⟩
  · have := Rat.mul_pos (show 0 < -slope a b - t by have := e.2 h; grind)
      (show 0 < b.x-a.x by grind)
    grind
  · have := Rat.mul_pos (show 0 < t + slope a b by have := e.1 h; grind)
      (show 0 < a.x-b.x by grind)
    grind

noncomputable def clock (i : Nat) (a : Point) : Rat := by
  classical
  exact if h : a ∈ F.pts then (F.cut_exists h i).choose else 0

theorem both (ha : a ∈ F.pts) (hb : b ∈ F.pts) (h : F.Precedes i a b) :
    value b (F.clock i a) < value a (F.clock i a) ∧
    value b (F.clock i b) < value a (F.clock i b) := by
  have ne : a.x ≠ b.x := by unfold Precedes at h; grind
  rw [clock,clock,dif_pos ha,dif_pos hb]
  refine ⟨F.geometry h ((F.cut_exists ha i).choose_spec b hb ne),F.geometry h ?_⟩
  rw [F.symm,slope_symm]
  exact (F.cut_exists hb i).choose_spec a ha (Ne.symm ne)

theorem trans (ha : a ∈ F.pts) (hb : b ∈ F.pts) (hc : c ∈ F.pts)
    (ab : F.Precedes i a b) (bc : F.Precedes i b c) : F.Precedes i a c := by
  have ne : a ≠ c := by
    intro e
    subst c
    exact (F.flip i a b (by unfold Precedes at ab; grind)).mp ab bc
  rcases F.total ha hc ne i with ac|ca
  · exact ac
  obtain ⟨x,y⟩ := F.both ha hb ab
  obtain ⟨z,u⟩ := F.both hb hc bc
  obtain ⟨v,w⟩ := F.both hc ha ca
  have med (a b c : Rat) :
      ((a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a)) ∨
      ((b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b)) ∨
      ((c ≤ b ∧ b ≤ a) ∨ (a ≤ b ∧ b ≤ c)) := by grind
  rcases med (F.clock i a) (F.clock i b) (F.clock i c) with e|e|e
  · have := middle _ _ _ _ _ x y e; grind
  · have := middle _ _ _ _ _ z u e; grind
  · have := middle _ _ _ _ _ v w e; grind

theorem separate {L U : List Point} (l : L ⊆ F.pts) (u : U ⊆ F.pts)
    (ord : ∀ a ∈ L, ∀ b ∈ U, F.Precedes i a b) :
    ∃ t h, (∀ a ∈ L, h < value a t) ∧ (∀ b ∈ U, value b t < h) :=
  prefix_line L U id (F.clock i) (fun a ha b hb => F.both (l ha) (u hb) (ord a ha b hb))

end EH26.Band.Frame
