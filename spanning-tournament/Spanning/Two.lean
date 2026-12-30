module

public import Spanning.Refine
public import Spanning.Gap

@[expose] public section
namespace Spanning
variable {n : Nat} {T D : Digraph n} {s : List (Fin n)} {A : Fin n → Prop}

/-- If all cross arcs point into A, every available exit must end at
a vertex with no successor on the opposite side. -/
private theorem forced_end (m : Minimum T D) (hs : s.length < 2)
    (cut : ∀ a b, a ∉ s → b ∉ s → A a → ¬ A b → T b a)
    (pred : ∀ a, a ∉ s → A a → ∃ z, z ∉ s ∧ A z ∧ T z a)
    {x y : Fin n} (hx : x ∉ s) (ax : A x) (hy : y ∉ s) (ay : ¬ A y) (e : D x y)
    (w : Fin n) (hw : w ∉ s) (aw : ¬ A w) : ¬ T y w := by
  intro yw
  obtain ⟨z,hz,az,zx⟩ := pred x hx ax
  have gap := cut_gap m.1 hs cut hx ax hy ay hz az zx hw aw yw
  have flex : Flex T D y x := ⟨cut x y hx hy ax ay,e⟩
  have := reachable_bound m (.step (.refl (by simp)) flex (by simp))
  omega

/-- A 3-strong host supplies two distinct exit heads even after one deletion.
In a tournament they cannot both lack an outgoing arc on their own side. -/
theorem minimum_two (hn : 5 ≤ n) (d : Semicomplete D)
    (h : Strong D 3) (m : Minimum T D) : Strong T 2 := by
  have deg := minimum_semidegree (k := 2) (by decide) hn d h m
  refine strong_iff_cuts.mpr ⟨by omega,?_⟩
  intro s nd hs
  apply Classical.byContradiction
  intro bad
  obtain ⟨A,⟨a,ha,aa⟩,⟨b,hb,ab⟩,cut,pred⟩ :=
    refine_sink m.1 (fun v => (deg v).2) hs bad
  obtain ⟨x,y,hx,hy,ax,ay,e⟩ := (strong_iff_cuts.mp h).2 s nd (by omega) A a b ha hb aa ab
  have other : ∃ w, w ∉ s ∧ ¬ A w ∧ w ≠ y := by
    apply Classical.byContradiction
    intro no
    classical
    let P := (List.finRange n).filter fun z => decide (T z y)
    have np : P.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    have sub : P ⊆ s := by
      intro z hz
      have zy : T z y := of_decide_eq_true (List.mem_filter.mp hz).2
      apply Classical.byContradiction
      intro out
      have az : ¬ A z := fun az => m.1.2 z y zy (cut z y out hy az ay)
      exact no ⟨z,out,az,fun eq => m.1.1.1 y (eq ▸ zy)⟩
    have le := np.length_le_of_subset sub
    have ge : 2 ≤ P.length := by
      have := (deg y).1
      rwa [indeg_eq_filter] at this
    omega
  obtain ⟨w,hw,aw,wy⟩ := other
  obtain ⟨u,v,hu,hv,au,av,f⟩ := (strong_iff_cuts.mp h).2 (y :: s)
    (List.nodup_cons.mpr ⟨hy,nd⟩) (by simp; omega) A a w
    (by simp [ha]; grind) (by simp [wy,hw]) aa aw
  simp only [List.mem_cons,not_or] at hu hv
  exact (m.1.1.2 v y hv.1).elim
    (forced_end m hs cut pred hu.2 au hv.2 av f y hy ay)
    (forced_end m hs cut pred hx ax hy ay e v hv.2 av)

theorem bangJensenJordan_two (hn : 5 ≤ n) (d : Semicomplete D) (h : Strong D 3) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 2 := by
  obtain ⟨T,m⟩ := exists_minimum d
  exact ⟨T,m.1,m.2.1,minimum_two hn d h m⟩

end Spanning
