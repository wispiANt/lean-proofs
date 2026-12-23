module
public import FourHoles.Sharp.Records
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n o l : Nat} (d : Drawing n)
structure Window (n o l : Nat) : Prop where
  pos : 0 < l
  bound : o+l ≤ n

namespace Window
variable (w : Window n o l)
theorem index (w : Window n o l) {i : Nat} (h : i < l) : o+i < n := by
  have := w.bound
  omega
def within (o l : Nat) (p : Point) := d.p o 0 ≤ p 0 ∧ p 0 ≤ d.p (o+l-1) 0

theorem inside (w : Window n o l) {i : Nat} (h : i < n) :
    within d o l (d.p i) ↔ o ≤ i ∧ i < o+l := by
  have := w.bound
  have := w.pos
  constructor
  · intro t
    constructor
    · exact le_of_not_gt (fun p => (d.sorted p (by omega)).not_ge t.1)
    · exact lt_of_not_ge (fun p => (d.sorted (i := o+l-1) (by omega) h).not_ge t.2)
  · rintro ⟨a,b⟩
    constructor
    · rcases a.eq_or_lt with rfl|t
      · exact le_rfl
      · exact (d.sorted t h).le
    · rcases (show i ≤ o+l-1 by omega).eq_or_lt with t|t
      · rw [t]
      · exact (d.sorted t (by omega)).le

theorem restrict (o l : Nat) :
    ¬ HasHole (d.R.filter (within d o l)) (d.B.filter (within d o l)) := by
  rintro ⟨q,size,col,ext,emp⟩
  have all : ∀ p ∈ q, within d o l p := by
    intro p hp
    rcases col with r|b
    · exact (Finset.mem_filter.mp (r hp)).2
    · exact (Finset.mem_filter.mp (b hp)).2
  apply d.avoids
  refine ⟨q,size,col.imp (fun h => h.trans (Finset.filter_subset _ _))
    (fun h => h.trans (Finset.filter_subset _ _)),ext,?_⟩
  intro p hp mem
  have t : within d o l p := convexHull_min (s := (q : Set Point)) (fun x h => all x h)
    (Drawing.horizontal _ _) mem
  exact emp p (hp.imp (fun r => Finset.mem_filter.mpr ⟨r,t⟩)
    (fun b => Finset.mem_filter.mpr ⟨b,t⟩)) mem

noncomputable def view (w : Window n o l) : Drawing l where
  p i := d.p (o+i)
  R := d.R.filter (within d o l)
  B := d.B.filter (within d o l)
  disj := d.disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  sorted := fun a b => d.sorted (Nat.add_lt_add_left a _) (w.index b)
  gp := fun t sub => d.gp t (sub.trans (Finset.union_subset_union
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  avoids := restrict d o l
  cover := by
    intro p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, ← or_and_right, ← Finset.mem_union, d.cover]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,u⟩
      have := (inside d w hi).mp u
      exact ⟨i-o,by omega,by rw [show o+(i-o) = i by omega]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨o+i,w.index hi,rfl⟩,(inside d w (w.index hi)).mpr (by omega)⟩

theorem redView (w : Window n o l) {i} (hi : i < l) :
    (view d w).red i ↔ d.red (o+i) := by
  change d.p (o+i) ∈ d.R.filter (within d o l) ↔ _
  rw [Finset.mem_filter]
  exact and_iff_left ((inside d w (w.index hi)).mpr (by omega))

theorem hiddenView (w : Window n o l) {i j} (h : hidden d (o+i) (o+j)) :
    hidden (view d w) i j := by
  obtain ⟨k,a,b,u⟩ := h
  refine ⟨k-o,by omega,by omega,?_⟩
  change d.up (o+i) (o+(k-o)) (o+j)
  rwa [show o+(k-o) = k by omega]

theorem bottomView (w : Window n o l) (lo : Bottom d) : Bottom (view d w) := by
  constructor
  · intro i j a b p q
    exact hiddenView d w (lo.pair _ _ (by omega) (w.index b)
      ((redView d w (a.trans b)).mp p) ((redView d w b).mp q))
  · intro i j k a b c p q r t
    have g := lo.cap (o+i) (o+j) (o+k) (by omega) (by omega) (w.index c)
      (mt (redView d w (by omega : i < l)).mpr p) (mt (redView d w (b.trans c)).mpr q)
      (mt (redView d w c).mpr r) t
    exact g.imp (hiddenView d w) (hiddenView d w)
end Window
end FourHoles.CornerGeometry
