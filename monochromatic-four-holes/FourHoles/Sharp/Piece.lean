module
public import FourHoles.Sharp.Charge
public import FourHoles.Sharp.Boundary
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n m : Nat} {S A : Finset Point} {a b c : Point} (d : Drawing n)

def Consecutive (S A : Finset Point) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ S, a 0 < p 0 → p 0 < b 0 → p ∈ A

theorem islandSlice (h : Island (d.R ∪ d.B) S) (sub : A ⊆ S) (mid : Consecutive S A)
    (ne : A.Nonempty) : Island (d.R ∪ d.B) A := by
  apply h.trans
  refine ⟨sub,?_⟩
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image A (fun p => p 0) ne
  obtain ⟨b,hb,hi⟩ := Finset.exists_max_image A (fun p => p 0) ne
  intro p hp mem
  have t : a 0 ≤ p 0 ∧ p 0 ≤ b 0 := convexHull_min
    (fun x hx => And.intro (lo x hx) (hi x hx)) (Drawing.horizontal _ _) mem
  rcases t.1.eq_or_lt with l|l
  · rwa [← d.strictX (h.1 (sub ha)) (h.1 hp) l]
  rcases t.2.eq_or_lt with r|r
  · rwa [d.strictX (h.1 hp) (h.1 (sub hb)) r]
  exact mid a ha b hb p hp l r

structure Piece (e : Drawing m) (A : Finset Point) : Prop where
  sub : A ⊆ d.R ∪ d.B
  cov : ∀ p, p ∈ A ↔ ∃ i < m, e.p i = p
  color : ∀ i, i < m → (e.red i ↔ e.p i ∈ d.R)

theorem piece (h : Island (d.R ∪ d.B) A) : ∃ e : Drawing A.card, Piece d e A := by
  have inj : Set.InjOn (fun p : Point => p 0) A := fun _ u _ v => d.strictX (h.1 u) (h.1 v)
  obtain ⟨p,cov,ord⟩ := enumerate _ _ inj
  have eq : A ∩ d.R ∪ A ∩ d.B = A := by
    rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr h.1]
  have gp : GeneralPosition (A ∩ d.R ∪ A ∩ d.B) := by
    rw [eq]
    exact fun T ht => d.gp T (ht.trans h.1)
  let e : Drawing A.card := ⟨p,A ∩ d.R,A ∩ d.B,
    d.disj.mono Finset.inter_subset_right Finset.inter_subset_right,
    by rw [eq]; exact cov,fun a b => ord _ _ a b,gp,h.avoid d.avoids⟩
  refine ⟨e,h.1,cov,?_⟩
  intro i hi
  exact Finset.mem_inter.trans (and_iff_right ((cov _).mpr ⟨i,hi,rfl⟩))

def LowerClosed (S A : Finset Point) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ S, a 0 < p 0 → p 0 < b 0 → Turn a p b → p ∈ A

namespace Piece
variable {d} {e : Drawing m} (u : Piece d e A) {i j k : Nat}
include u
theorem mem (hi : i < m) : e.p i ∈ A := (u.cov _).mpr ⟨i,hi,rfl⟩
theorem atIndex (hi : i < m) : d.index (e.p i) < n ∧ d.p (d.index (e.p i)) = e.p i :=
  d.idx (u.sub (u.mem hi))
theorem less (ij : i < j) (jm : j < m) : d.index (e.p i) < d.index (e.p j) := by
  obtain ⟨a,b⟩ := u.atIndex (ij.trans jm)
  obtain ⟨c,g⟩ := u.atIndex jm
  rw [←d.ordered a c,b,g]
  exact e.sorted ij jm
theorem red (hi : i < m) : d.red (d.index (e.p i)) ↔ e.red i := by
  rw [u.color i hi,Drawing.red,(u.atIndex hi).2]

theorem inherited (cl : LowerClosed (d.R ∪ d.B) A) (hi : i < m) (hj : j < m)
    (t : hidden d (d.index (e.p i)) (d.index (e.p j))) : hidden e i j := by
  obtain ⟨k,a,b,g⟩ := t
  obtain ⟨_,x⟩ := u.atIndex hi
  obtain ⟨r,y⟩ := u.atIndex hj
  have kn := b.trans r
  have l := d.sorted a kn
  have w := d.sorted b r
  unfold Drawing.up at g
  rw [x] at l g
  rw [y] at w g
  obtain ⟨z,hz,eq⟩ := (u.cov _).mp (cl _ (u.mem hi) _ (u.mem hj) _ (d.mem kn) l w g)
  rw [←eq] at l w g
  exact ⟨z,(e.ordered hi hz).mp l,(e.ordered hz hj).mp w,g⟩

theorem bottom (cl : LowerClosed (d.R ∪ d.B) A) (lo : Bottom d) : Bottom e := by
  constructor
  · intro i j a b p q
    exact u.inherited cl (a.trans b) b (lo.pair _ _ (u.less a b) (u.atIndex b).1
      ((u.red (a.trans b)).mpr p) ((u.red b).mpr q))
  · intro i j k a b c p q r t
    have hi := a.trans (b.trans c)
    have hj := b.trans c
    have f := lo.cap _ _ _ (u.less a hj) (u.less b c) (u.atIndex c).1
      (mt (u.red hi).mp p) (mt (u.red hj).mp q) (mt (u.red c).mp r)
    have neg : ¬d.up (d.index (e.p i)) (d.index (e.p j)) (d.index (e.p k)) := by
      rw [Drawing.up,(u.atIndex hi).2,(u.atIndex hj).2,(u.atIndex c).2]
      exact t
    exact (f neg).imp (u.inherited cl hi hj) (u.inherited cl hj c)
end Piece
end FourHoles.CornerGeometry
