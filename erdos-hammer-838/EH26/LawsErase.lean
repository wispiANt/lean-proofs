module

public import EH26.LawsView

/-! Removing previous draws from a selected transcript, then removing
previous same-band cells on each nontrivial chain. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X A B : Type} [DecidableEq A] [DecidableEq B] {k d : Nat}

theorem forced (xs : List X) (a : X → A) (b : X → B) (x : X) (hx : x ∈ xs)
    (u : ∀ y ∈ xs, a y = a x → b y = b x) :
    prob xs a b x (b x) = 1 := by
  have e : freq xs (pair a b) (a x,b x) = freq xs a (a x) := by
    apply total_eq
    intro y hy
    simp only [pair,Prod.mk.injEq]
    have := u y hy
    split <;> split <;> grind
  rw [prob,e,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (freq_p xs a x hx))]

namespace Source
variable (s : Source X k d) (w : s.Sample)

def compact (r : Bool) (p : Nat → Bool) (i : Nat) (x : X) :=
  ((s.hist i x,s.reveal r i x), (s.prev i p).map fun j => s.cell j x)

def short (r : Bool) (p : Nat → Bool) (i : Nat) (x : Path X) :=
  (s.compact r p i x.1,x.2 i)

def charge (r : Bool) (p : Nat → Bool) (i : Nat) (x : Path X) :=
  prob w.xs (s.key w r p i) (fun y => s.cell i y.1) x (s.cell i x.1)

def ratio (r : Bool) (p : Nat → Bool) (i : Nat) (x : Path X) :=
  Census.mass s.L s.m (pair (s.compact r p i) (s.cell i)) x [i] /
    Census.mass s.L s.m (s.compact r p i) x [i]

theorem reduce (r p) {i : Nat} (hi : i ∈ s.times) {x : Path X} (hx : x ∈ w.xs) :
    s.charge w r p i x = s.ratio r p i x := by
  apply w.posterior s.nd (s.past_sub hi p) (s.compact r p i) _ _ _ hx
  · intro y hy
    simp only [s.key_eq w hy hx,compact,Same,Seen,List.map_inj_left,List.mem_append,
      List.mem_singleton,Prod.mk.injEq]
    grind
  · intro y hy e j hj
    simp only [compact,Prod.mk.injEq,List.map_inj_left] at e
    obtain ⟨m,u,_⟩ := s.prev_mem.mp hj
    exact s.locality j m y hy _ (w.support x hx).1
      (s.refines j m i hi u y hy _ (w.support x hx).1 e.1.1).1 (e.2 _ hj)

theorem erased (r p) {i : Nat} (hi : i ∈ s.times) {x : Path X} (hx : x ∈ w.xs) :
    s.charge w r p i x =
      prob w.xs (s.short r p i) (fun y => s.cell i y.1) x (s.cell i x.1) := by
  rw [s.reduce w r p hi hx]
  symm
  have sub : ([]++[i]).Sublist s.times := by simpa using hi
  apply w.posterior s.nd sub (s.compact r p i) _ _ _ hx
  · intro y _
    simp [short]
  · simp

theorem same_cells {i : Nat} (hi : i ∈ s.times)
    {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs)
    (e : s.Same i x y) (ne : s.cell i x.1 ≠ s.cell i y.1)
    {j : Nat} (hj : j ∈ s.prev i (one (s.band i))) : s.cell j x.1 = s.cell j y.1 := by
  obtain ⟨m,u,v⟩ := s.prev_mem.mp hj
  have b : s.band j = s.band i := of_decide_eq_true v
  by_cases h : s.cell i x.1 < s.cell i y.1
  · obtain ⟨p,q⟩ := s.edge w hi hx hy e h
    exact s.prior j m i hi u b _ (w.support x hx).1 _ (w.support y hy).1 e.1 p q
  · obtain ⟨p,q⟩ := s.edge w hi hy hx ⟨e.1.symm,e.2.symm⟩ (by omega)
    exact (s.prior j m i hi u b _ (w.support y hy).1 _ (w.support x hx).1 e.1.symm p q).symm

theorem single (r : Bool) {i : Nat} (hi : i ∈ s.times) {x : Path X} (hx : x ∈ w.xs) :
    s.charge w r (one (s.band i)) i x =
      prob w.xs (fun y => ((s.event w none i).base y, s.reveal r i y.1))
        (fun y => s.cell i y.1) x (s.cell i x.1) := by
  rw [s.erased w r _ hi hx]
  by_cases other : ∃ z ∈ w.xs, s.Same i z x ∧ s.cell i z.1 ≠ s.cell i x.1
  · obtain ⟨z,hz,ez,nz⟩ := other
    apply congrFun (equal_prob _ _ _ _ x ?_)
    intro y hy
    simp only [short,compact,List.map_inj_left,Prod.mk.injEq,s.base_eq w hy hx,Same]
    refine ⟨fun e => ⟨⟨e.1.1.1,e.2⟩,e.1.1.2⟩,?_⟩
    rintro ⟨⟨h,g⟩,a⟩
    refine ⟨⟨⟨h,a⟩,?_⟩,g⟩
    intro j hj
    by_cases t : s.cell i y.1 = s.cell i x.1
    · have ne : s.cell i y.1 ≠ s.cell i z.1 := by rw [t]; exact Ne.symm nz
      exact (s.same_cells w hi hy hz ⟨h.trans ez.1.symm,g.trans ez.2.symm⟩ ne hj).trans
        (s.same_cells w hi hz hx ez nz hj)
    · exact s.same_cells w hi hy hx ⟨h,g⟩ t hj
  · have c (y) (hy : y ∈ w.xs) (u : s.Same i y x) :
        s.cell i y.1 = s.cell i x.1 := by
      exact Classical.byContradiction (fun n => other ⟨y,hy,u,n⟩)
    rw [forced _ _ _ x hx,forced _ _ _ x hx]
    · intro y hy e
      exact c y hy ((s.base_eq w hy hx none i).mp (congrArg Prod.fst e))
    · intro y hy e
      simp only [short,compact,Prod.mk.injEq] at e
      exact c y hy ⟨e.1.1.1,e.2⟩

end Source
end EH26.Laws
