module

public import EH26.Calendar82
public import EH26.Scale82

/-! Flat families. A type is flat if each child block at each
substage can be given one rational point such that the sign of every triple
x < y < z compares the secant slope at the separation of x and y with the
slope at the separation of y and z. A stage may be divided into m substages.
Such a certificate is a finite rational table. Every flat family is marked,
with a direct strategy and no use of valuations, moving frames or option
tables. -/

@[expose] public section
namespace EH26.Flat82
open EH26.Geo.Words.Game Erdos838.Geometry
open EH25.Opt (Code Family cap)

/-- The point of the child of x at substage j. -/
def spot (a : Code) (f : Nat → Nat) (T : Nat → Nat → Point) (j x : Nat) : Point :=
  T j ((fine a f).block (j-1) x)

/-- The slope between the children which separate x from y. -/
def secant (a : Code) (f : Nat → Nat) (T : Nat → Nat → Point) (x y : Nat) : Rat :=
  slope (spot a f T ((fine a f).edge x y) x) (spot a f T ((fine a f).edge x y) y)

structure Flat (m : Nat) (a : Code) (f : Nat → Nat) (T : Nat → Nat → Point) : Prop where
  cut : ∀ i < a.last, f i/m = a.cut i
  right : ∀ y ≤ a.last, ∀ x < y,
    (spot a f T ((fine a f).edge x y) x).x < (spot a f T ((fine a f).edge x y) y).x
  up : ∀ z ≤ a.last, ∀ y < z, ∀ x < y, a.sign x y z = true → secant a f T x y < secant a f T y z
  down : ∀ z ≤ a.last, ∀ y < z, ∀ x < y, a.sign x y z = false → secant a f T y z < secant a f T x y

/-- One common number m of substages for the whole family. -/
def FlatFamily (u : Family) : Prop :=
  ∃ m, 0 < m ∧ ∀ a ∈ u.types, ∃ f T, Flat m a f T

section Copies
variable {k c m : Nat} {A : Nat → Code} {F : Nat → Nat → Nat} {T : Nat → Nat → Nat → Point}

theorem win_of_flat (hm : 0 < m) (legal : ∀ r < c, (A r).Legal k (cap k))
    (h : ∀ r < c, Flat m (A r) (F r) (T r)) : Nonempty (Win k c A) := by
  have sp : ∀ r < c, Calendar82.Split k m (A r) (F r) := fun r hr => ⟨legal r hr,(h r hr).cut⟩
  let g := Calendar82.arena hm sp
  let I := fun r t v => T r (Calendar82.sub k c m t) (v-1)
  have ends {r t x y : Nat} (P : Pair g r t x y) :
      I r t (g.tree r t x) = spot (A r) (F r) (T r) ((fine (A r) (F r)).edge x y) x ∧
      I r t (g.tree r t y) = spot (A r) (F r) (T r) ((fine (A r) (F r)).edge x y) y := by
    obtain ⟨e,ex,ey⟩ := Calendar82.substage P.2.1 P.2.2.2.1 P.2.2.2.2
    constructor
    · change T r _ (Calendar82.tree k c m A F r t x-1) = _
      rw [ex,e]; rfl
    · change T r _ (Calendar82.tree k c m A F r t y-1) = _
      rw [ey,e]; rfl
  have slopes {r t x y : Nat} (P : Pair g r t x y) :
      rise g I r t x y = secant (A r) (F r) (T r) x y := by
    unfold rise
    rw [(ends P).1,(ends P).2]
    rfl
  have ideal : Ideal g I := by
    constructor
    · intro r t x y P
      rw [(ends P).1,(ends P).2]
      exact (h r P.1).right y P.2.2.1 x P.2.1
    · intro r s t x y z P Q e
      rw [slopes P,slopes Q]
      exact (h r P.1).up z Q.2.2.1 y Q.2.1 x P.2.1 e
    · intro r s t x y z P Q e
      rw [slopes P,slopes Q]
      exact (h r P.1).down z Q.2.2.1 y Q.2.1 x P.2.1 e
  exact ideal.win
end Copies

/-- Flat families are marked at every positive multiplicity. -/
theorem marked {u : Family} (legal : ∀ a ∈ u.types, a.Legal u.k (cap u.k))
    (h : FlatFamily u) : Marked u := by
  obtain ⟨m,hm,cert⟩ := h
  have total : ∀ a : Code, ∃ p : (Nat → Nat) × (Nat → Nat → Point),
      a ∈ u.types → Flat m a p.1 p.2 := by
    intro a
    by_cases ha : a ∈ u.types
    · obtain ⟨f,T,q⟩ := cert a ha
      exact ⟨(f,T),fun _ => q⟩
    · exact ⟨(fun _ => 0,fun _ _ => ⟨0,0⟩),fun p => absurd p ha⟩
  obtain ⟨C,hC⟩ := Classical.axiomOfChoice total
  intro N _
  let L := (List.replicate N u.types).flatten
  let A := fun r => L.getD r ⟨0,fun _ => 0,fun _ _ _ => false⟩
  have get (r : Nat) (hr : r < L.length) : A r = L[r] := by
    simp only [A,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]
  have mem (r : Nat) (hr : r < L.length) : A r ∈ u.types := by
    rw [get r hr]
    obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp (List.getElem_mem hr)
    rwa [(List.mem_replicate.mp hl).2] at ha
  refine ⟨L.length,A,?_,win_of_flat hm (F:=fun r => (C (A r)).1) (T:=fun r => (C (A r)).2)
    (fun r hr => legal _ (mem r hr)) (fun r hr => hC _ (mem r hr))⟩
  have e : (List.range L.length).map A = L := by
    apply List.ext_getElem
    · simp
    · intro r _ hr
      rw [List.getElem_map,List.getElem_range,get r hr]
  rw [e]

theorem legal_all {k : Nat} {u : Family} (h : u ∈ Family.all k) :
    ∀ a ∈ u.types, a.Legal u.k (cap u.k) := by
  obtain ⟨rfl,s,_⟩ := (Family.all_iff _ _).mp h
  exact fun a ha => ((Code.codes_iff _ _ _).mp (s.subset ha)).1

end EH26.Flat82
