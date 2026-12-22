module

public import EH26.CellsNames

/-! Total terminal reading. Invalid interval arrays default to a single
fixed separated array. The validity condition is semialgebraic. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni Geo.Words.Game Geo.RealPlane
open Geo.Words.Game.Render
open scoped Classical

def Valid (G : Nat) (d : Data) :=
  (∀ i < G, d 1 i 0 < d 1 i 1) ∧
  (∀ j < G, ∀ i < j, d 1 i 1 < d 1 j 0)

theorem valid_sa (G : Nat) : SA Pixels (Valid G) := by
  have a (i j) : Alg Pixels (fun d => d 1 i j) := .coord (.atIndex ..)
  exact (SA.range G (p:=fun i (d : Data) => d 1 i 0 < d 1 i 1)
    (fun i _ => .lt (a i 0) (a i 1))).both
    (SA.range G (p:=fun j (d : Data) => ∀ i < j, d 1 i 1 < d 1 j 0)
      (fun j _ => SA.range j (p:=fun i (d : Data) => d 1 i 1 < d 1 j 0)
        (fun i _ => .lt (a i 1) (a j 0))))

def standard : Data := fun _ i j => R.rat (2*(i:Rat)+j)

theorem valid_standard (G : Nat) : Valid G standard := by
  constructor
  · intro i _
    rw [standard,standard,R.lt_rat]; grind
  · intro j _ i h
    have k := Rat.natCast_le_natCast.mpr (show i+1 ≤ j from h)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at k
    rw [standard,standard,R.lt_rat]; grind

def chooseData (G : Nat) (d : Data) := if Valid G d then d else standard

theorem valid_chosen (G : Nat) (d : Data) : Valid G (chooseData G d) := by
  unfold chooseData
  split
  · assumption
  · exact valid_standard _

def pin (d : Data) : Render.XY Name := (present (d 0 0 0),present (d 0 0 1))

def gap (d : Data) (i : Nat) : Render.XY Name := (present (d 1 i 0),present (d 1 i 1))

theorem present_lt {a b : R} (h : a < b) : Render.ops.lt (present a) (present b) := by
  change value (present a) < value (present b)
  rw [value_present,value_present]
  exact h

def bands (G : Nat) (d : Data) (i : Nat) : Interval :=
  if h : i < G then
    interval (gap (chooseData G d) i) (present_lt ((valid_chosen G d).1 i h))
  else fallback

theorem gap_band {i G : Nat} (h : i < G) (d : Data) :
    endpoints (bands G d i) = gap (chooseData G d) i := by
  rw [bands,dif_pos h]; rfl

theorem bands_apart (G : Nat) (d : Data) (i j : Nat) (h : i < j) (k : j < G) :
    Pos (fun n => ((bands G d j).atN n).lo - ((bands G d i).atN n).hi) := by
  change Render.ops.lt (endpoints (bands G d i)).2 (endpoints (bands G d j)).1
  rw [gap_band k,gap_band (Nat.lt_trans h k)]
  exact present_lt ((valid_chosen G d).2 j k i h)

open Erdos838.Geometry Erdos838.Extraction.Plane

def store (p : Point) (b : Nat → Band) : Data
  | 0, _, j => R.rat (if j = 0 then p.x else p.y)
  | _+1, i, j => R.rat (if j = 0 then (b i).lo else (b i).hi)

theorem point_store (p : Point) (b : Nat → Band) :
    pt (pin (store p b)) = embed p := by
  simp only [pin,store,present_rat]
  rfl

theorem band_store {G : Nat} (p : Point) (b : Nat → Band)
    (nonempty : ∀ i < G, (b i).lo < (b i).hi)
    (apart : ∀ i j, i < j → j < G → (b i).hi < (b j).lo)
    (i : Nat) (hi : i < G) :
    bands G (store p b) i = Marker.constantBand (b i) (nonempty i hi) := by
  have good : Valid G (store p b) := by
    constructor
    · intro j hj; exact (R.lt_rat _ _).mpr (nonempty j hj)
    · intro j hj k hk; exact (R.lt_rat _ _).mpr (apart _ _ hk hj)
  have e := gap_band hi (store p b)
  rw [chooseData,if_pos good] at e
  have ep : endpoints (bands G (store p b) i) = endpoints (Marker.constantBand (b i) (nonempty i hi)) := by
    rw [e]
    simp only [gap,store,present_rat]
    rfl
  suffices ∀ I J : Interval, endpoints I = endpoints J → I = J from this _ _ ep
  rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ h
  simp only [endpoints,Prod.mk.injEq,Subtype.mk.injEq] at h
  have e : a = b := by
    funext n
    have l := congrFun h.1 n
    have r := congrFun h.2 n
    change Band.mk (a n).lo (a n).hi = Band.mk (b n).lo (b n).hi
    rw [l,r]
  subst b; rfl

end EH26.Cells
