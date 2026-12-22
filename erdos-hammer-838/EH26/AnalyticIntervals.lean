module

public import EH26.AnalyticDeficit

/-! For two ordered interval systems, the first tiling [0,1], the
second with gaps, the positive deficits pay for both endpoint errors. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)

variable {X : Type} {l : List X} {u v r s : X → R} {a b : R}

def width (u v : X → R) (x : X) := v x - u x

def missed (u v r s : X → R) (x : X) :=
  width u v x - part ((if v x ≤ s x then v x else s x) - (if u x ≤ r x then r x else u x))

theorem fits (lo : ∀ x ∈ l, b ≤ r x) (hi : ∀ x ∈ l, s x ≤ 1)
    (ord : l.Pairwise (fun x y => s x ≤ r y)) (eb : b ≤ 1) :
    sumR l (width r s) ≤ 1-b := by
  induction l generalizing b with
  | nil => rw [snil]; grind
  | cons x l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp ord
    have := ih p (fun _ h => hi _ (List.mem_cons_of_mem x h)) q (hi _ List.mem_cons_self)
    have := lo x List.mem_cons_self
    rw [scons,width]
    grind

theorem endpoints (tile : Tiles u v l a 1) (lo : ∀ x ∈ l, b ≤ r x)
    (hi : ∀ x ∈ l, s x ≤ 1) (ord : l.Pairwise (fun x y => s x ≤ r y))
    {x} (hx : x ∈ l) :
    r x-u x ≤ deficit l (width u v) (width r s) ∧
    v x-s x ≤ a-b + deficit l (width u v) (width r s) := by
  induction l generalizing a b with
  | nil => contradiction
  | cons z l ih =>
    obtain ⟨rfl,t⟩ := tile
    obtain ⟨p,q⟩ := List.pairwise_cons.mp ord
    have f := fun y hy => hi y (List.mem_cons_of_mem z hy)
    have e := lo z List.mem_cons_self
    have hh := hi z List.mem_cons_self
    have δ := partNN (width u v z - width r s z)
    have g := partGe (width u v z - width r s z)
    rw [show deficit (z::l) (width u v) (width r s) =
      part (width u v z - width r s z) + deficit l (width u v) (width r s) from rfl]
    have n := deficitNN l (width u v) (width r s)
    rw [width,width] at g δ ⊢
    rcases List.mem_cons.mp hx with rfl|m
    · have bound := fits p f q hh
      have tt : sumR l (width u v) = 1-v x := tilesSum t
      have w := deficitNN l (width r s) (width u v)
      have k := swapDeficit l (width u v) (width r s)
      grind
    have := ih t p f q m
    grind

theorem overlap (tile : Tiles u v l 0 1) (lo : ∀ x ∈ l, 0 ≤ r x)
    (hi : ∀ x ∈ l, s x ≤ 1) (ord : l.Pairwise (fun x y => s x ≤ r y))
    {x} (hx : x ∈ l) :
    missed u v r s x ≤ 2*deficit l (width u v) (width r s) := by
  have e := endpoints tile lo hi ord hx
  have n := deficitNN l (width u v) (width r s)
  have k := partGe ((if v x ≤ s x then v x else s x) - (if u x ≤ r x then r x else u x))
  rw [missed,width]
  grind

theorem intervalBound (tile : Tiles u v l 0 1) (lo : ∀ x ∈ l, 0 ≤ r x)
    (hi : ∀ x ∈ l, s x ≤ 1) (ord : l.Pairwise (fun x y => s x ≤ r y))
    (hp : ∀ x ∈ l, UnitWidth (width u v x)) (hq : ∀ x ∈ l, UnitWidth (width r s x))
    {m : Nat} (len : l.length ≤ m) (ha : 1 ≤ a) :
    a * sumR l (missed u v r s) ≤ R.rat (m:Rat) *
      (2*entropy l (width u v) (width u v) + 8*(a*a)*
        (entropy l (width u v) (width r s) - entropy l (width u v) (width u v))) := by
  let δ := deficit l (width u v) (width r s)
  have t : sumR l (width u v) = 1 := by
    have e : sumR l (width u v) = 1-0 := tilesSum tile
    grind
  have h := deficitBound hp hq t (by
    have f := fits lo hi ord (by grind)
    grind) (a:=2*a) (by grind)
  have e : sumR l (missed u v r s) ≤ sumR l (fun _ => 2*δ) :=
    leSum (fun _ hx => overlap tile lo hi ord hx)
  rw [constSum] at e
  have p : 0 ≤ δ := deficitNN _ _ _
  have b := mul_le_mul_of_nonneg_right (castLe (Rat.natCast_le_natCast.mpr len))
    (show 0 ≤ 2*δ by grind)
  have u := mul_le_mul_of_nonneg_left (show sumR l (missed u v r s) ≤ R.rat (m:Rat)*(2*δ)
    by grind) (show 0 ≤ a by grind)
  have v := mul_le_mul_of_nonneg_left h (castNN (a:=m))
  unfold δ at u
  grind

end EH26.Analytic
