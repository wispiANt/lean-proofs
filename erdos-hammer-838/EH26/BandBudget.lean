module

public import EH26.BandEdge

/-! The coordinate budgets. Charge one bin for each
coordinate, with no need for extra jump errors. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry EH25.Geo.Cutting Geo Geo.Words

namespace Grid
variable (G : Grid) (v : Point) (i : Nat)

noncomputable def origin (s : Bool) (r : Nat) :=
  if s then G.time r - G.base v r else G.base v r

theorem split (r : Nat) : G.origin v true r + G.origin v false r = G.time r := by
  have := G.p.le v (G.time r)
  have := (G.fits v r).1
  simp only [origin,if_true,Bool.false_eq_true,if_false]
  omega

theorem near (r : Nat) : G.origin v false r ≤ G.p.cut v (G.time r) ∧
    G.p.cut v (G.time r) ≤ G.origin v false r + G.w :=
  ⟨(G.fits v r).1,Nat.le_of_lt (G.fits v r).2⟩

noncomputable def charge (s : Bool) :=
  G.origin v s (i+1) + G.w - G.origin v s i

theorem pay (s : Bool) : G.charge v i s + G.origin v s i = G.origin v s (i+1) + G.w := by
  apply Nat.sub_add_cancel
  have a := G.near v i
  have b := G.near v (i+1)
  have c := G.split v i
  have d := G.split v (i+1)
  have e := G.advance i
  have f := G.p.step v _ _ e.1
  cases s <;> omega

theorem combined : G.charge v i true + G.charge v i false + G.time i = G.time (i+1) + 2*G.w := by
  have := G.pay v i true
  have := G.pay v i false
  have := G.split v i
  have := G.split v (i+1)
  omega

theorem localBound : G.charge v i true + G.charge v i false ≤ (2*G.m^3+2)*G.w := by
  have a := G.combined v i
  have b := (G.advance i).2
  rw [Nat.add_mul]
  unfold stride span at b
  omega

/-- Potential of an endpoint of a chord of band i, measured from
the lower cap rank or, for cups, from the upper reflected rank. -/
noncomputable def pot (s : Bool) (u : Point) (a : Rat) :=
  if s then G.origin v true (i+1) - G.p.Y u (-a)
  else G.p.X u (-a) - G.origin v false i

theorem monotone_pot (s : Bool) (u : Point) {a b : Rat} (h : Turns (dir s) a b) :
    G.pot v i s u a ≤ G.pot v i s u b := by
  cases s
  · have ab : b < a := h
    exact Nat.sub_le_sub_right (G.p.mx u (-a) (-b) (by grind)) _
  · have ab : a < b := h
    exact Nat.sub_le_sub_left (G.p.my u (-b) (-a) (by grind)) _

namespace Placed
variable {G : Grid} {ys : List Point} {gap : Point → Point → Nat} (P : G.Placed ys gap)
include P

theorem window {v : Point} (hv : v ∈ ys) {i : Nat} {u : Point} (hu : u ∈ ys)
    {t : Rat} (ble : G.index u t = i) :
    (G.origin v false i ≤ G.p.X u t ∧ G.p.X u t ≤ G.origin v false (i+1) + G.w) ∧
    (G.origin v true i ≤ G.p.Y u t + G.w ∧ G.p.Y u t ≤ G.origin v true (i+1)) := by
  obtain ⟨l,h⟩ := G.bounds ble
  have a := G.p.right u _ t l
  have b := G.p.left u _ t (Nat.le_of_lt h)
  have c := G.fits u i
  have d := G.fits u (i+1)
  have hi : i < G.q := ble ▸ G.inside u t
  rw [P.same u hu v hv i (by omega)] at c
  rw [P.same u hu v hv (i+1) hi] at d
  simp only [origin,if_true,Bool.false_eq_true,if_false]
  omega

theorem step {v : Point} (hv : v ∈ ys) {i : Nat} (s : Bool)
    {a b : Point} (ha : a ∈ ys) (hb : b ∈ ys) (lt : a.x < b.x) (e : G.edge a b = i) :
    G.pot v i s a (slope a b) + gap a b ≤ G.pot v i s b (slope a b) ∧
    G.pot v i s b (slope a b) ≤ G.charge v i s := by
  rw [P.incident ha hb (Rat.ne_of_lt lt)] at e
  have l := P.window hv ha e
  have h := P.window hv hb ((P.sync ha hb lt).symm.trans e)
  have c := P.cross a ha b hb lt
  have q := G.pay v i s
  cases s <;> simp only [pot,if_true,Bool.false_eq_true,if_false] <;> omega

theorem run {v : Point} (hv : v ∈ ys) {i : Nat} {s : Bool} {a b : Point} {zs : List Point}
    (sub : (a::b::zs) ⊆ ys) (ord : Ordered (a::b::zs)) (same : InBand G.edge i (a::b::zs))
    (hom : Homogeneous (a::b::zs) (dir s)) :
    G.pot v i s a (slope a b) + sumGap gap (a::b::zs) ≤ G.charge v i s := by
  induction zs generalizing a b with
  | nil =>
    have lt := (List.pairwise_cons.mp ord).1 b (by simp)
    have e := P.step hv s (sub (by simp)) (sub (by simp)) lt (same a (by simp) b (by simp) lt)
    simp only [sumGap]
    omega
  | cons c zs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have ab := first b (by simp)
    have bc := (List.pairwise_cons.mp tail).1 c (by simp)
    have t : (b::c::zs) ⊆ a::b::c::zs := fun _ h => List.mem_cons_of_mem _ h
    have h := ih (fun _ h => sub (t h)) tail
      (fun u hu w hw => same u (t hu) w (t hw)) (hom_sub hom t)
    have e := P.step hv s (sub (by simp)) (sub (by simp)) ab (same a (by simp) b (by simp) ab)
    have m := G.monotone_pot v i s b (hom a (by simp) b (by simp) c (by simp) ab bc)
    rw [sumGap]
    omega

theorem runs {v : Point} (hv : v ∈ ys) (i : Nat) (s : Bool) (xs : List Point)
    (sub : xs ⊆ ys) (ord : Ordered xs) (same : InBand G.edge i xs) (hom : Homogeneous xs (dir s)) :
    sumGap gap xs ≤ G.charge v i s := by
  match xs with
  | [] | [_] => exact Nat.zero_le _
  | _::_::_ =>
    have := P.run hv sub ord same hom
    omega

end Placed
end Grid
end EH26.Band
