module

public import EH26.BandFrame

/-! Complete each discrete monotone path along diagonals. Integer
event positions suffice, including both inclusive counts at a chord.
No choice of a cut time at a tied position is needed. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Geo Splice

structure Path where
  X : Ranks
  Y : Ranks
  mx : Mono X
  my : Mono Y
  top : Nat
  bound : ∀ v t, X v t + Y v t < top

namespace Path
variable (p : Path) (v : Point) (r s : Nat)

def level (t : Rat) := p.X v t + p.Y v t

theorem mono : Mono p.level :=
  fun u a b le => Nat.add_le_add (p.mx u a b le) (p.my u a b le)

def Covers (n : Nat) := ∀ t, min (p.X v t) (r - p.Y v t) ≤ n

open Classical in
noncomputable def cut :=
  if h : ∃ n, p.Covers v r n ∧ ∀ m, p.Covers v r m → n ≤ m then h.choose else 0

theorem spec : p.Covers v r (p.cut v r) ∧ ∀ m, p.Covers v r m → p.cut v r ≤ m := by
  have h := Geo.least (P:=p.Covers v r) ⟨r,fun _ => by omega⟩
  rw [cut,dif_pos h]
  exact h.choose_spec

theorem le : p.cut v r ≤ r := (p.spec v r).2 _ (fun _ => by omega)

theorem step (rs : r ≤ s) :
    p.cut v r ≤ p.cut v s ∧ p.cut v s ≤ p.cut v r + (s-r) := by
  constructor
  · apply (p.spec v r).2
    intro t
    have := (p.spec v s).1 t
    omega
  · apply (p.spec v s).2
    intro t
    have := (p.spec v r).1 t
    omega

theorem left (t : Rat) (h : p.level v t ≤ r) :
    p.X v t ≤ p.cut v r ∧ p.Y v t + p.cut v r ≤ r := by
  unfold level at h
  constructor
  · have := (p.spec v r).1 t
    omega
  · have b : p.cut v r ≤ r-p.Y v t := by
      apply (p.spec v r).2
      intro u
      rcases (Rat.le_total : u ≤ t ∨ t ≤ u) with a|a
      · have := p.mx v u t a
        omega
      · have := p.my v t u a
        omega
    omega

theorem right (t : Rat) (h : r ≤ p.level v t) :
    p.cut v r ≤ p.X v t ∧ r ≤ p.Y v t + p.cut v r := by
  unfold level at h
  constructor
  · apply (p.spec v r).2
    intro u
    rcases (Rat.le_total : u ≤ t ∨ t ≤ u) with a|a
    · have := p.mx v u t a
      omega
    · have := p.my v t u a
      omega
  · have := (p.spec v r).1 t
    omega

end Path
end EH26.Band
