module

public import EH26.BandIncident

/-! Both reversal orders in the dense observation. Every chain of
strict cells lifts to a label chain for arbitrary representatives. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core
open EH25.Opt (cap)
variable {k d : Nat} {F : Frame k d} {x y z : Point} {t i : Nat}

abbrev Cell := Nat × Nat
def Strict (a b : Cell) := a.1 < b.1 ∧ b.2 < a.2

namespace Posterior
variable (P : Posterior F)

noncomputable def square (t i : Nat) (x : Point) : Cell := (P.bin t i x,P.bin t (i+1) x)

def Reversal (F : Frame k d) (i : Nat) (x y : Point) := x.x < y.x ∧ F.edge x y = i

def Separated (t i : Nat) (x y : Point) :=
  Reversal F i x y ∧ P.square t i x ≠ P.square t i y

theorem reverse_trans (hx : x ∈ P.xs) (hy : y ∈ P.xs) (hz : z ∈ P.xs)
    (xy : Reversal F i x y) (yz : Reversal F i y z) : Reversal F i x z := by
  have a := (F.change i x y).mpr xy
  have b := (F.change i y z).mpr yz
  exact (F.change i x z).mp
    ⟨F.trans (P.sub.subset hx) (P.sub.subset hy) (P.sub.subset hz) a.1 b.1,
     F.trans (P.sub.subset hz) (P.sub.subset hy) (P.sub.subset hx) b.2 a.2⟩

theorem directions (ht : 0 < t) (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (xy : Reversal F i x y) :
    P.bin t i x ≤ P.bin t i y ∧ P.bin t (i+1) y ≤ P.bin t (i+1) x := by
  have e := (F.change i x y).mpr xy
  exact ⟨P.monotone hx hy ht e.1,P.monotone hy hx ht e.2⟩

theorem separated_trans (ht : 0 < t) (hx : x ∈ P.xs) (hy : y ∈ P.xs) (hz : z ∈ P.xs)
    (xy : P.Separated t i x y) (yz : P.Separated t i y z) : P.Separated t i x z := by
  refine ⟨P.reverse_trans hx hy hz xy.1 yz.1,?_⟩
  have a := P.directions ht hx hy xy.1
  have b := P.directions ht hy hz yz.1
  have c := xy.2
  simp only [square,ne_eq,Prod.mk.injEq] at c ⊢
  omega

theorem lift (ht : 0 < t) (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (h : Strict (P.square t i x) (P.square t i y)) : P.Separated t i x y := by
  refine ⟨(F.change i x y).mp ⟨P.separated hx hy ht h.1,P.separated hy hx ht h.2⟩,?_⟩
  intro e
  exact Nat.ne_of_lt h.1 (congrArg Prod.fst e)

theorem length_bound {ys : List Point} (hi : i < F.q) (s : ys ⊆ P.xs)
    (pair : ys.Pairwise (Reversal F i)) : ys.length ≤ cap k := by
  have ord : Geo.Ordered ys := pair.imp (fun {_ _} e => e.1)
  have sub := Geo.ordered_sublist (F.valid.sub P.sub).order ord s
  apply F.bounded (sub.trans P.sub) hi
  intro a ha b hb lt
  have r := List.pairwise_iff_getElem.mp pair
  obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp hb
  rcases Nat.lt_trichotomy u v with h|h|h
  · exact (r u v hu hv h).2
  · subst v; grind
  have := (r v u hv hu h).1
  grind

noncomputable def comparable (t i : Nat) (x y : Point) :=
  bit (Strict (P.square t i x) (P.square t i y) ∨ Strict (P.square t i y) (P.square t i x))

theorem dense (ht : 0 < t) (i : Nat) :
    (t:Rat)*P.density i ≤ (t:Rat)*P.double (P.comparable t i) + 4 := by
  have h : P.density i ≤ P.double (fun x y =>
      P.comparable t i x y + P.tie t i x y + P.tie t (i+1) x y) := by
    apply P.double_mono (f:=fun x y => hit F x y i)
    intro x hx y hy
    have a : 0 ≤ P.comparable t i x y := bit_nn _
    have b := P.tie_nn t i x y
    have c := P.tie_nn t (i+1) x y
    by_cases w : x ≠ y ∧ F.edge x y = i
    · rw [hit,bit_yes w]
      by_cases u : P.bin t i x = P.bin t i y
      · rw [tie,bit_yes ⟨w.1,u⟩]; grind
      by_cases v : P.bin t (i+1) x = P.bin t (i+1) y
      · rw [show P.tie t (i+1) x y = 1 from bit_yes ⟨w.1,v⟩]; grind
      have d' : P.comparable t i x y = 1 := by
        apply bit_yes
        rcases F.valid.order.compare (P.sub.subset hx) (P.sub.subset hy) w.1 with l|l
        · have := P.directions ht hx hy (i:=i) ⟨l,w.2⟩
          left; unfold Strict square; dsimp; omega
        have := P.directions ht hy hx (i:=i) ⟨l,(F.symm y x).trans w.2⟩
        right; unfold Strict square; dsimp; omega
      rw [d']; grind
    rw [hit,bit_no w]; grind
  rw [P.double_add,P.double_add] at h
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=t))
  have := P.ties ht i
  have := P.ties ht (i+1)
  grind

end Posterior
end EH26.Band
