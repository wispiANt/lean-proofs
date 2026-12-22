module

public import EH26.LawsHeavy

/-! Interface to geometric decoration. All ledger data, counts and
statistics before pruning have already been fixed. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core EH25.Geo Registers Registers.Process
open EH25.Opt Geo.Words.Game Geo.Words.Game.Marker
variable {X : Type} {k d K C G Z m : Nat} {ρ : Rat} {s : Source X k d} {w : s.Sample}
  {z : s.Cohort w} (i : s.Class w)
  (h : z.Setup G ((k-1)*Z) ρ)
  (l : Tape X k d K ((k-1)*Z)) (b : s.Checks w K ((k-1)*Z) C)

def kept (t : z.u.T i) := decide (0 < (live i h l b t).length)

structure Decoration where
  D : Type
  A : Type
  Ω : Type
  system : System D
  R : Marker.Register A Ω system
  H : Marker.Schedule k
  hn : 0 < H.slots
  block : z.u.T i → Blocks H
  law : z.u.T i → Nat → Rat
  valid : ∀ t, kept i h l b t → Law (Extract.letters k) (law t)
  support : ∀ t, kept i h l b t →
    ((Extract.letters k).all fun j => decide (j < (block t).last) || decide (law t j = 0)) = true
  registered : ∀ t, kept i h l b t → ∃ F rep menu, Registered R i.val (block t) F rep menu
  group : ∀ t, kept i h l b t → (block t).group = Param.group s.F.q G (z.band i t)
  forks : ∀ t, kept i h l b t → ∀ a ∈ (block t).copy.slots H.clock, Fork i h l b t a
  drawn : ∀ t, kept i h l b t → ∃ R, s.F.Drawn (z.band i t) (block t).copy R

namespace Decoration
variable {i h l b} (a : Decoration i h l b)
  (hd : 0 < d) (small : s.F.q ≤ d) (hz : 0 < Z) (hm : 0 < m)

def record (hd : 0 < d) (small : s.F.q ≤ d) : Extract.Recorded k where
  T := z.u.T i
  X := Grid X
  D := a.D
  A := a.A
  Ω := a.Ω
  S := a.system
  R := a.R
  i := i.val
  H := a.H
  hn := a.hn
  L := h.book i
  keep := kept i h l b
  block := a.block
  law := a.law
  valid := a.valid
  support := a.support
  observed := a.registered
  names := a.group
  slots t ht j hj := activity i h l b (a.forks t ht j hj)
  scale := (s.F.q:Rat)/d
  positive := div_p (Rat.natCast_pos.mpr s.F.many) (Rat.natCast_pos.mpr hd)
  small := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hd)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd)),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr small

def Fits (hd : 0 < d) (hz : 0 < Z) (m : Nat) :=
  ∀ j < k, ∀ t, (if kept i h l b t then
    Extract.stat k m j ⟨(a.block t).copy.code,a.law t⟩ else 0) =
      z.newH i (h.cut l b) m ((k-1)*Z) t -
      z.newH i (h.cut l b) m ((s.F.windows hd Z hz).start j) t

end Decoration
end EH26.Laws.Source.Cohort
