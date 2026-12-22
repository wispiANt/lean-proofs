module

public import EH26.LawsDecorate

/-! Produce Local records, including their full boundary pruning
certificates, directly from a surviving decoration. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort.Decoration
open Erdos838.Core EH25.Geo Registers Registers.Process
open EH25.Opt (cap)
variable {X : Type} {k d K C G Z m : Nat} {ρ : Rat} {s : Source X k d} {w : s.Sample}
  {z : s.Cohort w} {i : s.Class w}
  {h : z.Setup G ((k-1)*Z) ρ}
  {l : Tape X k d K ((k-1)*Z)} {b : s.Checks w K ((k-1)*Z) C}
  (a : Decoration i h l b)
  (hd : 0 < d) (small : s.F.q ≤ d) (hz : 0 < Z) (hm : 0 < m)

def history (fit : a.Fits hd hz m) :
    Extract.History ((a.record hd small).population hm
      (Classical.choice ((h.book i).settings hm))) m where
  removed t := (h.cut l b).removed (z.tree i t)
  nonneg t := lost (z.counted i t) _
  pre j t := z.oldH i m ((k-1)*Z) t - z.oldH i m ((s.F.windows hd Z hz).start j) t
  boundaries := by
    intro j hj t
    change ∃ A B : Extract.Pruning ((h.cut l b).removed (z.tree i t)),
      A.blocks.length ≤ cap k ∧ B.blocks.length ≤ cap k ∧
        (if kept i h l b t then Extract.stat k m j ⟨(a.block t).copy.code,a.law t⟩ else 0) -
        (z.oldH i m ((k-1)*Z) t - z.oldH i m ((s.F.windows hd Z hz).start j) t) =
          A.change m - B.change m
    rw [fit j hj t]
    exact z.change i _ _ _ _ _

def build (S : Band.Source k d) (eq : s.F = S.F) (fit : a.Fits hd hz m) :
    Param.Local S hm ρ G Z (2*cap k) (cap k) where
  r := a.record hd small
  a := Classical.choice ((h.book i).settings hm)
  band := z.band i
  inside t := by rw [← eq]; exact z.inside i t
  balanced j hj := by rw [← eq] at hj ⊢; exact h.balance i j hj
  observed t ht := by rw [← eq]; exact a.drawn t ht
  scale := by
    rw [← eq]
    exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))
  width := Nat.le_refl _
  groups := Rat.le_refl
  count := (h.threshold i).paid
  history := a.history hd small hz hm fit
  c := {
    windows := s.F.windows hd Z hz
    H := z.oldH i m
    boundary := by intros; rfl
  }
  size := rfl
  clock := rfl
  pre := by
    intro j hj t
    have e : Setup.idx ((k-1)*Z) j = j := if_pos (List.mem_range.mp hj)
    change z.oldH i m j t = z.oldH i m (Setup.idx ((k-1)*Z) j) t
    rw [e]
  post := by
    intro j hj t
    have e : Setup.idx ((k-1)*Z) j = j := if_pos (List.mem_range.mp hj)
    change z.oldH i m (j+1) t = z.oldH i m (Setup.idx ((k-1)*Z) j+1) t
    rw [e]
  letters j _ := h.letters i j

end EH26.Laws.Source.Cohort.Decoration
