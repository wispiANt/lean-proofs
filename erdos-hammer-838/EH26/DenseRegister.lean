module

public import EH26.DenseDrawing
public import EH26.LawsWindows

/-! Read the actual passive predicate on a registered branch. It is
a member of the same packet family used to construct the partition. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source
open Geo.Words.Game Geo.Words.Game.Marker

variable {X P : Type} {k d G Z K : Nat} {s : Laws.Source X k d} {w : s.Sample}
    {hz : 0 < Z}

structure Layout (s : Laws.Source X k d) (P : Type) (G : Nat) (hz : 0 < Z)
    (l : Tape X k d K ((k-1)*Z)) where
  A : Album s ((k-1)*Z) P
  U : Cells.Scheme (schedule k Z hz).clock k G
  J : Cells.Plan U P X
  spell : s.Spelling l
  prior : J.prior = A.prior
  out : ∀ x, J.terminal x = terminal s.F G (s.label x)
  naming : ∀ x, ∀ a < (k-1)*Z, J.register.theta ((k-1)*Z) a x = l.letter x a

namespace Layout
variable {l : Tape X k d K ((k-1)*Z)} (L : Layout s P G hz l)
    (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)

abbrev block := L.A.B z i p t G hz
abbrev table := L.A.cells z i p t G hz

def predicate (a x : Nat) :=
  (((L.table z i p t).draw (schedule k Z hz)).path
    (L.J.register.data (schedule k Z hz) (Album.path z i p t))).test
    (schedule k Z hz).clock (L.block z i p t).copy (L.U.tower.system G) a x

def Passive := ∀ a < (k-1)*Z, ∀ x ≤ z.last i p t, ¬(L.block z i p t).Split a x →
  ¬Varies (L.U.tower.system G) a
    (L.J.register.datum ((k-1)*Z) a (Album.path z i p t x)) (L.predicate z i p t a x)

open Classical in
def menu (a x : Nat) :=
  if (L.block z i p t).Split a x then [] else [L.predicate z i p t a x]

theorem registered (hg : 0 < G) (n : 0 < (k-1)*Z)
    (ok : L.A.Nonexceptional z i p t)
    (clear : (L.table z i p t).Clear (L.block z i p t))
    (stable : L.Passive z i p t) :
    Registered L.J.register i.val (L.block z i p t) (L.table z i p t)
      (Album.path z i p t) (L.menu z i p t) := by
  classical
  have g : (L.block z i p t).group < G := Param.group_lt hg _ _
  refine ⟨g,L.A.labels z i p t G hz hg ok,clear,?_,
    Album.revealed z i p t L.A _ l L.spell hz L.prior L.naming,?_,?_,?_⟩
  · exact (L.naming _ _ n).trans ((L.spell.first _ (z.history i p t (Nat.zero_le _))).symm.trans
      (z.entry_class i p t (Nat.zero_le _)))
  · intro x hx
    have v := L.J.installed (Album.path z i p t x)
    simp only [L.out] at v
    exact ⟨v.1,v.2 _ g⟩
  · intro a _ x _ off
    rw [menu,if_neg off]
    exact List.mem_singleton_self _
  · rintro a ha x hx ⟨f,hf,u⟩
    rw [menu] at hf
    split at hf
    · contradiction
    · rename_i e
      rw [List.mem_singleton] at hf
      subst f
      exact stable _ ha _ hx e u

end Layout
end EH26.Dense
