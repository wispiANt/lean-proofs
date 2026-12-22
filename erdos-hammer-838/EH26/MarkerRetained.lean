module

public import EH26.MarkerPath

/-! Backward induction on the retained branches.
Constancy on the actual piece is needed only at addresses that are
passive after pruning. No common-data predicate is assumed at a split. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

variable {D : Type} {k : Nat} (P : Path D) (C : Calendar) (a : Copy) (S : System D)

namespace Path

/-- The next predicate indexed by the earlier marker list and the
current passive address. This index does not use the successor code. -/
def test (s x : Nat) : D → Prop :=
  Q C S a (C.slots - (s+1)) (s+1) (a.addr C s x) (P.history C a s x)

def Stable :=
  ∀ s < C.slots, ∀ x, a.leaves x → ¬a.Active C s (a.addr C s x) →
    ∀ e, S.member s (P.datum s x) e → ∀ u, S.member s (P.datum s x) u →
      (P.test C a S s x e ↔ P.test C a S s x u)

def Geometry :=
  ∀ x, a.leaves x →
    LegalPlay a.code a.tree x (P.offer x) (S.point (P.datum C.slots x))
      (S.band (P.datum C.slots x) a.group)

variable {P C a S} {x : Nat}

theorem terminal (h : P.Linked C a S) (g : P.Geometry C a S)
    (v : a.Valid C S k) (hx : a.leaves x) :
    Q C S a 0 C.slots (a.addr C C.slots x) (P.history C a C.slots x) (P.datum C.slots x) := by
  rw [Q]
  intro y hy
  rw [← h.shared _ (Nat.le_refl _) x hx y hy,← h.history_eq (Nat.le_refl _) hx hy]
  apply (g y hy.1).replace
  intro t pos
  exact if_pos ⟨C.bound t (v.2.finite _ _ hy.1 pos).1,pos⟩

theorem backward (h : P.Linked C a S) (g : P.Geometry C a S)
    (v : a.Valid C S k) (u : P.Stable C a S) (s f : Nat) (len : s + f = C.slots)
    (hx : a.leaves x) :
    Q C S a f s (a.addr C s x) (P.history C a s x) (P.datum s x) := by
  induction f generalizing s x with
  | zero =>
    have e : s = C.slots := by omega
    subst s
    exact terminal h g v hx
  | succ f ih =>
    have hs : s < C.slots := by omega
    have next : s + 1 + f = C.slots := by omega
    rw [Q]
    constructor
    · intro _
      refine ⟨P.current C a s x,fun y hy => ⟨P.datum (s+1) y,?_,?_⟩⟩
      · rw [← h.shared _ (Nat.le_of_lt hs) x hx y hy]
        exact h.member _ hs y hy.1
      · rw [addr_next hy,h.record_eq hs hx hy]
        exact ih _ next hy.1
    · intro p e m
      suffices P.test C a S s x e by
        unfold test at this
        rwa [show C.slots - (s+1) = f by omega] at this
      apply (u s hs x hx p _ (h.member _ hs x hx) e m).mp
      unfold test
      rw [show C.slots - (s+1) = f by omega,← addr_passive p hx,← passive_history P p hx]
      exact ih _ next hx

theorem ready (h : P.Linked C a S) (g : P.Geometry C a S)
    (v : a.Valid C S k) (u : P.Stable C a S) : a.Ready C S (P.datum 0 0) := by
  have w := backward (x:=0) h g v u 0 C.slots (Nat.zero_add _) (Nat.zero_le _)
  have e : P.history C a 0 0 = blank := by funext t; simp [history]
  rwa [addr_zero,e] at w

end Path

/-- Retained copies with distinct groups and no common used slot.
Their observed marker records may be different. Only the first
entrance datum must be common. -/
structure Retained (k : Nat) (C : Calendar) (S : System D) (d : D)
    (a : Copy) (P : Path D) : Prop where
  valid : a.Valid C S k
  first : P.datum 0 0 = d
  linked : P.Linked C a S
  geometry : P.Geometry C a S
  stable : P.Stable C a S

variable {C S} {d : D}

theorem common {xs : List Copy} (pairs : xs.Pairwise (Compatible C))
    (h : ∀ x ∈ xs, ∃ P, Retained k C S d x P) : Common k (xs.map Copy.code) := by
  refine ⟨D,C,S,d,xs,.rfl,pairs,fun x hx => ?_⟩
  obtain ⟨P,w⟩ := h x hx
  rw [← w.first]
  exact ⟨w.valid,Path.ready w.linked w.geometry w.valid w.stable⟩

end EH26.Geo.Words.Game.Marker
