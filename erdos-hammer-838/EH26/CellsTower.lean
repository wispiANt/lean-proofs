module

public import EH26.CellsPacket

/-! Backward choice of a single tower for all marker laws. At stage s
the test depends only on strictly later membership relations. The
auxiliary slots past the end are given a constant false test. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker
open scoped Classical

variable {T U : Tower} {C : Calendar} {G k : Nat}

theorem q_tail (f s : Nat) (e : ∀ i, s ≤ i → T.member i = U.member i)
    (a : Copy) (L : Leaves) (M : Moves) (d : Data) :
    Q C (T.system G) a f s L M d ↔ Q C (U.system G) a f s L M d := by
  induction f generalizing s L M d with
  | zero => rfl
  | succ f ih =>
    have h := ih (s+1) (fun i hi => e i (by omega))
    rw [Q,Q]
    simp only [Tower.system,e s (Nat.le_refl _)] at h ⊢
    simp only [h]

def asks (T : Tower) (s : Nat) (p : Packet C k G) (x : Data) :=
  if s < C.slots then test T s p x else False

theorem asks_tail (s : Nat) (e : ∀ i, s < i → T.member i = U.member i) :
    (asks T s : Packet C k G → Data → Prop) = asks U s := by
  funext p x
  apply propext
  unfold asks
  split
  · obtain ⟨_|a,M⟩ := p
    · rfl
    · exact q_tail _ _ e _ _ _ _
  · rfl

theorem admits (T : Tower) (s : Nat) :
    Nonempty (Partition (Packet C k G) (asks T s)) := by
  apply Partition.exists_of (B:=external _)
  by_cases h : s < C.slots
  · simp only [asks,h,if_true]
    exact test_sa T s
  · simp only [asks,h,if_false]
    exact .fixed _

def Fits (C : Calendar) (k G : Nat) (T : Tower) (s : Nat) :=
  ∃ P : Partition (Packet C k G) (asks T s), T.member s = P.member

private theorem suffix (C : Calendar) (k G m t : Nat) (endAt : t+m = C.slots) :
    ∃ T : Tower, (∀ s, C.slots ≤ s → T.member s = fun _ _ => True) ∧
      ∀ s, t ≤ s → s < C.slots → Fits C k G T s := by
  induction m generalizing t with
  | zero =>
    exact ⟨⟨fun _ _ _ => True,fun _ _ => ⟨zero,trivial⟩,fun _ => .fixed True⟩,
      fun _ _ => rfl,fun _ _ _ => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨T,last,good⟩ := ih (t+1) (by omega)
    let P := Classical.choice (admits (C:=C) (k:=k) (G:=G) T t)
    let U : Tower := {
      member := fun i => if i = t then P.member else T.member i
      total := by
        intro i z
        split
        · exact P.total z
        · exact T.total i z
      regular := by
        intro i
        split
        · exact P.regular
        · exact T.regular i }
    have e : ∀ i, t < i → U.member i = T.member i := by
      intro i hi
      exact if_neg (by omega)
    refine ⟨U,fun i hi => (e i (by omega)).trans (last i hi),fun s hs hi => ?_⟩
    unfold Fits
    rw [asks_tail s (T:=U) (U:=T) (fun i h => e i (by omega))]
    rcases Nat.eq_or_lt_of_le hs with rfl|lt
    · exact ⟨P,if_pos rfl⟩
    · rw [e _ lt]
      exact good _ lt hi

theorem tower (C : Calendar) (k G : Nat) :
    ∃ T : Tower, (∀ s, C.slots ≤ s → T.member s = fun _ _ => True) ∧
      ∀ s < C.slots, Fits C k G T s := by
  obtain ⟨T,last,h⟩ := suffix C k G C.slots 0 (by omega)
  exact ⟨T,last,fun s => h s (Nat.zero_le _)⟩

end EH26.Cells
