module

public import EH26.LawsErase

/-! Synchronizing the scripts for different bands. On an inactive
instant the chain remains hidden and the only branch is the dummy. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)

def record (r : Bool) (i j : Nat) (z : Path X) :=
  ((s.event w (one j) i).past z, s.hist i z.1, s.reveal r i z.1,
    if s.band i = j then z.2 i else 0)
def answer (i j : Nat) (z : Path X) := if s.band i = j then s.cell i z.1 else 0

theorem record_eq (r : Bool) (i j : Nat) {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs) :
    s.record w r i j x = s.record w r i j y ↔
    s.Seen (one j) i x y ∧ s.hist i x.1 = s.hist i y.1 ∧
    s.reveal r i x.1 = s.reveal r i y.1 ∧ (s.band i = j → x.2 i = y.2 i) := by
  by_cases e : s.band i = j <;>
    simp [record,event,code_eq _ _ hx hy,Seen,List.map_inj_left,e]

theorem active (r : Bool) (i : Nat) {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs) :
    s.record w r i (s.band i) x = s.record w r i (s.band i) y ↔
    s.key w r (one (s.band i)) i x = s.key w r (one (s.band i)) i y := by
  rw [s.record_eq w _ _ _ hx hy,s.key_eq w hx hy,Same]
  grind

theorem entry_eq (r : Bool) {i j : Nat} (hi : i ∈ s.times)
    {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs)
    (e : s.record w r i j x = s.record w r i j y) :
    s.entry r x.1 = s.entry r y.1 := by
  cases r with
  | false => rfl
  | true =>
    exact s.sees _ hi _ (w.support x hx).1 _ (w.support y hy).1
      ((s.record_eq w _ _ _ hx hy).mp e).2.2.1

theorem increasing (r : Bool) {i t j : Nat} (hi : i ∈ s.times)
    (ht : t ∈ s.times) (lt : i < t)
    {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs)
    (e : s.record w r t j x = s.record w r t j y) :
    s.record w r i j x = s.record w r i j y ∧ s.answer i j x = s.answer i j y := by
  obtain ⟨p,u,v,_⟩ := (s.record_eq w _ _ _ hx hy).mp e
  obtain ⟨h,g⟩ := s.refines _ hi _ ht lt _ (w.support _ hx).1 _ (w.support _ hy).1 u
  have a (b : s.band i = j) := p i (s.prev_mem.mpr ⟨hi,lt,decide_eq_true b⟩)
  refine ⟨(s.record_eq w _ _ _ hx hy).mpr ⟨?_,h,?_,fun b => (a b).2⟩,?_⟩
  · intro z hz
    obtain ⟨m,n,b⟩ := s.prev_mem.mp hz
    exact p _ (s.prev_mem.mpr ⟨m,Nat.lt_trans n lt,b⟩)
  · cases r
    · rfl
    · exact g v
  · unfold answer
    split
    · rename_i b
      exact (a b).1
    · rfl

theorem crossing (r : Bool) {i j : Nat} (hi : i ∈ s.times)
    {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs)
    (e : s.record w r i j x = s.record w r i j y)
    (lt : s.answer i j x < s.answer i j y) :
    (s.label x.1).x < (s.label y.1).x ∧ s.F.edge (s.label x.1) (s.label y.1) = j := by
  by_cases b : s.band i = j
  · subst j
    have h := ((s.key_eq w hx hy _ _ _).mp ((s.active w _ _ hx hy).mp e)).1.1
    exact s.edge w hi hx hy h (by simpa [answer] using lt)
  · simp [answer,b] at lt

def factor (r : Bool) (x : Path X) (j i : Nat) :=
  if s.band i = j then s.charge w r (one (s.band i)) i x else 1

theorem factor_eq (r : Bool) (i j : Nat) {x : Path X} (hx : x ∈ w.xs) :
    prob w.xs (s.record w r i j) (s.answer i j) x (s.answer i j x) = s.factor w r x j i := by
  unfold factor
  split
  · rename_i e
    subst j
    simp only [answer,if_true,charge]
    rw [equal_prob w.xs (s.record w r i (s.band i)) (s.key w r (one (s.band i)) i)
      _ x (fun _ hy => s.active w r i hy hx)]
    rw [show s.answer i (s.band i) = fun y => s.cell i y.1 by funext y; simp [answer]]
  · rename_i e
    exact forced _ _ _ x hx (fun _ _ _ => by simp [answer,e])

end EH26.Laws.Source
