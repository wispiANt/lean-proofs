module

public import EH26.LawsBalance
public import EH26.LawsPrices

/-! Only the ratios conditional on previous cells appear in the
remaining noise inequality. The full transcript order is proved. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)
  {D : Nat → X → Rat}

theorem noise_eq (c : s.Calibrated D) (a : List Nat) {i : Nat} (hi : i ∈ s.times) :
    (s.event w (pick a) i).noise w.xs =
    (prod w.xs (s.ratio false (pick a) i)) / prod w.xs (fun z => D i z.1) := by
  unfold Exposure.noise gain like
  congr 1
  · apply prod_eq
    intro x hx
    rw [← s.reduce w false _ hi hx]
    exact congrFun (equal_prob _ _ _ _ x (fun y hy => by
      rw [s.key_eq w hy hx]
      change (s.event w (pick a) i).before y = (s.event w (pick a) i).before x ↔ _
      rw [s.before_eq w hy hx]
      simp [reveal])) _
  · exact prod_eq _ _ _ (fun _ hx => s.old_price w c hi hx)

def noise (D : Nat → X → Rat) (h : Nat) :=
  prod (selections s.F.q h) fun a =>
    prod (s.chosen a) fun i =>
      prod w.xs (s.ratio false (pick a) i) / prod w.xs (fun z => D i z.1)

theorem family_noise (c : s.Calibrated D) (h : Nat) :
    prod (s.family w h).flatten (fun e => e.noise w.xs) = s.noise w D h := by
  rw [family,prod_flatten,prod_map]
  apply prod_eq
  intro a _
  rw [listing,prod_map]
  exact prod_eq _ _ _ (fun i hi => s.noise_eq w c a (List.mem_filter.mp hi).1)

structure Width where
  names : List Nat
  nd : names.Nodup
  short : names.length ≤ d
  cover : ∀ x, Occurs s.L x → s.full x ∈ names

def Quiet (D : Nat → X → Rat) (h : Nat) :=
  s.noise w D h ≤ ((2:Rat)^w.xs.length)^(size s.F.q h)

theorem rate (h : Nat) :
    size (s.F.q-1) h * s.F.q = size s.F.q (h+1) * (h+1) := by
  have p := s.F.many
  generalize s.F.q = q at *
  cases q with
  | zero => contradiction
  | succ q => rw [Nat.mul_comm,Nat.mul_comm _ (h+1),Nat.succ_sub_one,size_eq]

def sampling (c : s.Calibrated D) (b : s.Width) {h : Nat}
    (large : (Cells.Grid.logL d)^2 ≤ h+1) (small : s.Quiet w D (h+1)) :
    Param.Sampling (s.ledger w) (size (s.F.q-1) h) s.F.q d where
  register x := s.full x.1
  names := b.names
  nd := b.nd
  covers _ hx := b.cover _ (w.support _ hx).1
  many := List.length_pos_of_mem (b.cover _ (w.support _
    (List.getElem_mem (l:=w.xs) w.pos)).1)
  family := s.family w (h+1)
  ordered := by
    intro es he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact s.ordered w a
  read := by
    intro es he e u x hx y hy f
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
    exact s.reads i (List.mem_filter.mp hi).1 _ (w.support _ hx).1 _ (w.support _ hy).1 f
  balanced := s.balance w h
  noise := by
    change prod (s.family w (h+1)).flatten (fun e => e.noise w.xs) ≤ _
    rw [s.family_noise w c,family,List.length_map]
    exact small
  short := b.short
  manyBands := by
    rw [family,List.length_map,s.rate]
    exact Nat.mul_le_mul_left _ large

end EH26.Laws.Source
