module

public import EH26.LawsModel
public import EH26.ObserveCylinder

/-! Pass actual ordinary trajectories to the empirical tree compiler.
At time i the ordinary step is i/q and the band is i mod q. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


namespace Machine
variable (M : Machine F X) (s : State F X) (n : Nat)

def history (i : Nat) := Laws.code ((M.run s n).atoms.map Prod.fst)
  (fun z => z.1.take (i/F.q))

theorem agreement {i} {z w : Trace} (hz : Occurs (M.run s n) z) (hw : Occurs (M.run s n) w) :
    M.history s n i z = M.history s n i w ↔ z.1.take (i/F.q) = w.1.take (i/F.q) := by
  obtain ⟨a,u⟩ := hz
  obtain ⟨b,v⟩ := hw
  exact Laws.code_eq _ _ (List.mem_map.mpr ⟨(z,a),u,rfl⟩) (List.mem_map.mpr ⟨(w,b),v,rfl⟩)

theorem shrink {i j : Nat} {z w : Trace} (h : i ≤ j) (e : z.1.take j = w.1.take j) :
    z.1.take i = w.1.take i := by
  have u := congrArg (List.take i) e
  simpa only [List.take_take,Nat.min_eq_left h] using u

structure Calendar (F : Frame k d) (n : Nat) where
  slots : List Nat
  unique : slots.Nodup
  inst : Nat → List Nat
  sorted : (slots.map inst).flatten.Pairwise (· < ·)
  bound : ∀ i ∈ (slots.map inst).flatten, i/F.q < n

structure Labels (c : Calendar F n) where
  first : Trace → Nat
  reg : Nat → Trace → Nat
  full : Trace → Nat
  sees : ∀ i ∈ (c.slots.map c.inst).flatten, ∀ x, Occurs (M.run s n) x →
    ∀ y, Occurs (M.run s n) y → reg i x = reg i y → first x = first y
  reads : ∀ i ∈ (c.slots.map c.inst).flatten, ∀ x, Occurs (M.run s n) x →
    ∀ y, Occurs (M.run s n) y → full x = full y → reg i x = reg i y
  refines : ∀ i ∈ (c.slots.map c.inst).flatten, ∀ j ∈ (c.slots.map c.inst).flatten, i < j →
    ∀ x, Occurs (M.run s n) x → ∀ y, Occurs (M.run s n) y →
    x.1.take (j/F.q) = y.1.take (j/F.q) → reg j x = reg j y → reg i x = reg i y

theorem persists {i : Nat} {x y} (hx : Occurs (M.run s n) x) (hy : Occurs (M.run s n) y)
    (lt : i < n) (e : x.1.take (i+1) = y.1.take (i+1)) {r : Nat} (edge : F.edge x.2 y.2 = r) :
    (M.turn (M.atTime s x i)).cell r x.2 = (M.turn (M.atTime s y i)).cell r y.2 := by
  have v : M.atTime s x i = M.atTime s y i := congrArg (M.follow s) (shrink (z:=x) (w:=y)
    (Nat.le_succ i) e)
  have w : M.atTime s x (i+1) = M.atTime s y (i+1) := congrArg (M.follow s) e
  obtain ⟨a,ha,p,_⟩ := M.answered hx lt
  have u := M.label hx (i+1)
  have t := M.label hy (i+1)
  rw [← w] at t
  rw [p] at u t
  rw [← v]
  exact (M.turn (M.atTime s x i)).persist ha u t edge

def source (c : Calendar F n) (a : Labels M s n c) : Laws.Source Trace k d where
  F := F
  L := M.run s n
  label := Prod.snd
  legal _ h := s.1.sub.subset (M.valid h).2
  slots := c.slots
  unique := c.unique
  inst := c.inst
  sorted := c.sorted
  band i := i%F.q
  valid _ _ := Nat.mod_lt _ F.many
  hist := M.history s n
  cell i x := (M.turn (M.atTime s x (i/F.q))).cell (i%F.q) x.2
  m x i := (M.turn (M.atTime s x (i/F.q))).aux (i%F.q) x.2
  first := a.first
  reg := a.reg
  full := a.full
  sees := a.sees
  reads := a.reads
  refines := by
    intro i hi j hj lt x hx y hy e
    have h := (M.agreement s n hx hy).mp e
    exact ⟨(M.agreement s n hx hy).mpr
      (shrink (z:=x) (w:=y) (Nat.div_le_div_right (Nat.le_of_lt lt)) h),
      a.refines i hi j hj lt x hx y hy h⟩
  locality := by
    intro i _ x hx y hy e
    have v : M.atTime s x (i/F.q) = M.atTime s y (i/F.q) :=
      congrArg (M.follow s) ((M.agreement s n hx hy).mp e)
    have w := M.label hx (i/F.q)
    rw [v] at w ⊢
    exact (M.turn _).localLaw _ _ w _ (M.label hy _)
  cross := by
    intro i _ x hx y hy e
    have v : M.atTime s x (i/F.q) = M.atTime s y (i/F.q) :=
      congrArg (M.follow s) ((M.agreement s n hx hy).mp e)
    have w := M.label hx (i/F.q)
    rw [v] at w ⊢
    exact (M.turn _).cross _ _ w _ (M.label hy _)
  prior := by
    intro i hi j _ lt b x hx y hy e _ edge
    have p : i/F.q ≤ j/F.q := Nat.div_le_div_right (Nat.le_of_lt lt)
    have dif : i/F.q ≠ j/F.q := by
      intro h
      have u := Nat.mod_add_div i F.q
      rw [h,b,Nat.mod_add_div] at u
      omega
    have sub := shrink (z:=x) (w:=y) (show i/F.q+1 ≤ j/F.q by omega)
      ((M.agreement s n hx hy).mp e)
    rw [b]
    exact M.persists s n hx hy (c.bound i hi) sub edge

end Machine
end EH26.Observe
