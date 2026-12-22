module

public import EH26.PruningLaw

/-! Concrete packet simulation. Draw a band and a bounded vector
index, then the old tree given that entrance and vector. Impossible
indices are allowed and use the unconditional law. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid (vectors largest)
open Slack.Slots
open Observe (beginAt)
open scoped Classical
variable {k d C G Z i a b : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C)
open Geo.Words.Game Geo.Words.Game.Marker
variable (w : (base g hz).Sample)

abbrev Row := Grid Observe.Trace
abbrev Outcome := Law Row × Row

def keys (k d : Nat) := EH25.Geo.grid (List.range (radix k d)) (List.range (radix k d)) Prod.mk

theorem size (k d : Nat) : (keys k d).length = vectors (cap k) d := by
  simp only [keys,grid_len,List.length_range,radix,vectors,Nat.pow_two]

theorem possible (a x b) : known g w a x b ∈ keys k d := by
  have p : 0 < radix k d := Nat.succ_pos _
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ p),
    List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ p),rfl⟩⟩

-- The dummy register is identically zero. Its tests never split a population.
def old := (base g hz).tree w ((base g hz).mixed w) true

def key (a : Nat) (z : Outcome) :=
  (Slack.Slots.prior d a z.2.1.1, z.2.2, known g w a z.2.1.1 z.2.2)

def triangle (hz : 0 < Z) (a : Nat) (x : Row) :=
  ((face S g (Clock.threshold S hz) a x.1.1).map Marker.lift).getD (blank 0 0)

def pool (hz : 0 < Z) (a : Nat) (T : Law Row) : Cells.Pool :=
  EH25.Geo.grid (List.range a) (T.atoms.map Prod.fst) (triangle g hz)

theorem pool_size {T : Law Row} (small : T.atoms.length ≤ cap k) (ha : a < (k-1)*Z) :
    (pool g hz a T).length ≤ (k-1)*Z*cap k := by
  rw [pool,grid_len,List.length_range,List.length_map]
  exact Nat.mul_le_mul (Nat.le_of_lt ha) small

theorem pool_mem {T : Law Row} {u} (hu : u < a) {x : Row} (hx : Occurs T x) :
    triangle g hz u x ∈ pool g hz a T := by
  obtain ⟨r,hr⟩ := hx
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr
    ⟨x,List.mem_map.mpr ⟨_,hr,rfl⟩,rfl⟩⟩

def sampler (a : Nat) (P : List Nat) :
    Cells.Sampler Nat (Nat × Nat) Outcome (vectors (cap k) d) where
  bands := Cells.uniform (List.range S.F.q) (by rw [List.length_range]; exact S.F.many)
  vectors _ := keys k d
  positive _ := by rw [keys,grid_len,List.length_range]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  length _ _ := Nat.le_of_eq (size k d)
  histories b v := conditioned (pairLaw (old g w).trees) (key g w a) (P,b,v)
  pool _ _ z := pool g hz a z.1
  enabled := live g hz a P

def system (k G : Nat) (hz : 0 < Z) := Cells.scheme (Dense.schedule k Z hz).clock k G

def menu (k G : Nat) (hz : 0 < Z) :=
  Classical.choice (Cells.menu_exists (Dense.schedule k Z hz).clock k G ((k-1)*Z*cap k))

theorem legal : ∀ a < (k-1)*Z, ∀ x ∈ (convert (base g hz).L).atoms,
    ∀ b ∈ (sampler g w a (prior d a x)).bands.atoms,
    Packets.known g w a x b ∈ (sampler g w a (prior d a x)).vectors b := by
  intro a _ x _ b _
  unfold sampler
  dsimp only
  exact Packets.possible g w a x b

def simulation (G : Nat) :
    Cells.Source (system k G hz) Nat (Nat × Nat) Outcome (List Nat) Observe.Trace
      ((k-1)*Z*cap k) (vectors (cap k) d) where
  rules := menu k G hz
  prior := Slack.Slots.prior d
  start := []
  empty x := by simp [Slack.Slots.prior,beginAt]
  terminal x := Dense.terminal S.F G x.2
  draw := sampler g w
  ordinary := convert (base g hz).L
  known := known g w
  possible := legal g w

def scale (k G d : Nat) (hz : 0 < Z) :=
  Laws.scale (system k G hz).K (cap k) ((k-1)*Z) d

def Ready (k G d : Nat) (hz : 0 < Z) :=
  (system k G hz).K ≤ scale k G d hz ∧ 0 < scale k G d hz

variable (h : Ready k G d hz)

def blueprint (h : Ready k G d hz) : Dense.Blueprint S G hz where
  U := system k G hz
  large := h.1
  positive := h.2
  law a P := (sampler g w a P).law (menu k G hz)

def reference (h : Ready k G d hz) (ha : a < (k-1)*Z) :=
  ((simulation g w G).experiment (Cells.Scale.bits (system k G hz).K (cap k) (scale k G d hz))
    (Cells.Scale.enough _ _ h.1) ha).old ((k-1)*Z)

theorem old_bound (h : Ready k G d hz) (ha : a < (k-1)*Z) :
    reference g w h ha ≤ ((menu k G hz).rules.length:Rat)*(vectors (cap k) d:Rat)*
      Marker.precision ((blueprint g w h).pairedPlan.bits a) :=
  (simulation g w G).old_bound _ _ ha

end EH26.Packets
