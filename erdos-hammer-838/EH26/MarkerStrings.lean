module

public import EH26.MarkerSimulation

/-! Counting the register strings before a passive entrance. The
register alphabets can have different bounds at successive slots. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Core EH25.Geo

variable {A X Y : Type}

def tuples (pool : Nat → List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => grid (pool n) (tuples pool n) List.cons

def encode (f : Nat → A) : Nat → List A
  | 0 => []
  | n+1 => f n :: encode f n

def volume (m : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => m n * volume m n

theorem length_tuples (pool : Nat → List A) (n : Nat) :
    (tuples pool n).length = volume (fun i => (pool i).length) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tuples,grid_len,ih,volume]

theorem encode_mem {f : Nat → A} {pool : Nat → List A} {n : Nat}
    (h : ∀ i < n, f i ∈ pool i) : encode f n ∈ tuples pool n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨f n,h n (by omega),
      List.mem_map.mpr ⟨_,ih (fun i hi => h i (by omega)),rfl⟩⟩

theorem encode_eq {f g : Nat → A} {n : Nat}
    (h : encode f n = encode g n) : ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [encode,encode,List.cons.injEq] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    · exact ih h.2 _ lt

end EH26.Geo.Words.Game.Marker
