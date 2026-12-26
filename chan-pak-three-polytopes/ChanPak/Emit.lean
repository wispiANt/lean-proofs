module

public import ChanPak.Stream

@[expose] public section

open Computability PaperLib.Computability
open scoped Classical
noncomputable section
namespace ChanPak.Wire
open Kind
variable {P Q : Marked} {m : ℕ}

def side (c : Dst → List Bool) (m o : ℕ) (k l t : Kind) (R : ℕ → ℕ → Bool) :=
  ((List.range (m-1)).flatMap fun i => line c (2*m) k (o+i) (2*m)) ++
  (((List.range (m-1)).flatMap fun i =>
    if R 0 (i+1) then line c (2*m) l (m-1) (o+i) else []) ++
  ((List.range (m-1)).flatMap fun i => (List.range (m-1)).flatMap fun j =>
    if R (i+1) (j+1) then line c (2*m) t (o+i) (o+j) else []))
theorem side_writes {S : Marked} (c : Dst → List Bool) (e : Fin (2*m) ≃ Idx P Q)
    (o : ℕ) (k l t : Kind) (R : ℕ → ℕ → Bool) (d : Rest S → Idx P Q)
    (a : Fin (m-1) ≃ Rest S)
    (hw : (e.symm w).val = m-1) (ha : ∀ i, (e.symm (d (a i))).val = o+i.val)
    (h0 : ∀ i : Fin (m-1), R 0 (i.val+1) = true ↔ S.mark < (a i).val)
    (hr : ∀ i j : Fin (m-1), R (i.val+1) (j.val+1) = true ↔ a i ≤ a j) :
    Writes c e (side c m o k l t R) (fun r =>
      (∃ i, r = ⟨k,d i,none⟩) ∨ (∃ i : Rest S, S.mark < i.val ∧ r = ⟨l,w,some (d i)⟩) ∨
      (∃ i j, i ≤ j ∧ r = ⟨t,d i,some (d j)⟩)) := by
  simp only [← a.exists_congr_right]
  unfold side
  apply Writes.append
  · apply Writes.loop
    intro i
    simpa [ha] using single c e k (d (a i)) none
  apply Writes.append
  · apply Writes.loop
    intro i
    simpa only [Option.map_some,Option.getD_some,hw,ha,h0 i] using
      (single c e l w (some (d (a i)))).whenTrue (R 0 (i.val+1))
  apply Writes.loop
  intro i
  apply Writes.loop
  intro j
  simpa only [Option.map_some,Option.getD_some,ha,hr i j] using
    (single c e t (d (a i)) (some (d (a j)))).whenTrue (R (i.val+1) (j.val+1))
