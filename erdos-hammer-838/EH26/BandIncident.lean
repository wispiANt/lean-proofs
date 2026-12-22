module

public import EH26.BandPotential
public import EH26.BandTies

/-! A pair separated in every order certifies an actual potential
drop for the incident band at either endpoint. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {t : Nat} {x y z : Point}

noncomputable def cell (ht : 0 < t) (x : Point) :=
  P.xs.filter fun y => P.code ht y == P.code ht x

noncomputable def drop (ht : 0 < t) (x : Point) (i : Nat) :=
  (F.maximum P.xs i:Rat) - F.maximum (P.cell ht x) i

theorem drop_nn (ht : 0 < t) (x : Point) (i : Nat) : 0 ≤ P.drop ht x i := by
  have e : F.maximum (P.cell ht x) i ≤ F.maximum P.xs i :=
    F.restricting List.filter_sublist i
  have := Rat.natCast_le_natCast.mpr e
  unfold drop
  grind

theorem drop_total (ht : 0 < t) (x : Point) :
    total (List.range F.q) (P.drop ht x) = F.potential P.xs - F.potential (P.cell ht x) := by
  rw [Frame.potential,Frame.potential,← total_sub]
  rfl

def Apart (t : Nat) (x y : Point) := ∀ i ≤ F.q, P.bin t i x ≠ P.bin t i y

theorem compare {i : Nat} (hx : x ∈ P.xs) (hy : y ∈ P.xs) (ht : 0 < t)
    (ne : P.bin t i x ≠ P.bin t i y) :
    F.Precedes i x y ↔ P.bin t i x < P.bin t i y := by
  exact ⟨fun h => Nat.lt_of_le_of_ne (P.monotone hx hy ht h) ne, P.separated hx hy ht⟩

theorem band (hx : x ∈ P.xs) (hy : y ∈ P.xs) (ne : x ≠ y) : F.edge x y < F.q := by
  have a := P.sub.subset hx
  have b := P.sub.subset hy
  rcases F.valid.order.compare a b ne with l|l
  · exact F.inside x a y b l
  · rw [F.symm]; exact F.inside y b x a l

theorem incident (ht : 0 < t) (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (ne : x ≠ y) (dif : P.Apart t x y) :
    1 ≤ P.drop ht x (F.edge x y) := by
  have h := P.band hx hy ne
  have e := F.extend P.sub (ys:=P.cell ht x) List.filter_sublist hy (i:=F.edge x y) (by
    intro z hz
    obtain ⟨u,v⟩ := List.mem_filter.mp hz
    have b := P.read ht u hx (eq_of_beq v)
    have l := b (F.edge x y) (Nat.le_of_lt h)
    have r := b (F.edge x y+1) h
    have a := dif (F.edge x y) (Nat.le_of_lt h)
    have c := dif (F.edge x y+1) h
    refine ⟨fun eq => a (by rw [← l,eq]),?_⟩
    rcases F.valid.order.compare (P.sub.subset hx) (P.sub.subset hy) ne with xy|yx
    · apply ((F.change (F.edge x y) z y).mp _).2
      have pair := (F.change (F.edge x y) x y).mpr ⟨xy,rfl⟩
      rw [P.compare hx hy ht a,P.compare hy hx ht (Ne.symm c)] at pair
      rw [P.compare u hy ht (by rwa [l]),P.compare hy u ht (by rw [r]; exact Ne.symm c),l,r]
      exact pair
    · rw [F.symm z y]
      apply ((F.change (F.edge x y) y z).mp _).2
      have pair := (F.change (F.edge x y) y x).mpr ⟨yx,F.symm y x⟩
      rw [P.compare hy hx ht (Ne.symm a),P.compare hx hy ht c] at pair
      rw [P.compare hy u ht (by rw [l]; exact Ne.symm a),P.compare u hy ht (by rwa [r]),l,r]
      exact pair)
  have a := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt e)
  rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at a
  unfold drop
  grind

noncomputable def hit (F : Frame k d) (x y : Point) (i : Nat) := bit (x ≠ y ∧ F.edge x y = i)
noncomputable def degree (x : Point) (i : Nat) := P.avg (fun y => hit F x y i)
noncomputable def density (i : Nat) := P.avg (fun x => P.degree x i)

theorem degree_nn (x : Point) (i : Nat) : 0 ≤ P.degree x i := P.nn (fun _ _ => bit_nn _)
theorem density_nn (i : Nat) : 0 ≤ P.density i := P.nn (fun x _ => P.degree_nn x i)

theorem density_total : total (List.range F.q) P.density ≤ 1 := by
  unfold density
  rw [← P.sum _ P.degree]
  apply P.bound
  intro x _
  unfold degree
  rw [← P.sum _ (hit F x)]
  apply P.bound
  intro y _
  have e := Alt.unique_mass (List.range F.q) (fun i => x ≠ y ∧ F.edge x y = i) True
    List.nodup_range (fun _ _ a b => a.2.symm.trans b.2) (fun _ _ _ => trivial)
  rw [show Alt.bit True = 1 from if_pos trivial] at e
  exact e

end EH26.Band.Posterior
