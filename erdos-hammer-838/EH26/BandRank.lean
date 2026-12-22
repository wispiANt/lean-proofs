module

public import EH26.BandAverage

/-! Twice the midpoint rank. The same t bins work for the sparse
step without a separate rule for heavy atoms. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {i t : Nat} {x y z : Point}

open Classical in
noncomputable def score (F : Frame k d) (i : Nat) (x z : Point) : Rat :=
  if F.Precedes i z x then 2 else if x = z then 1 else 0

noncomputable def rank (i : Nat) (x : Point) := P.avg (score F i x)

theorem self (i : Nat) (x : Point) : score F i x x = 1 := by
  have n : ¬ F.Precedes i x x := by unfold Frame.Precedes; grind
  simp [score,n]

theorem score_le (hx : x ∈ P.xs) (hy : y ∈ P.xs) (xy : F.Precedes i x y) (hz : z ∈ P.xs) :
    score F i x z ≤ score F i y z := by
  by_cases a : F.Precedes i z x
  · have b := F.trans (P.sub.subset hz) (P.sub.subset hx) (P.sub.subset hy) a xy
    simp [score,a,b,Rat.le_refl]
  by_cases b : x = z
  · subst z
    rw [self,score,if_pos xy]
    decide
  simp only [score,if_neg a,if_neg b]
  split <;> first | decide | (split <;> decide)

theorem bounds (hx : x ∈ P.xs) (i : Nat) : 0 < P.rank i x ∧ P.rank i x < 2 := by
  have l : P.avg (fun _ => 0) < P.rank i x := P.strict
    (fun y _ => by unfold score; split <;> first | decide | (split <;> decide)) hx (by rw [self]; decide)
  have h : P.rank i x < P.avg (fun _ => 2) := P.strict
    (fun y _ => by unfold score; split <;> first | decide | (split <;> decide)) hx (by rw [self]; decide)
  rw [P.const] at l h
  exact ⟨l,h⟩

theorem strict_rank (hx : x ∈ P.xs) (hy : y ∈ P.xs) (xy : F.Precedes i x y) :
    P.rank i x < P.rank i y :=
  P.strict (fun _ hz => P.score_le hx hy xy hz) hx (by rw [self,score,if_pos xy]; decide)

theorem rank_order (hx : x ∈ P.xs) (hy : y ∈ P.xs) :
    P.rank i x < P.rank i y ↔ F.Precedes i x y := by
  refine ⟨fun h => ?_,P.strict_rank hx hy⟩
  have ne : x ≠ y := by intro e; subst y; grind
  rcases F.total (P.sub.subset hx) (P.sub.subset hy) ne i with xy|yx
  · exact xy
  have := P.strict_rank hy hx yx
  grind

open Classical in
noncomputable def bin (t i : Nat) (x : Point) : Nat :=
  if h : ∃ n : Nat, (t:Rat)*P.rank i x < 2*((n:Rat)+1) ∧
      ∀ m : Nat, (t:Rat)*P.rank i x < 2*((m:Rat)+1) → n ≤ m then h.choose else 0

theorem range (hx : x ∈ P.xs) (ht : 0 < t) (i : Nat) :
    P.bin t i x < t ∧ 2*(P.bin t i x:Rat) ≤ (t:Rat)*P.rank i x ∧
    (t:Rat)*P.rank i x < 2*((P.bin t i x:Rat)+1) := by
  have p := Rat.natCast_pos.mpr ht
  obtain ⟨a,b⟩ := P.bounds hx i
  have lt := Rat.mul_lt_mul_of_pos_left b p
  have e (n : Nat) (hn : 0 < n) : ((n-1:Nat):Rat) + 1 = n := by
    rw [← Rat.natCast_ofNat (a:=1),← Rat.natCast_add,Nat.sub_add_cancel hn]
  have z : (t:Rat)*P.rank i x < 2*(((t-1:Nat):Rat)+1) := by rw [e t ht]; grind
  have m := Geo.least (P:=fun n : Nat => (t:Rat)*P.rank i x < 2*((n:Rat)+1)) ⟨t-1,z⟩
  rw [bin,dif_pos m]
  obtain ⟨u,v⟩ := m.choose_spec
  have lim := v (t-1) z
  refine ⟨by omega,?_,u⟩
  by_cases h : m.choose = 0
  · rw [h]
    simpa using Rat.le_of_lt (Rat.mul_pos p a)
  apply Rat.not_lt.mp
  intro w
  have le := v (m.choose-1) (by rw [e _ (by omega)]; exact w)
  omega

theorem monotone (hx : x ∈ P.xs) (hy : y ∈ P.xs) (ht : 0 < t) (xy : F.Precedes i x y) :
    P.bin t i x ≤ P.bin t i y := by
  have a := (P.range hx ht i).2.1
  have b := (P.range hy ht i).2.2
  have e := Rat.mul_lt_mul_of_pos_left (P.strict_rank hx hy xy) (Rat.natCast_pos.mpr ht)
  apply Nat.le_of_not_gt
  intro h
  have r := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at r
  grind

theorem separated (hx : x ∈ P.xs) (hy : y ∈ P.xs) (ht : 0 < t)
    (lt : P.bin t i x < P.bin t i y) : F.Precedes i x y := by
  have ne : x ≠ y := by intro e; subst y; omega
  rcases F.total (P.sub.subset hx) (P.sub.subset hy) ne i with a|b
  · exact a
  have := P.monotone hy hx ht b
  omega

end EH26.Band.Posterior
