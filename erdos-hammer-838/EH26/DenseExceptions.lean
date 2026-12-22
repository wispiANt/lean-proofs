module

public import EH26.DenseTargets

/-! All exceptional planar readings in the actual ordinary law are
covered by one large final mass or the light remainders along the path. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Geo.Words.Game.Marker
open Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid (logL)
open scoped Classical
variable {X P : Type} {k d N K G Z C : Nat} {s : Laws.Source X k d} {ρ : Rat}

namespace Album
variable (A : Album s N P)

def exceptional (x : X) := (List.range N).any fun a => (A.seen a x).isNone

theorem good {x : X} (h : A.exceptional x = false) {a : Nat} (ha : a < N) :
    A.seen a x ≠ Option.none := by
  intro e
  have u : A.exceptional x = true :=
    List.any_eq_true.mpr ⟨a,List.mem_range.mpr ha,by rw [e]; rfl⟩
  rw [h] at u; contradiction

def residual (f : X → Rat) (x : X) := A.exceptional x && decide (f x ≤ maxAtom d)

end Album

variable {S : Band.Source k d} (o : Ordinary S ρ G Z K C)
    (A : Album o.s ((k-1)*Z) P) (w : o.s.Sample)

def posterior (x : o.X) := o.a.post x ((k-1)*Z)

include w in
theorem high_rate (hk : 8 ≤ k) (V : Rat)
    (fee : o.s.L.mean (fun x => (o.a.g x:Rat)) ≤ V) :
    (d:Rat)*Extract.unit k *
      o.s.L.mean (fun x => flag (decide (maxAtom d < posterior o x))) ≤
      48*(logL d:Rat) + 2*(Param.peak (cap k) d:Rat) + V + 16 := by
  let z := o.a.exits w (o.length w) o.calibrated (o.measured w)
  let a := (k-1)*Z-1
  have e : a+1 = (k-1)*Z := Nat.sub_add_cancel o.many
  have ha : a ∈ (o.s.ledger w).slots := by
    change a ∈ o.s.slots
    rw [o.hours]
    exact List.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_of_eq e))
  have u : ∀ x ∈ (o.s.ledger w).xs,
      (d:Rat)*Extract.unit k ≤ z.target ((o.s.ledger w).cls x) (a+1) := by
    intro x _
    change _ ≤ o.a.target (a+1)
    rw [e,o.target _ (Nat.le_refl _),o.source]
    exact last_target S hk o.hz
  have h := heavy_bound z o.hd ha u (Param.peak_bound _ o.small)
    (o.a.costs w o.calibrated (o.length w) (o.measured w) fee)
  rw [e] at h
  rw [← w.marginal]
  exact h

include w in
theorem omitted (hk : 8 ≤ k) (V : Rat) (fee : o.s.L.mean (fun x => (o.a.g x:Rat)) ≤ V)
    (light : o.s.L.mean (fun x => flag (A.residual (posterior o) x)) ≤
      (((k-1)*Z:Nat):Rat)*loss d) :
    o.s.L.mean (fun x => flag (A.exceptional x)) ≤ (((k-1)*Z:Nat):Rat)*loss d +
      (48*(logL d:Rat) + 2*(Param.peak (cap k) d:Rat) + V + 16) / (d*Extract.unit k) := by
  have b := mono o.s.L (f:=fun x => flag (A.exceptional x)) (g:=fun x =>
    flag (A.residual (posterior o) x) + flag (decide (maxAtom d < posterior o x))) (by
      intro x _
      unfold Album.residual flag
      by_cases e : posterior o x ≤ maxAtom d
      · simp [e,Rat.not_lt.mpr e,Rat.add_zero,Rat.le_refl]
      · simp [e,Rat.not_le.mp e]
        split <;> grind)
  rw [Law.add] at b
  suffices o.s.L.mean (fun x => flag (decide (maxAtom d < posterior o x))) ≤ (48*(logL d:Rat) + 2*(Param.peak (cap k) d:Rat) + V + 16) / (d*Extract.unit k) by grind
  have q := Rat.mul_pos (Rat.natCast_pos.mpr o.hd) (Extract.unit_bounds hk).1
  apply Rat.le_of_mul_le_mul_right _ q
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q),Rat.mul_comm]
  exact high_rate o w hk V fee

end EH26.Dense
