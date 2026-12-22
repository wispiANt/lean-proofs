module

public import EH26.PruningPaid

/-! Locate a nontrivial split within its actual paired slot. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open Observe (beginAt)
open scoped Classical
variable {k d m a u i C : Nat} {S : Band.Source k d} {g : Slack.Provider S.F C}
    {v : Nat → Rat} {z : Observe.Trace}

theorem slot_bounds (hi : i ∈ inst S.F a) :
    2*beginAt d a ≤ i/S.F.q ∧ i/S.F.q < 2*beginAt d a + len d := by
  obtain ⟨r,hr,h⟩ := List.mem_range'.mp hi
  rw [h,Nat.one_mul,Nat.le_div_iff_mul_le S.F.many,Nat.div_lt_iff_lt_mul S.F.many,
    Nat.add_mul]
  omega

theorem side_inactive (h : Occurs (law S g v m) z) (hu : u < beginAt d m)
    {Y : Type} {f : Erdos838.Geometry.Point → Y}
    (e : (clock S g v).action (state S g v z u) = .side Y f) :
    (turn S g v z (2*u+1)).active = S.F.q := by
  obtain ⟨j,p⟩ := second h hu (fun _ T => (T.active:Rat))
  rw [e] at p
  exact Rat.natCast_inj.mp p

theorem when_active (h : Occurs (law S g v m) z) (ha : a < m)
    (hi : i ∈ inst S.F a) (act : (turn S g v z (i/S.F.q)).active < S.F.q) :
    ∃ l ≤ Param.cutoff d, i/S.F.q = tick d a l ∧
      post S g v z (i/S.F.q)*debit S g v z ≤ v (a+1) := by
  obtain ⟨e,f⟩ := slot_bounds (S:=S) hi
  rw [len_eq] at f
  have b := Observe.Clock.advance (d:=d) ha
  unfold Observe.block at b
  let u := i/S.F.q/2
  have r : u < beginAt d m := by unfold u; omega
  by_cases ev : i/S.F.q = 2*u
  · rw [ev,first h (Nat.le_of_lt r),inactive] at act
    omega
  have o : i/S.F.q = 2*u+1 := by unfold u at *; omega
  rw [o] at act
  by_cases em : u = beginAt d a+2*(Param.cutoff d+1)
  · rw [side_inactive h r (by rw [em]; exact marker_action h ha)] at act
    omega
  let l := (u-beginAt d a)/2
  have hl : l ≤ Param.cutoff d := by unfold l; omega
  by_cases q : u = beginAt d a+2*l
  · rw [q] at r act
    rw [side_inactive h r (ask h ha hl)] at act
    omega
  have eq : u = beginAt d a+2*l+1 := by unfold l at *; omega
  have w : post S g v z (2*(beginAt d a+2*l)) < v (a+1) := by
    apply Classical.byContradiction
    intro ng
    have a₀ := odd h ha hl
    dsimp only at a₀
    rw [if_neg ng] at a₀
    rw [eq] at r act
    rw [side_inactive h r a₀] at act
    omega
  have time : i/S.F.q = tick d a l := by unfold tick; omega
  exact ⟨l,hl,time,by rw [time]; exact pre_paid h ha hl w⟩

end EH26.Slack.Slots
