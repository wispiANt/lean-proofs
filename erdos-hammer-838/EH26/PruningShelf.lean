module

public import EH26.PruningSimulation

/-! The actual passive test can only fail on a retained leaf, for a
reading from the earlier triangles of other retained leaves. -/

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
variable (h : Ready k G d hz) (p : 0 < ρ)

def shelf (hz : 0 < Z) (q : Pruning Row) (a : Nat) (T : Law Row) : Cells.Pool :=
  EH25.Geo.grid (List.range a) ((T.atoms.map Prod.fst).filter fun x => !q.erase x) (triangle g hz)

theorem shelf_mem {q : Pruning Row} {T : Law Row} {u} (hu : u < a) {x : Row}
    (hx : Occurs T x) (er : q.erase x = false) :
    triangle g hz u x ∈ shelf g hz q a T := by
  obtain ⟨r,hr⟩ := hx
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hr,rfl⟩,by simp [er]⟩,rfl⟩⟩

def volatile (a : Nat) (l : Cells.Pool) (x : Observe.Trace) :=
  ∃ A : Cells.Address (Dense.schedule k Z hz).clock k G, ∃ M : Moves, Cells.Covered A.copy M l ∧
    Varies ((system k G hz).tower.system G) a
      ((blueprint g w h).pairedPlan.register.datum ((k-1)*Z) a x)
      (Cells.test (system k G hz).tower a (some A,M))

abbrev prune := (blueprint g w h).prune g p w (busy g hz)

def alarm (a : Nat) (T : Law Row) :=
  decide (∃ x, Occurs T x ∧ (prune g w h p).erase x = false ∧
    volatile g w h a (shelf g hz (prune g w h p) a T) x.1.1)

theorem locate (hg : 0 < G) {T : Law Row}
    (f : ((blueprint g w h).pairedLayout g).varies w
      ((blueprint g w h).guard g (busy g hz)) p T = true) :
    ∃ a < (k-1)*Z, alarm g w h p a T = true := by
  let V := blueprint g w h
  let L := V.pairedLayout g
  let q := prune g w h p
  obtain ⟨z,i,t,rfl,n,e⟩ := of_decide_eq_true f
  have er : ∀ j ≤ z.last i q t, q.erase (z.rep i q t j) = false := by
    intro j hj
    have m := z.rep_mem i q t hj
    change 0 < (alive q _ _).length at n
    erw [Cohort.sample,reported,if_neg (Nat.ne_of_gt n),alive] at m
    split at m
    · contradiction
    simpa using (List.mem_filter.mp m).2
  have ok : L.A.Nonexceptional z i q t :=
    fun j hj _ ha => L.A.good (L.A.screened w (V.guard g (busy g hz)) V.pairedTape p (er _ hj)).1 ha
  apply Classical.byContradiction
  intro u
  apply e
  intro a ha x hx _ variation
  have cov : Cells.Contains (shelf g hz q a (z.tree i t)) (L.block z i q t) (L.table z i q t) a := by
    intro j hj y hy
    have r := L.A.recorded z i q t (Nat.lt_trans hj ha) hy (ok y hy j (Nat.lt_trans hj ha))
    have m := shelf_mem g (hz:=hz) hj (z.rep_occurs i q t hy) (er y hy)
    unfold triangle at m
    change face S g (Clock.threshold S hz) j (z.rep i q t y).1.1 = _ at r
    rw [r] at m
    exact m
  let δ := L.J.register.data (Dense.schedule k Z hz) (Dense.Album.path z i q t)
  let A := Cells.address (L.block z i q t) (Param.group_lt hg _ _) x hx
  let M := (((L.table z i q t).draw (Dense.schedule k Z hz)).path δ).history
    (Dense.schedule k Z hz).clock (L.block z i q t).copy a x
  exact u ⟨a,ha,decide_eq_true ⟨_,z.rep_occurs i q t hx,er x hx,A,M,
    Cells.covered_history cov δ x,variation⟩⟩

end EH26.Packets
