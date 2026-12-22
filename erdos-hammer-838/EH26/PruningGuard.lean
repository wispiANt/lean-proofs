module

public import EH26.PruningFork

/-! One path rule for all markers and edge costs. Further deletions
are allowed for the passive test. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Blueprint
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Slack.Slots
open scoped Classical
variable {k d C G Z i a : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (V : Blueprint S G hz) (g : Slack.Provider S.F C)
    (p : 0 < ρ) (w : (V.pairedRun g).Sample) (extra : Grid Observe.Trace → Bool)

def guard (x : Grid Observe.Trace) :=
  thin S g (Clock.threshold S hz) V.pairedTape x ||
  costly S g (Clock.threshold S hz) x.1.1 || extra x

abbrev prune := (V.pairedLayout g).first w (V.guard g extra) p

theorem screened {x : Grid Observe.Trace} (ok : (V.prune g p w extra).erase x = false) :
    (∀ i ∈ (V.pairedRun g).times, Frequent (V.pairedRun g) i x) ∧
    costly S g (Clock.threshold S hz) x.1.1 = false ∧ extra x = false := by
  obtain ⟨u,b⟩ := Bool.or_eq_false_iff.mp
    ((V.pairedLayout g).A.screened w (V.guard g extra) V.pairedTape p ok).2
  obtain ⟨t,c⟩ := Bool.or_eq_false_iff.mp u
  exact ⟨fun _ hi => frequent_row S g _ V.pairedTape hi t,c,b⟩

theorem usual {x : Grid Observe.Trace} (ok : V.guard g extra x = false) :
    V.pairedUnusual g x = false := by
  apply decide_eq_false
  rintro ⟨a,ha,b⟩
  have t := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp ok).1).1
  exact b (Classical.byContradiction fun e =>
    (of_decide_eq_false t) ⟨2*instant d a,by have := earlier (d:=d) ha; omega,e⟩)

def amount (S : Band.Source k d) (hz : 0 < Z) (i : Nat) :=
  cut k d ((schedule k Z hz).level (index S i))

def risk (S : Band.Source k d) (hz : 0 < Z) (g : Slack.Provider S.F C) (i : Nat)
    (y : Grid Observe.Trace) := strike S g (Clock.threshold S hz) i (amount S hz i) y.1.1.2

def event (i : Nat) := Early.bad_tree (V.prune g p w extra) (risk S hz g i)
  (Early.pre (V.pairedRun g) w i)

theorem active_at (hi : i ∈ (V.pairedRun g).times)
    {x y : Grid Observe.Trace} (hx : x ∈ ((V.pairedRun g).mixed w).ys)
    (hy : y ∈ ((V.pairedRun g).mixed w).ys)
    (same : (V.pairedRun g).hist i x.1.1 = (V.pairedRun g).hist i y.1.1)
    (diff : (V.pairedRun g).cell i x.1.1 ≠ (V.pairedRun g).cell i y.1.1) :
    (turn S g (Clock.threshold S hz) x.1.1 (i/S.F.q)).active < S.F.q := by
  let v := Clock.threshold S hz
  let R := Noise.Prepared.run (clock S g v) (Noise.Prepared.valid S g v)
    (Observe.start S.F) _ (calendar S.F ((k-1)*Z)) (labels S g v V.pairedTape) w
  have u := (w.support _ (((V.pairedRun g).mixed w).valid _ hx).1).1
  have t := (w.support _ (((V.pairedRun g).mixed w).valid _ hy).1).1
  have e := ((M S g v).agreement (initial S.F) _ (i:=i) u t).mp same
  have q := R.active_of_diff (x:=x.1) (y:=y.1) (r:=i%S.F.q) (u:=i/S.F.q) e diff
  change R.active (i/S.F.q) x.1 < S.F.q
  rw [← q]; exact (V.pairedRun g).valid i hi

theorem witness (hk : 8 ≤ k) {T : Law (Grid Observe.Trace)} (ht : Occurs (Layout.trees w) T)
    (fail : (V.pairedLayout g).deficit w (V.guard g extra) p T) :
    ∃ i ∈ (V.pairedRun g).times, V.event g p w extra i T := by
  let s := V.pairedRun g
  let v := Clock.threshold S hz
  let q := V.prune g p w extra
  obtain ⟨x,hx,y,hy,bad⟩ := of_decide_eq_true fail
  change (edge s w q hz).deficit s.F x y at bad
  obtain ⟨gx,_,left,gap⟩ := bad
  have ok : q.erase x = false := by simpa only [edge,Bool.not_eq_true'] using gx
  have X := support ht hx
  have Y := support ht hy
  have u : Occurs s.L x.1.1 := (w.support _ ((s.mixed w).valid _ X).1).1
  have strict : 0 < Extract.eta k := Extract.eta_pos hk
  have f : ∃ a, separates s w ((k-1)*Z) x y a := by
    apply Classical.byContradiction
    intro h
    have z : (edge s w q hz).stage x y = 0 := dif_neg h
    rw [z,Extract.price,Rat.natCast_ofNat,Rat.zero_mul] at gap
    have b := Rat.mul_pos strict (Rat.natCast_pos.mpr (Observe.hd S))
    have := Rat.natCast_nonneg (a:=s.F.gap (s.label x.1.1) (s.label y.1.1))
    change (s.F.gap (s.label x.1.1) (s.label y.1.1):Rat) < _ at gap
    grind
  let a := f.choose
  have ha : a < (k-1)*Z := f.choose_spec.1
  obtain ⟨i,hi,same,diff,sep⟩ := Early.branch (s:=s) rfl ht hx hy f.choose_spec
  have hit := s.instant (a:=a) (List.mem_range.mpr ha) hi
  have act := V.active_at g w hit X Y same diff
  obtain ⟨_,_,_,pre⟩ := when_active (S:=S) (g:=g) (v:=v) u ha hi act
  have size := affordable hk hz ha u (V.screened g p w extra ok).2.1 pre
  refine ⟨i,hit,decide_eq_true ⟨x,hx,decide_eq_true ⟨y,(Album.other ..).mpr ⟨hy,sep⟩,
    decide_eq_true ⟨ok,?_⟩⟩⟩⟩
  unfold risk strike amount
  rw [current S hi]
  apply decide_eq_true
  refine ⟨(S.F.bad_mem ..).mpr ⟨s.legal _ u,left,?_⟩,size⟩
  have e : (edge s w q hz).stage x y = (schedule k Z hz).level a := dif_pos f
  rw [e] at gap
  have b := (cut_bounds (d:=d) hk ((schedule k Z hz).range a ha).1).1
  apply Rat.natCast_lt_natCast.mp
  change (S.F.gap x.1.1.2 y.1.1.2:Rat) < _ at gap
  grind

end EH26.Dense.Blueprint
