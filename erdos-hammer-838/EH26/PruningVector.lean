module

public import EH26.PruningTrials

/-! Use a dummy tag to choose the sample before making any register
books. The auxiliary census, turns and ordinary law do not use tags.
An entrance with at most J active instants has a small previous-cell key. -/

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

def dummy (hz : 0 < Z) : tag S g (Clock.threshold S hz) ((k-1)*Z) where
  first _ := 0
  full _ := 0
  reg _ _ := 0
  sees := by intros; rfl
  reads := by intros; rfl
  refines := by intros; rfl

abbrev base (hz : 0 < Z) := source S g (Clock.threshold S hz) ((k-1)*Z) (dummy g hz)

variable (w : (base g hz).Sample)

def run := Noise.Prepared.run
  (clock S g (Clock.threshold S hz)) (Noise.Prepared.valid S g (Clock.threshold S hz))
  (Observe.start S.F) _ (calendar S.F ((k-1)*Z)) (dummy g hz) w

def gate (S : Band.Source k d) (a : Nat) := 2*beginAt d a*S.F.q

theorem gate_time (ha : a < (k-1)*Z) :
    gate S a ∈ (base g hz).times := by
  apply (base g hz).instant (a:=a) (List.mem_range.mpr ha)
  apply List.mem_range'.mpr
  exact ⟨0,Nat.mul_pos (show 0 < len d by unfold len Observe.block; omega) S.F.many,by simp [gate]⟩

def visit (hz : 0 < Z) (x : Observe.Trace) (u : Nat) :=
  (turn S g (Clock.threshold S hz) x u).active

def busy (hz : 0 < Z) (x : Grid Observe.Trace) :=
  decide (Cells.Grid.active d < hits (visit g hz x.1.1) x.2 (List.range (2*beginAt d ((k-1)*Z))))

def live (hz : 0 < Z) (a : Nat) (P : List Nat) (b : Nat) :=
  decide (hits (visit g hz (P,S.F.pts.head (by
    exact List.ne_nil_of_length_pos (Observe.positive _)))) b (List.range (2*beginAt d a+1))
    ≤ Cells.Grid.active d)

theorem visit_prior (x : Observe.Trace) (a b : Nat) :
    live g hz a (prior d a x) b ↔
      hits (visit g hz x) b (List.range (gate S a/S.F.q+1)) ≤ Cells.Grid.active d := by
  rw [live,decide_eq_true_eq,gate,Nat.mul_div_cancel _ S.F.many]
  unfold hits
  have e (z : Point) :
      (List.range (2*beginAt d a+1)).filter (fun u => decide (visit g hz (prior d a x,z) u = b)) =
      (List.range (2*beginAt d a+1)).filter (fun u => decide (visit g hz x u = b)) := by
    apply List.filter_congr
    intro u hu
    have p := Nat.le_of_lt_succ (List.mem_range.mp hu)
    have q : (prior d a x).take u = x.1.take u := by rw [Slack.Slots.prior,List.take_take,Nat.min_eq_left p]
    have h : path S g (Clock.threshold S hz) (prior d a x,z) u = path S g (Clock.threshold S hz) x u :=
      congrArg ((M S g _).follow (initial S.F)) q
    have r : visit g hz (prior d a x,z) u = visit g hz x u := by unfold visit turn; rw [h]
    rw [r]
  rw [e]

theorem enabled (ha : a < (k-1)*Z) {x : Grid Observe.Trace} (ok : busy g hz x = false) :
    live g hz a (prior d a x.1.1) x.2 := by
  rw [visit_prior]
  have h := (calendar S.F ((k-1)*Z)).bound _ (gate_time g (hz:=hz) ha)
  have y := (List.range_sublist.mpr h).filter (fun u => decide (visit g hz x.1.1 u = x.2))
  exact Nat.le_trans y.length_le (Nat.le_of_not_gt (of_decide_eq_false ok))

def radix (k d : Nat) := 2*Cells.Grid.active d*largest (cap k) d+1

def value (a : Nat) (x : Observe.Trace) (b : Nat) :=
  ((run g w).tally (gate S a) b 0 x, (run g w).tally (gate S a) b 1 x)

def known (a : Nat) (x : Observe.Trace) (b : Nat) :=
  ((value g w a x b).1 % radix k d, (value g w a x b).2 % radix k d)

theorem within (x : Observe.Trace) (hx : Occurs (base g hz).L x)
    (hb : live g hz a (prior d a x) b) {j : Nat} (hj : j < 2) :
    (run g w).tally (gate S a) b j x < radix k d := by
  let R := run g w
  let T := largest (cap k) d
  have q (us : List Nat) :
      (us.map (R.entry b j x)).sum ≤ hits (visit g hz x) b us*T := by
    induction us with
    | nil => simp [hits]
    | cons u us ih =>
      rw [List.map_cons,List.sum_cons]
      unfold hits at *
      rw [List.filter_cons]
      by_cases e : visit g hz x u = b
      · rw [if_pos (decide_eq_true e),List.length_cons,Nat.succ_mul]
        have t : R.entry b j x u ≤ T := by
          dsimp only [Noise.Run.entry]
          split
          · exact (R.book _).bound j hj _ (R.M.label hx u)
          omega
        omega
      rw [if_neg (by simpa using e : ¬decide (visit g hz x u = b))]
      have t : R.entry b j x u = 0 := if_neg e
      rw [t,Nat.zero_add]; exact ih
  apply Nat.lt_succ_of_le
  exact Nat.le_trans (q _) (Nat.mul_le_mul_right T
    (Nat.le_trans ((visit_prior g x a b).mp hb) (by omega)))

end EH26.Packets
