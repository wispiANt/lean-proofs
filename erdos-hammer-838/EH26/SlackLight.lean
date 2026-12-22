module

public import EH26.SlackRead

/-! A visible answer always has positive width, even at points
outside the support used by the posterior. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Observe
open Geo.Words.Game.Marker EH25.Geo
open EH26.Dense (Whole outside low dropped instant earlier)
open scoped Classical
variable {X : Type} {k d C : Nat} {F : Band.Frame k d} {P Q : Band.Posterior F}

def regular (R : Stage P) := ∀ x, ∀ u : R.Y, R.C.sees x u → 0 < R.C.width x

theorem simple (P : Band.Posterior F) (f : Point → X) : regular (Stage.plain P f) :=
  fun _ _ _ => show (0:Rat) < 1 by decide

theorem transport {R : Stage Q} (h : regular R) : regular (carry P R) := by
  by_cases e : P = Q
  · subst P; rw [carry_eq]; exact h
  rw [carry,dif_neg e]
  exact simple _ _

theorem first_ok (A : Action P C) : regular A.first := by
  cases A with
  | regular r _ => exact outside (.regular r)
  | side _ f => exact simple _ f
  | dense _ _ T => exact fun x _ _ => T.prep.pos x

theorem second_ok (A : Action P C) (j : Nat) : regular (A.second j) := by
  cases A with
  | dense _ _ T =>
    rw [Action.second,Pair.second]
    split
    · apply transport
      intro x u h
      have e := of_decide_eq_true h.1
      change 0 < T.D.u _
      grind
    exact simple _ _
  | _ => rw [Action.second]; exact simple _ _

theorem turns (A : Program F X C) (s : State F (Memory F X)) :
    regular (A.machine.turn s) := by
  rcases s with ⟨P,x,_|⟨b,j⟩⟩
  · exact first_ok (A.action (P,x))
  exact transport (second_ok (A.action b) j)

theorem remains (R : Stage P) (r : regular R) (h : Whole P) {j : Nat}
    (hj : Occurs R.law j) : Whole (R.after j) := by
  obtain ⟨u,hu,rfl⟩ := (in_image ..).mp hj
  rw [R.next hu]
  have a := (R.C.valid hu).2.1
  intro x
  rw [Channel.update,dif_pos a]
  apply Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr a))
  rw [Channel.rate]
  split
  · rename_i e
    exact div_nn (h _) (r _ _ e)
  exact Rat.le_refl

variable (S : Band.Source k d)
theorem fixed (A : Program S.F X C) (s : State S.F (Memory S.F X)) {i n : Nat}
    (h : Whole s.1) (hi : i ≤ n) :
    (A.machine.run s n).mean
      (fun x => flag (dropped S (A.machine.atTime s x i).1 x.2)) ≤ loss d := by
  induction i generalizing s n with
  | zero =>
    change (A.machine.run s n).mean (fun x => flag (dropped S s.1 x.2)) ≤ _
    rw [A.machine.marginal s n (fun x => flag (dropped S s.1 x))]
    exact low S _ h
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Machine.fold,← (A.machine.turn s).law.constant (loss d)]
      apply mono
      intro j hj
      exact ih (A.machine.step s j) (remains _ (turns A s) h hj) (Nat.le_of_succ_le_succ hi)

variable (g : Provider S.F C) (v : Nat → Rat)
def light (a : Nat) (x : Observe.Trace) :=
  dropped S (path S g v x (2*instant d a)).1 x.2

theorem light_rate {a n : Nat} (ha : a < n) :
    (law S g v n).mean (fun x => flag (light S g v a x)) ≤ loss d :=
  fixed S (clock S g v) (initial S.F)
    (fun _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Observe.positive S.F))))
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt (earlier ha)))

theorem residual_rate {N : Nat} (tag : Slots.tag S g v N) :
    (law S g v N).mean (fun x =>
      flag ((album S g v tag).residual (fun z => post S g v z (2*beginAt d N)) x))
      ≤ (N:Rat)*loss d := by
  have e : total (List.range N) (fun _ => loss d) = (N:Rat)*loss d := by
    rw [total_const,List.length_range]
  rw [← e]
  apply union_mean _ _ (light S g v) _ _ _ (fun _ h => light_rate S g v (List.mem_range.mp h))
  intro x hx bad
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨i,hi,f⟩ := List.any_eq_true.mp a
  have u := increases hx (Nat.mul_le_mul_left 2 (Nat.le_of_lt (earlier (List.mem_range.mp hi))))
    (Nat.le_refl _)
  exact ⟨i,hi,decide_eq_true ⟨Rat.le_trans u (of_decide_eq_true b),Option.isNone_iff_eq_none.mp f⟩⟩

end EH26.Slack.Slots
