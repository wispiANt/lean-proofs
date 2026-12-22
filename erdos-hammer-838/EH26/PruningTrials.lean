module

public import EH26.PruningResult

/-! The per-band active count has a deterministic sum bound. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open scoped Classical

def hits (a : Nat → Nat) (b : Nat) (js : List Nat) :=
  (js.filter fun i => decide (a i = b)).length

theorem count_hits (a : Nat → Nat) (b : Nat) (js : List Nat) :
    (hits a b js:Rat) = total js (fun i => if a i = b then 1 else 0) := by
  induction js with
  | nil => simp [hits,total]
  | cons i js ih =>
    unfold hits at *
    rw [List.filter_cons,total]
    by_cases e : a i = b <;> simp [e,ih] <;> grind

private theorem one_hit (n : Nat) {bs : List Nat} (nd : bs.Nodup) :
    total bs (fun b => if n = b then 1 else 0) ≤ 1 := by
  induction bs with
  | nil => rw [total]; decide
  | cons b bs ih =>
    obtain ⟨h,l⟩ := List.nodup_cons.mp nd
    rw [total]
    by_cases e : n = b
    · have z : total bs (fun i => if n = i then (1:Rat) else 0) = total bs (fun _ => 0) :=
        total_eq _ _ _ (fun i hi => if_neg (fun q : n = i => h ((q.symm.trans e) ▸ hi)))
      rw [z,total_const,if_pos e,Rat.mul_zero,Rat.add_zero]
      exact Rat.le_refl
    rw [if_neg e,Rat.zero_add]; exact ih l

theorem budget (a : Nat → Nat) (q n : Nat) :
    total (List.range q) (fun b => (hits a b (List.range n):Rat)) ≤ n := by
  simp only [count_hits]
  rw [total_swap]
  have r := total_le (List.range n) _ (fun _ => 1)
    (fun i _ => one_hit (a i) (List.nodup_range (n:=q)))
  rw [total_const,List.length_range,Rat.mul_one] at r
  exact r

theorem expenses {X : Type} {k d : Nat} {s : Laws.Source X k d} (w : s.Sample)
    (a : X → Nat → Nat) (n J : Nat) :
    (s.F.q:Rat)*J * Dense.charge (Dense.Album.paths w)
      (fun x => decide (J < hits (a x.1.1) x.2 (List.range n))) ≤ n := by
  let B := List.range s.F.q
  let f (x : Grid X) := flag (decide (J < hits (a x.1.1) x.2 (List.range n)))
  have bound (x : Laws.Path X) :
      (J:Rat)*total B (fun b => f (x,b)) ≤ n := by
    apply Rat.le_trans _ (budget (a x.1) s.F.q n)
    rw [← total_mul]
    apply total_le
    intro b _
    simp only [f,flag,decide_eq_true_eq]
    split
    · rename_i h
      rw [Rat.mul_one]
      exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt h)
    rw [Rat.mul_zero]; exact Rat.natCast_nonneg
  have t := total_le w.xs _ (fun _ => (n:Rat)) (fun x _ => bound x)
  rw [total_mul,total_const] at t
  rw [Dense.charge,empirical_mean]
  change (s.F.q:Rat)*J*(((grid w.xs B Prod.mk).length:Rat)⁻¹ *
    total (grid w.xs B Prod.mk) f) ≤ n
  rw [grid_len,grid_sum,show B.length = s.F.q from List.length_range,Rat.natCast_mul]
  have p := Rat.natCast_pos.mpr w.pos
  have q := Rat.natCast_pos.mpr s.F.many
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p q)
  have aux (a b c e : Rat) (p : 0 < a*b) :
      a*b*(b*c*((a*b)⁻¹*e)) = b*(c*e) := by
    rw [show a*b*(b*c*((a*b)⁻¹*e)) = (a*b*(a*b)⁻¹)*(b*(c*e)) by grind,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.one_mul]
  rw [aux _ _ _ _ (Rat.mul_pos p q)]
  have := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt q)
  grind

open Cells.Grid (active logL)
open Param
theorem expenses_rate (k m : Nat) {ε : Rat} (p : 0 < ε) :
    Eventually fun d => ∀ S : Band.Source k d, ((2*Observe.beginAt d m:Nat):Rat) ≤
      S.F.q*(active d:Rat)*ε := by
  obtain ⟨r,_,_,h⟩ := EH25.Opt.Log.huge ε ((10*m*inverseScale k:Nat):Rat) p 1
  apply (Param.grows (r+1)).map
  intro d e S
  have l : r ≤ logL d^2 := by
    have a : 0 < logL d := by unfold logL; omega
    have t := Nat.pow_le_pow_right a (by decide : 1 ≤ 2)
    rw [Nat.pow_one] at t
    have := e.2.1
    omega
  have c := Slack.Slots.clock_size m (Observe.hd S)
  have g := Nat.mul_le_mul_left (10*m) (Nat.mul_le_mul_right (logL d^7) (source_bounds S).1)
  have a : 2*Observe.beginAt d m ≤ S.F.q*logL d^7*(10*m*inverseScale k) :=
    Nat.le_trans c (Nat.le_trans g (by grind))
  have u := Rat.natCast_le_natCast.mpr a
  have v := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.le_of_lt h) (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr l) (Rat.le_of_lt p)))
    (Rat.natCast_nonneg (a:=S.F.q*logL d^7))
  rw [Rat.natCast_mul (S.F.q*logL d^7)] at u
  rw [Cells.Grid.active,show 9 = 7+2 by decide,Nat.pow_add,Rat.natCast_mul]
  rw [Rat.natCast_mul S.F.q] at u v
  grind

end EH26.Packets
