module

public import EH25.OptLikelihood
public import EH25.OptUnique
public import EH26.GeoCauchy
public import EH26.GeoProduct

/-! A simultaneous weak law for finitely many additive statistics.
Coordinates need not have the same distribution. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo

abbrev Letter := Option Nat
abbrev Word := Nat → Letter
abbrev Row := Nat → Letter → Rat

def box (as : List Letter) (rs : List Nat) := tables none (fun _ => as) rs

def prob (rs : List Nat) (q : Row) (w : Word) := prod rs fun r => q r (w r)

def read (rs : List Nat) (f : Row) (w : Word) := total rs fun r => f r (w r)

variable {as : List Letter} {rs : List Nat} {q : Row}

theorem nonneg (hn : ∀ r ∈ rs, ∀ x ∈ as, 0 ≤ q r x)
    (w : Word) (hw : ∀ r ∈ rs, w r ∈ as) : 0 ≤ prob rs q w := by
  induction rs with
  | nil => exact show (0:Rat) ≤ 1 by decide
  | cons r rs ih =>
    exact Rat.mul_nonneg (hn r (by simp) _ (hw _ (by simp)))
      (ih (fun s hs => hn s (by simp [hs])) (fun s hs => hw s (by simp [hs])))

theorem supported (hn : ∀ r ∈ rs, ∀ x ∈ as, 0 ≤ q r x)
    (w : Word) (hw : ∀ r ∈ rs, w r ∈ as) (h : 0 < prob rs q w) :
    ∀ r ∈ rs, 0 < q r (w r) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have u := hn r (by simp) _ (hw r (by simp))
    have t := fun s (hs : s ∈ rs) => hn s (by simp [hs])
    have v := fun s (hs : s ∈ rs) => hw s (by simp [hs])
    have b := nonneg t w v
    change 0 < q r (w r)*prob rs q w at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl|a
    · by_cases z : q s (w s) = 0
      · rw [z,Rat.zero_mul] at h; grind
      · grind
    · have pos : 0 < prob rs q w := by
        by_cases z : prob rs q w = 0
        · rw [z,Rat.mul_zero] at h; grind
        · grind
      exact ih t v pos s a

private theorem split_box {r : Nat} (_hr : r ∉ rs) (g : Word → Rat)
    (t : Letter → Word → Rat)
    (e : ∀ x w, g (fun i => if i = r then x else w i) = t x w) :
    total (box as (r::rs)) g = total as (fun x => total (box as rs) (t x)) := by
  unfold box
  rw [tables]
  exact (grid_sum as (box as rs) (fun x w i => if i = r then x else w i) g).trans
    (total_eq _ _ _ fun x _ => total_eq _ _ _ fun w _ => e x w)

private theorem update_prod {r : Nat} (hr : r ∉ rs) (x : Letter) (w : Word) :
    prob (r::rs) q (fun i => if i = r then x else w i) = q r x * prob rs q w := by
  unfold prob
  simp only [prod]
  exact congrArg (q r x * ·) (prod_eq _ _ _ fun i hi => by simp only [if_neg (show i ≠ r by grind)])

private theorem update_read {r : Nat} (hr : r ∉ rs) (x : Letter) (w : Word) :
    read (r::rs) q (fun i => if i = r then x else w i) = q r x + read rs q w := by
  unfold read
  simp only [total]
  exact congrArg (q r x + ·) (total_eq _ _ _ fun i hi => by simp only [if_neg (show i ≠ r by grind)])

theorem normalized (nd : rs.Nodup) (h : ∀ r ∈ rs, total as (q r) = 1) :
    total (box as rs) (prob rs q) = 1 := by
  induction rs with
  | nil => simp [box,tables,prob,prod,total]; grind
  | cons r rs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    specialize ih d (fun s hs => h s (by simp [hs]))
    rw [split_box n _ (fun x w => q r x * prob rs q w) (update_prod n)]
    simpa only [total_mul,ih,Rat.mul_one] using h r (by simp)

private theorem center {p f : Letter → Rat} {b : Rat}
    (hn : total as p = 1) (hb : total as (fun x => p x * (f x * f x)) ≤ b)
    (z y : Rat) :
    total as (fun x => p x * ((z + f x - weighted as p f)*(z + f x - weighted as p f)+y))
      ≤ z*z + (b+y) := by
  let m := weighted as p f
  have e : total as (fun x => p x * ((z + f x - m)*(z + f x - m)+y)) =
      total as (fun x => p x * (f x * f x)) +
      (2*(z-m))*m + ((z-m)*(z-m)+y) := by
    calc
      _ = total as (fun x => p x * (f x * f x) + (2*(z-m))*(p x*f x) +
          ((z-m)*(z-m)+y)*p x) := total_eq _ _ _ (by intros; grind)
      _ = _ := by rw [total_add,total_add,total_mul,total_mul,hn,Rat.mul_one]; rfl
  rw [e]
  have := sq_nn m
  grind

theorem moment (nd : rs.Nodup) (hn : ∀ r ∈ rs, ∀ x ∈ as, 0 ≤ q r x)
    (h : ∀ r ∈ rs, total as (q r) = 1) (f : Row) (b : Nat → Rat)
    (hb : ∀ r ∈ rs, total as (fun x => q r x * (f r x * f r x)) ≤ b r)
    (z : Rat) :
    let m := total rs (fun r => weighted as (q r) (f r))
    total (box as rs) (fun w => prob rs q w *
      ((z+read rs f w-m)*(z+read rs f w-m))) ≤ z*z + total rs b := by
  dsimp only
  induction rs generalizing z with
  | nil => simp [box,tables,prob,prod,total,read]; grind
  | cons r rs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    specialize ih d (fun s hs => hn s (by simp [hs])) (fun s hs => h s (by simp [hs]))
      (fun s hs => hb s (by simp [hs]))
    let a := fun x => z + f r x - weighted as (q r) (f r)
    let m := total rs (fun s => weighted as (q s) (f s))
    rw [split_box n _ (fun x w => q r x *
      (prob rs q w * ((a x+read rs f w-m)*(a x+read rs f w-m)))) ?_]
    · apply Rat.le_trans _ (center (h r (by simp)) (hb r (by simp)) z (total rs b))
      apply total_le
      intro x hx
      rw [total_mul]
      exact Rat.mul_le_mul_of_nonneg_left (ih (a x)) (hn r (by simp) _ hx)
    · intro x w
      rw [update_prod n,update_read n,total]
      unfold a m
      grind

def Deviation (as : List Letter) (rs : List Nat) (q f : Row) (w : Word) :=
  read rs f w - total rs (fun r => weighted as (q r) (f r))

def Good (as : List Letter) (rs : List Nat) (q : Row) (fs : Nat → Row)
    (k : Nat) (u : Rat) (w : Word) :=
  0 < prob rs q w ∧ ∀ j < k, -u < Deviation as rs q (fs j) w ∧ Deviation as rs q (fs j) w < u

theorem typical (nd : rs.Nodup) (hn : ∀ r ∈ rs, ∀ x ∈ as, 0 ≤ q r x)
    (h : ∀ r ∈ rs, total as (q r) = 1) (fs : Nat → Row) (b : Nat → Rat)
    (hb : ∀ j, ∀ r ∈ rs, total as (fun x => q r x * (fs j r x * fs j r x)) ≤ b r)
    (k : Nat) (u : Rat) (pu : 0 < u) (room : 2*k*total rs b ≤ u*u) :
    ∃ ts : List Word, ts.Sublist (box as rs) ∧
      (∀ w ∈ ts, Good as rs q fs k u w) ∧ 1 ≤ 2*total ts (prob rs q) := by
  classical
  let G := Good as rs q fs k u
  let ts := (box as rs).filter fun w => decide (G w)
  refine ⟨ts,List.filter_sublist,fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2,?_⟩
  let d := fun j w => Deviation as rs q (fs j) w
  let F := fun w j => prob rs q w * (d j w*d j w)
  have mom : total (box as rs) (fun w => total (List.range k) (F w)) ≤ k*total rs b := by
    rw [total_swap]
    have a := total_mono_bound (List.range k) (fun j => total (box as rs) (fun w => F w j))
      (total rs b) (fun j _ => by
        simpa only [Rat.zero_add,Rat.zero_mul,F,d,Deviation] using moment nd hn h (fs j) b (hb j) 0)
    rwa [List.length_range] at a
  let g := fun w => if G w then prob rs q w else 0
  have eq : total (box as rs) g = total ts (prob rs q) := by
    unfold ts g
    generalize box as rs = ws
    induction ws with
    | nil => rfl
    | cons w ws ih => by_cases hw : G w <;> simp [hw,total,ih,Rat.zero_add]
  have t := total_le (box as rs) (fun w => (u*u)*prob rs q w)
    (fun w => (u*u)*g w + total (List.range k) (F w)) (by
      intro w hw
      have nn := nonneg hn w ((tables_iff _ _ _ nd w).mp hw).1
      have pos := fun j (_ : j ∈ List.range k) => Rat.mul_nonneg nn (sq_nn (d j w))
      have ne : 0 ≤ total (List.range k) (F w) := total_nonneg _ _ pos
      dsimp only [g]
      split
      · grind
      · next bad =>
          by_cases pp : 0 < prob rs q w
          · have fail : ∃ j, j < k ∧ ¬(-u < d j w ∧ d j w < u) := by
              apply Classical.byContradiction
              intro no
              exact bad ⟨pp, fun j hj => Classical.byContradiction fun v => no ⟨j,hj,v⟩⟩
            obtain ⟨j,hj,e⟩ := fail
            have a : F w j ≤ total (List.range k) (F w) :=
              Cutting.item_le pos (List.mem_range.mpr hj)
            have r : u*u ≤ d j w*d j w := by
              by_cases l : d j w < u
              · have := Rat.mul_nonneg (show 0 ≤ -d j w-u by grind) (show 0 ≤ -d j w+u by grind)
                grind
              · have := Rat.mul_nonneg (show 0 ≤ d j w-u by grind) (show 0 ≤ d j w+u by grind)
                grind
            have := Rat.mul_le_mul_of_nonneg_left r nn
            unfold F at a
            grind
          · rw [show prob rs q w = 0 by grind]; grind)
  rw [total_add,total_mul,total_mul,normalized nd h,eq] at t
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pu pu)
  grind

end EH26.Geo.Words
