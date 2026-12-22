module

public import EH26.SlackGeneric

/-! Prepare strict room in every surviving atom and avoid
the boundaries of all candidate meshes before choosing a real plan. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


variable {z : Point} {a b : Rat}

structure Room (P Q : Posterior F) (z : Point) (a b : Rat) : Prop where
  member : z ∈ P.xs
  support : Q.xs = P.xs.filter (fun x => decide (x ≠ z))
  large : 3 ≤ 4*a
  unit : b ≤ 1
  gap : (P.xs.length:Rat)*(b-a) ≤ P.μ z
  loss : 1-a ≤ 2*P.μ z
  strict : ∀ x ∈ Q.xs, a * Q.μ x < P.μ x ∧ P.μ x < b * Q.μ x

theorem Room.eventual (h : Room P Q z a b) {f : Nat → Point → Rat}
    (c : ∀ x ∈ Q.xs, Approaches (fun n => f n x) (R.rat (Q.μ x))) :
    Eventually fun n => ∀ x ∈ Q.xs, a * f n x < P.μ x ∧ P.μ x < b * f n x := by
  apply Geo.RealPlane.finite Q.xs
  intro x hx
  have w := (Approaches.fixed a).mul (c x hx)
  have u := (Approaches.fixed b).mul (c x hx)
  rw [R.mul_rat] at w u
  exact (w.rat_lt (h.strict x hx).1).and (u.lt_rat (h.strict x hx).2)

theorem split_sum (hz : z ∈ P.xs) (f : Point → Rat) :
    total (P.xs.filter (fun x => decide (x ≠ z))) f + f z = total P.xs f := by
  have e : ∀ l : List Point, total (l.filter (fun x => decide (x ≠ z))) f +
      total l (fun x => bit (z = x)*f x) = total l f := by
    intro l
    induction l with
    | nil => rw [total,total,Rat.add_zero]; rfl
    | cons x l ih =>
      rw [List.filter_cons,total,total]
      by_cases u : x ≠ z
      · rw [if_pos (decide_eq_true u),total,bit_no (Ne.symm u)]; grind
      have h := Classical.byContradiction u
      rw [if_neg (fun v => u (of_decide_eq_true v)),bit_yes h.symm]; grind
  have h := e P.xs
  rwa [delta (F.valid.sub P.sub).order.nd hz] at h

def omitOne (hz : z ∈ P.xs) (l : P.μ z < 1) : Posterior F where
  xs := P.xs.filter (fun x => decide (x ≠ z))
  sub := List.filter_sublist.trans P.sub
  μ x := (1-P.μ z)⁻¹ * P.μ x
  pos x hx := Rat.mul_pos (Rat.inv_pos.mpr (by grind)) (P.pos _ (List.mem_filter.mp hx).1)
  normal := by
    have h := split_sum hz P.μ
    rw [P.normal] at h
    rw [total_mul,show total (P.xs.filter (fun x => decide (x ≠ z))) P.μ = 1-P.μ z by grind,
      Rat.inv_mul_cancel _ (by grind)]

theorem room (hz : z ∈ P.xs) (l : 8*P.μ z ≤ 1) :
    ∃ a b, Room P (omitOne hz (by have := P.pos z hz; grind)) z a b := by
  let x := P.μ z
  let n := (P.xs.length:Rat)
  let r := x/(2*(n+1))
  have p : 0 < x := P.pos _ hz
  have q : 0 ≤ n := Rat.natCast_nonneg
  have u : 0 < 2*(n+1) := by grind
  have v : 0 < r := div_pos p u
  have t : r*(2*(n+1)) = x := Rat.div_mul_cancel (Rat.ne_of_gt u)
  have := Rat.mul_nonneg (Rat.le_of_lt v) q
  have g : x = P.μ z := rfl
  have s : n = (P.xs.length:Rat) := rfl
  refine ⟨1-x-r,1-x+r,hz,rfl,by grind,by grind,by grind,by grind,?_⟩
  intro y hy
  have d : 0 < 1-P.μ z := by grind
  have py := P.pos y (List.mem_filter.mp hy).1
  have e : (1-P.μ z)*((1-P.μ z)⁻¹*P.μ y) = P.μ y := by
    rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt d),Rat.one_mul]
  have w := Rat.mul_pos v (Rat.mul_pos (Rat.inv_pos.mpr d) py)
  change (1-x-r)*((1-P.μ z)⁻¹*P.μ y) < P.μ y ∧ P.μ y < (1-x+r)*((1-P.μ z)⁻¹*P.μ y)
  unfold x at *
  grind

theorem Room.many (h : Room P Q z a b) (small : ∀ x ∈ P.xs, 8*P.μ x ≤ 1) :
    3 ≤ Q.xs.length := by
  have w : total Q.xs (fun x => 4*Q.μ x) ≤ total Q.xs (fun _ => 1) := by
    apply total_le
    intro x hx
    have t := small x (List.mem_filter.mp (h.support ▸ hx)).1
    have := h.strict x hx
    have := Rat.mul_le_mul_of_nonneg_right h.large (Rat.le_of_lt (Q.pos _ hx))
    have := Q.pos x hx
    grind
  rw [total_mul,Q.normal,total_const,Rat.mul_one,Rat.mul_one] at w
  exact Nat.le_trans (show 3 ≤ 4 by decide)
    (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_ofNat]; exact w))

theorem generic (P : Posterior F) (i : Nat) (small : ∀ x ∈ P.xs, 8*P.μ x ≤ 1)
    (ts : List Nat) (pos : ∀ t ∈ ts, 0 < t) :
    ∃ Q : Posterior F, ∃ z a b, Room P Q z a b ∧ ∀ t ∈ ts, Interior Q t i := by
  obtain ⟨z,hz⟩ := has_label P
  obtain ⟨a,b,w⟩ := room hz (small z hz)
  let Q := omitOne hz (by have := small z hz; grind)
  have w : Room P Q z a b := w
  obtain ⟨y,hy,m,n⟩ := avoid_center Q (w.many small) i
  have e := w.eventual (f:=shift Q y) (fun x _ => shift_limit Q y x)
  obtain ⟨k,p,v,u⟩ := ((R.fine (show (0:Rat) < 1 by decide)).and
    (e.and (interiors hy m n ts pos))).some
  exact ⟨shifted hy p,z,a,b,⟨hz,w.support,w.large,w.unit,w.gap,w.loss,v⟩,u p⟩

end EH26.Slack
