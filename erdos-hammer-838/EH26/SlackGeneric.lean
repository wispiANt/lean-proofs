module

public import EH26.SlackFee

/-! Avoid every midpoint boundary in a finite family of grids at
once. Move towards a point that is not at the median in either order. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


theorem Approaches.ne {f : Nat → Rat} {a b : Rat}
    (p : Approaches f (R.rat a)) (h : a ≠ b) : Eventually fun n => f n ≠ b := by
  by_cases q : a < b
  · exact (p.rat_lt q).mono fun _ w => by grind
  exact (p.lt_rat (show b < a by grind)).mono fun _ w => by grind

theorem mesh_zero : Approaches R.mesh (R.rat 0) := by
  have c : Cauchy R.mesh := by
    intro ε h
    obtain ⟨N,f⟩ := R.fine h
    exact ⟨N,fun i hi j _ => by have := f i hi; have := R.mesh_pos j; grind⟩
  refine ⟨⟨R.mesh,c⟩,rfl,Quotient.sound (s:=Seq.equiv) ?_⟩
  change Seq.Same ⟨R.mesh,c⟩ (Seq.const 0)
  constructor
  · rintro ⟨ε,h,w⟩
    obtain ⟨n,p⟩ := w.some
    change ε ≤ 0 - R.mesh n at p
    have := R.mesh_pos n; grind
  rintro ⟨ε,h,w⟩
  obtain ⟨n,p,u⟩ := (w.and (R.fine h)).some
  change ε ≤ R.mesh n - 0 at p
  grind

def shift (P : Posterior F) (y : Point) (n : Nat) (x : Point) :=
  (1-R.mesh n)*P.μ x + R.mesh n*bit (y=x)

theorem shift_limit (P : Posterior F) (y x : Point) :
    Approaches (fun n => shift P y n x) (R.rat (P.μ x)) := by
  have h := (((Approaches.fixed 1).sub mesh_zero).mul (Approaches.fixed (P.μ x))).add
    (mesh_zero.mul (Approaches.fixed (bit (y=x))))
  rw [R.sub_rat,R.mul_rat,R.mul_rat,R.add_rat,show (1:Rat)-0=1 by grind,
    Rat.one_mul,Rat.zero_mul,Rat.add_zero] at h
  exact h

theorem shift_sum {y : Point} (hy : y ∈ P.xs) (n : Nat) (f : Point → Rat) :
    total P.xs (fun x => shift P y n x * f x) =
      (1-R.mesh n)*P.avg f + R.mesh n*f y := by
  simp only [shift,Rat.add_mul,Rat.mul_assoc,total_add,total_mul,
    delta (F.valid.sub P.sub).order.nd hy]
  rfl

def shifted {y : Point} (hy : y ∈ P.xs) {n : Nat} (h : R.mesh n < 1) : Posterior F where
  xs := P.xs
  sub := P.sub
  μ := shift P y n
  pos x hx := by
    have := Rat.mul_pos (show 0 < 1-R.mesh n by grind) (P.pos x hx)
    have := Rat.mul_nonneg (Rat.le_of_lt (R.mesh_pos n)) (bit_nn (y=x))
    unfold shift; grind
  normal := by
    have w := shift_sum hy n (fun _ => 1)
    simp only [Rat.mul_one,P.const] at w
    rw [w]; grind

theorem avoid_center (P : Posterior F) (h : 3 ≤ P.xs.length) (i : Nat) :
    ∃ y ∈ P.xs, P.rank i y ≠ 1 ∧ P.rank (i+1) y ≠ 1 := by
  have bad (r : Nat) : ∃ a, ∀ x ∈ P.xs, P.rank r x = 1 → x = a := by
    by_cases w : ∃ a ∈ P.xs, P.rank r a = 1
    · obtain ⟨a,m,e⟩ := w
      refine ⟨a,?_⟩
      intro x hx f
      apply Classical.byContradiction
      intro ne
      rcases F.total (P.sub.subset hx) (P.sub.subset m) ne r with q|q
      · have := P.strict_rank hx m q; grind
      have := P.strict_rank m hx q; grind
    obtain ⟨a,_⟩ := has_label P
    exact ⟨a,fun x hx e => False.elim (w ⟨x,hx,e⟩)⟩
  obtain ⟨a,u⟩ := bad i
  obtain ⟨b,v⟩ := bad (i+1)
  apply Classical.byContradiction
  intro no
  have sub : P.xs ⊆ [a,b] := by
    intro x hx
    by_cases e : P.rank i x = 1
    · simp [u x hx e]
    have z : P.rank (i+1) x = 1 := Classical.byContradiction (fun w => no ⟨x,hx,e,w⟩)
    simp [v x hx z]
  have := Geo.cover (F.valid.sub P.sub).order.nd sub
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem avoid_line {x y : Point} (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (r : Nat) (a : P.rank r y ≠ 1) (ht : 0 < t) (c : Rat) :
    Eventually fun n => Coordinate F P.xs (shift P y n) t r x ≠ c := by
  have ne : Posterior.score F r x y ≠ P.rank r x := by
    by_cases w : x = y
    · subst x; rw [Posterior.self]; exact Ne.symm a
    have := P.bounds hx r
    rw [Posterior.score,if_neg w]
    split <;> grind
  by_cases e : (t:Rat)*P.rank r x = c
  · refine ⟨0,fun n _ k => ?_⟩
    rw [Coordinate,shift_sum hy] at k
    have eq := mul_cancel_p (c:=(t:Rat)) (a:=(1-R.mesh n)*P.rank r x +
      R.mesh n*Posterior.score F r x y) (b:=P.rank r x)
      (by rw [Rat.mul_comm,Rat.mul_comm (P.rank r x)]; exact k.trans e.symm)
      (Rat.natCast_pos.mpr ht)
    exact ne (mul_cancel_p (by grind) (R.mesh_pos n))
  have u : Approaches (fun n => Coordinate F P.xs (shift P y n) t r x)
      (R.rat ((t:Rat)*P.rank r x)) := by
    unfold Coordinate Posterior.rank Posterior.avg
    rw [← R.mul_rat]
    apply (Approaches.fixed _).mul
    apply Approaches.sumRat
    intro z _
    rw [← R.mul_rat]
    exact (shift_limit P y z).mul (Approaches.fixed _)
  exact u.ne e

theorem interiors {y : Point} (hy : y ∈ P.xs)
    (l : P.rank i y ≠ 1) (r : P.rank (i+1) y ≠ 1)
    (ts : List Nat) (positive : ∀ t ∈ ts, 0 < t) :
    Eventually fun n => ∀ h : R.mesh n < 1, ∀ t ∈ ts, Interior (shifted hy h) t i := by
  have all : Eventually fun n => ∀ t ∈ ts, ∀ x ∈ P.xs, ∀ m ∈ List.range t,
      ∀ j, j = i ∨ j = i+1 → Coordinate F P.xs (shift P y n) t j x ≠ 2*(m:Rat) := by
    apply Geo.RealPlane.finite ts
    intro t ht
    apply Geo.RealPlane.finite P.xs
    intro x hx
    apply Geo.RealPlane.finite (List.range t)
    intro m _
    apply ((avoid_line hx hy i l (positive _ ht) (2*(m:Rat))).and
      (avoid_line hx hy (i+1) r (positive _ ht) (2*(m:Rat)))).mono
    intro n b j e
    rcases e with rfl|rfl
    · exact b.1
    exact b.2
  apply all.mono
  intro n b h t ht x hx j e
  obtain ⟨u,v,_⟩ := (shifted hy h).range hx (positive t ht) j
  have ne : (t:Rat) * (shifted hy h).rank j x ≠ 2*((shifted hy h).bin t j x:Rat) :=
    b t ht x hx _ (List.mem_range.mpr u) j e
  grind

end EH26.Slack
