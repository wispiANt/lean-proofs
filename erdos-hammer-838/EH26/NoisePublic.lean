module

public import EH26.NoiseMoment

/-! The public answer has a bounded statistic estimating the rank of the
true cell, uniformly over all functions of the hidden label. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical

variable {X : Type} {k d i t : Nat} {F : Frame k d} {P : Posterior F}

theorem public_mean (C : Channel P X) (z : X → Rat) (f : Point → Rat) :
    C.publicLaw.mean (fun a => (C.update a).avg (fun x => f x * z a)) =
      total P.xs (fun x => f x * total C.options (fun a => C.base a * C.rate x a * z a)) := by
  simp only [Channel.publicLaw,mean_law,← total_mul]
  rw [total_swap P.xs]
  apply total_eq
  intro a ha
  by_cases h : 0 < C.mass a
  · simp only [Channel.update,dif_pos h,Posterior.avg,Rat.mul_assoc]
    rw [total_mul,C.retained,← Rat.mul_assoc (C.mass a),Rat.mul_inv_cancel _ (Rat.ne_of_gt h),
      Rat.one_mul,← total_mul]
    exact total_eq _ _ _ fun _ _ => by grind
  have e : C.mass a = 0 := Rat.le_antisymm (Rat.not_lt.mp h) (C.mass_nn _)
  rw [e,Rat.mul_zero,Rat.zero_mul]
  have w : (0:Rat) = total P.xs (fun _ => 0) := by rw [total_const,Rat.mul_zero]
  rw [w]
  apply total_eq
  intro x hx
  have le : C.rate x a ≤ C.mass a :=
    Cutting.item_le (w:=fun y => C.rate y a) (fun y hy => C.rate_nn y hy a) hx
  have := C.rate_nn x hx a
  rw [show C.rate x a = 0 by grind,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]

theorem public_stage (S : Stage P) (z : S.Y → Rat) (g : Point → Rat)
    (p : ∀ y, -3 ≤ z y ∧ z y ≤ 3)
    (h : ∀ x ∈ P.xs, total S.C.options (fun a => S.C.base a * S.C.rate x a * z a) =
      P.μ x * g x) :
    ∃ u : Nat → Rat, (∀ j, -3 ≤ u j ∧ u j ≤ 3) ∧ ∀ f : Point → Rat,
      S.law.mean (fun j => (S.after j).avg (fun x => f x * u j)) =
        P.avg (fun x => f x * g x) := by
  let u := fun j => match S.read j with
    | some a => z a
    | none => 0
  refine ⟨u,fun j => by unfold u; split; exact p _; grind,?_⟩
  intro f
  rw [Stage.law,mean_image]
  have e : S.C.publicLaw.mean (fun a => (S.after (S.name a)).avg (fun x => f x * u (S.name a))) =
      S.C.publicLaw.mean (fun a => (S.C.update a).avg (fun x => f x * z a)) := by
    apply congr_mean
    intro a ha
    simp only [u,S.decode ha,S.next ha]
  rw [e,public_mean]
  apply total_eq
  intro x hx
  rw [h x hx]
  grind

theorem dense_row (A : Dense P t i) (a : Rat) (ha : a ∈ A.cuts) (p : 0 ≤ a) (q : a ≤ 1)
    (x : Point) (hx : x ∈ P.xs) :
    total A.channel.options (fun b => A.channel.base b * A.channel.rate x b *
      score A.samples a b.1.1) =
    P.μ x * (2*A.intervals.start x + A.u (P.square t i x) - 1) := by
  let l := A.intervals.start x
  let w := A.u (P.square t i x)
  let v := P.μ x / w
  have lw : 0 < w := A.intervals.pos _ hx
  have h (b : Dense.Answer) :
      A.channel.base b * A.channel.rate x b * score A.samples a b.1.1 =
        bit (A.extra x b.1.1 = b.2) *
          (b.1.2 * (inside l (l+w) b.1.1 * score A.samples a b.1.1) * v) := by
    change b.1.2 * (if A.allowed x b then v else 0) * _ = _
    simp only [Dense.allowed,Intervals.sees,decide_eq_true_eq,inside,l,w]
    unfold bit
    grind
  rw [total_eq _ _ _ (fun b _ => h b)]
  simp only [Dense.channel,grid_sum,Observe.delta List.nodup_range (A.range hx _)]
  have r : A.samples.mean (fun y => inside l (l+w) y * score A.samples a y) =
      (l+w-l)*(l+(l+w)-1) :=
    moment A.cuts ha (List.mem_flatMap.mpr ⟨_,hx,by simp [l]⟩)
      (List.mem_flatMap.mpr ⟨_,hx,by simp [l,w]⟩) p q (A.intervals.lower _ hx)
      (by grind) (A.intervals.upper _ hx)
  rw [Law.mean,sum_total] at r
  rw [total_right,r]
  have : v*w = P.μ x := Rat.div_mul_cancel (Rat.ne_of_gt lw)
  change _ = P.μ x * (2*l + w - 1)
  grind

theorem dense_public (A : Dense P t i) :
    ∃ u : Nat → Rat, (∀ j, -3 ≤ u j ∧ u j ≤ 3) ∧ ∀ f : Point → Rat,
      (Stage.observe A).law.mean (fun j => ((Stage.observe A).after j).avg (fun x => f x * u j)) =
        P.avg (fun x => f x * (2*A.intervals.start x + A.u (P.square t i x) - 1)) := by
  obtain ⟨y,hy⟩ := has_label P
  have p := A.intervals.lower _ hy
  have q : A.intervals.start y ≤ 1 := by
    have := A.intervals.upper _ hy
    have := A.intervals.pos _ hy
    grind
  exact public_stage (Stage.observe A) (fun b : Dense.Answer => score A.samples
    (A.intervals.start y) b.1.1) _ (fun _ => score_bound _ p q _)
    (dense_row A _ (List.mem_flatMap.mpr ⟨_,hy,by simp⟩) p q)

end EH26.Noise
