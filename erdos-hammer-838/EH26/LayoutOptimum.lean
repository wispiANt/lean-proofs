module

public import EH26.LayoutMaximum
public import EH26.LayoutRestriction

/-! Dual widths and tightness on every positive-probability path, for any finite cover by sets. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X : Type} {xs : List X} {p : X → Rat}

namespace Cover
variable (D : Cover xs)

structure Optimum (p : X → Rat) where
  q : Nat → R
  w : X → R
  nn : ∀ j ∈ D.ids, 0 ≤ q j
  normal : sumR D.ids q = 1
  pos : ∀ x ∈ xs, 0 < w x
  balance : ∀ x ∈ xs, w x * D.inclusion q x = rat (p x)
  feasible : ∀ j ∈ D.ids, sumR (D.path j) w ≤ 1

theorem solve (nd : xs.Nodup) (sub : ∀ j ∈ D.ids, D.path j ⊆ xs)
    (simple : ∀ j ∈ D.ids, (D.path j).Nodup)
    (pos : ∀ x ∈ xs, 0 < p x) (normal : total xs p = 1) : Nonempty (D.Optimum p) := by
  obtain ⟨ys,s,n,e⟩ := expand xs p pos normal
  obtain ⟨q,nn,one,nonneg,nz,upper⟩ := D.maximum ys s
  let g := D.inclusion q
  let w := fun x => rat (p x) * (g x)⁻¹
  have ne (x) (hx : x ∈ xs) : g x ≠ 0 := nz _ (expanded_cover pos n e hx)
  have bal (x) (hx : x ∈ xs) : w x * g x = rat (p x) := by
    have := R.mul_inv (ne x hx)
    unfold w
    grind
  refine ⟨⟨q,w,nn,one,?_,bal,?_⟩⟩
  · intro x hx
    have h : 0 ≤ g x := nonneg x
    have a := bal _ hx
    have b : (0:R) < rat (p x) := (R.lt_rat 0 _).mpr (pos _ hx)
    have u : 0 < g x := by have := ne _ hx; grind
    apply Classical.byContradiction
    intro no
    by_cases l : w x = 0
    · rw [l] at a
      grind
    have v := R.mul_pos (show 0 < - w x by grind) u
    grind
  · intro j hj
    let b := fun x => rat (bit (x ∈ D.path j))
    let f := fun x => b x * (g x)⁻¹ - 1
    have t : sumR ys f ≤ 0 := upper j hj
    rw [e] at t
    have z : sumR xs (fun x => rat (p x) * f x) ≤ 0 :=
      fun a => t (R.mul_pos n a)
    have eq (x) : rat (p x) * f x = b x * w x + (-1) * rat (p x) := by
      unfold w f
      grind
    rw [seq_sum _ _ _ (fun x _ => eq x),sadd,smul,srat,normal] at z
    unfold b at z
    rw [restricted nd (simple _ hj) (sub _ hj),show rat 1 = 1 from rfl] at z
    grind

namespace Optimum
variable {D} (S : D.Optimum p)

def support := D.ids.filter fun j => decide (0 < S.q j)

theorem member {j} : j ∈ S.support ↔ j ∈ D.ids ∧ 0 < S.q j := by
  simp [support]

theorem nd : S.support.Nodup := D.nd.filter _

theorem sum : sumR S.support S.q = 1 := by
  have h := restrict_positive S.q S.nn (fun _ => 1)
  have e (a : R) : a * 1 = a := by grind
  simpa only [e,S.normal] using! h

theorem exact_mass {x} (hx : x ∈ xs) :
    S.w x * sumR S.support (fun j => S.q j * rat (bit (x ∈ D.path j))) = rat (p x) := by
  rw [support,restrict_positive S.q S.nn]
  exact S.balance x hx

theorem visited {x} (hx : x ∈ xs) (h : 0 < p x) : ∃ j ∈ S.support, x ∈ D.path j := by
  apply Classical.byContradiction
  intro no
  have z : sumR S.support (fun j => S.q j * rat (bit (x ∈ D.path j))) = 0 := by
    rw [← szero S.support]
    apply seq_sum
    intro j hj
    rw [bit_no (show x ∉ D.path j from fun a => no ⟨j,hj,a⟩),show rat 0 = 0 from rfl]
    grind
  have b := S.exact_mass hx
  rw [z] at b
  have u : (0:R) < rat (p x) := (R.lt_rat 0 _).mpr h
  grind

theorem mean (a : xs.Nodup) (b : ∀ j ∈ D.ids, (D.path j).Nodup)
    (c : ∀ j ∈ D.ids, D.path j ⊆ xs) (f : X → R) :
    sumR S.support (fun j => S.q j * sumR (D.path j) (fun x => S.w x * f x)) =
    sumR xs (fun x => rat (p x) * f x) := by
  have eq (j) (hj : j ∈ S.support) : S.q j * sumR (D.path j) (fun x => S.w x * f x) =
      sumR xs (fun x => S.q j * (rat (bit (x ∈ D.path j)) * (S.w x * f x))) := by
    have u := (S.member.mp hj).1
    rw [smul,restricted a (b _ u) (c _ u)]
  rw [seq_sum _ _ _ eq,swap]
  apply seq_sum
  intro x hx
  have e (j) : S.q j * (rat (bit (x ∈ D.path j)) * (S.w x * f x)) =
      (S.q j * rat (bit (x ∈ D.path j))) * (S.w x * f x) := by grind
  rw [seq_sum _ _ _ (fun j _ => e j),sright,← S.exact_mass hx]
  grind

theorem tight (a : xs.Nodup) (b : ∀ j ∈ D.ids, (D.path j).Nodup)
    (c : ∀ j ∈ D.ids, D.path j ⊆ xs) (normal : total xs p = 1)
    {j} (hj : j ∈ S.support) : sumR (D.path j) S.w = 1 := by
  have e (x : R) : x * 1 = x := by grind
  have m := S.mean a b c (fun _ => 1)
  simp only [e,srat,normal] at m
  let f := fun i => S.q i + (-1) * (S.q i * sumR (D.path i) S.w)
  have z : sumR S.support f = 0 := by
    unfold f
    rw [sadd,smul,m,S.sum,show rat 1 = 1 from rfl]
    grind
  have nn (i) (hi : i ∈ S.support) : 0 ≤ f i := by
    obtain ⟨u,h⟩ := S.member.mp hi
    have g := S.feasible _ u
    unfold f
    by_cases w : sumR (D.path i) S.w = 1
    · rw [w]; grind
    have := R.mul_pos h (show 0 < 1 - sumR (D.path i) S.w by grind)
    grind
  have l := item nn hj
  rw [z] at l
  obtain ⟨u,h⟩ := S.member.mp hj
  have g := S.feasible _ u
  apply Classical.byContradiction
  intro no
  have := R.mul_pos h (show 0 < 1 - sumR (D.path j) S.w by grind)
  unfold f at l
  grind

end Optimum
end Cover

end EH26.Slack.Construction
