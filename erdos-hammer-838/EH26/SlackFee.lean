module

public import EH26.SlackPrep

/-! Ordinary accounting for the preliminary question. Its entire
posterior ratio, including the label-dependent width, is a side fee. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Potential

def Compatible (S : Stage P) := ∀ r, r < F.q → ∀ x, x ∈ P.xs → ∀ j, Occurs (S.aux r x) j →
    P.avg (fun y => if S.cell r y = S.cell r x then Laws.atom (S.aux r y) j else 0) =
      S.price r x * P.avg (fun y => Laws.atom (S.aux r y) j)

theorem compatible {S : Stage P} (h : S.Proper) : Compatible S := fun r _ => h r

namespace Prep
variable {z x : Point} {a b : Rat} (H : Prep P Q z a b)

def stage : Stage P where
  Y := Option Point
  C := H.channel
  active := F.q
  cell _ _ := 0
  aux _ _ := point 0
  localLaw := by intros; rfl
  cross := by intros; omega
  prior := by intros; rfl

theorem valid : Compatible H.stage := by
  intro r hr x _ j _
  simp only [stage,Stage.price,if_true,if_neg (Nat.ne_of_lt hr),Rat.one_mul]
  erw [if_neg (Nat.ne_of_lt hr)]
  exact (Rat.one_mul _).symm

theorem next : H.stage.after (H.stage.name none) = Q :=
  (H.stage.next H.success).trans H.update

theorem failure_mass (hx : x ∈ P.xs) :
    H.channel.mass (some x) = P.μ x / width P Q x := sum_some hx

theorem omitted : H.channel.base (some z) * cost (H.channel.mass (some z)) = cost (P.μ z) := by
  have no := mt (H.retained H.member).mp (show ¬z ≠ z by simp)
  rw [H.failure_mass H.member]
  change base P Q a (some z) * cost _ = _
  rw [base,if_neg no,Rat.one_mul,width,if_neg no]
  have h := Rat.div_mul_cancel (a:=P.μ z) (show (1:Rat) ≠ 0 by decide)
  rw [Rat.mul_one] at h
  rw [h]

theorem side : fee H.stage ≤ cost (P.μ z) + (P.xs.length:Rat)*(b-a) := by
  rw [charge_as_cost]
  change total (none :: P.xs.map some)
    (fun y => H.channel.base y * cost (H.channel.mass y)) ≤ _
  rw [total,H.mass,mapped]
  have e : cost 1 = 0 := by rw [cost,short (by decide) Rat.le_refl (by grind)]; grind
  rw [e,Rat.mul_zero,Rat.zero_add]
  have h : total P.xs (fun x => bit (z = x) * cost (P.μ z) + (b-a)) =
      cost (P.μ z) + (P.xs.length:Rat)*(b-a) := by
    rw [total_add,delta (F.valid.sub P.sub).order.nd H.member (fun _ => cost (P.μ z)),total_const]
  rw [← h]
  apply total_le
  intro x hx
  by_cases u : z = x
  · rw [← u,H.omitted,bit_yes rfl,Rat.one_mul]
    obtain ⟨y,m⟩ := has_label Q
    have := H.bound m; grind
  have m := (H.retained hx).mpr (Ne.symm u)
  rw [bit_no u,Rat.zero_mul,Rat.zero_add,H.failure_mass hx,H.rate m]
  change base P Q a (some x) * cost (Q.μ x) ≤ _
  rw [base,if_pos m]
  obtain ⟨v,w⟩ := H.bound m
  have := Rat.mul_le_mul_of_nonneg_left (small (Q.pos _ m) (unit_atom Q m))
    (show 0 ≤ width P Q x - a by grind)
  grind

theorem info (p : 1 ≤ 2*a) : information H.stage ≤ 2*(1-a) := by
  apply P.bound
  intro x hx
  have le : a ≤ H.stage.C.width x := by
    change a ≤ width P Q x
    by_cases e : x ∈ Q.xs
    · exact (H.bound e).1
    rw [width,if_neg e]
    obtain ⟨y,m⟩ := has_label Q
    have := H.bound m; have := H.unit; grind
  rw [short (H.stage.C.pos x hx) (H.stage.C.unit x hx) (by grind)]
  grind

def toll (j : Nat) (x : Point) := H.stage.extra j * H.stage.C.width x

theorem charge (p : 1 ≤ 2*a) (n : Nat) :
    H.stage.law.mean (fun j => (H.stage.after j).avg (fun x => value (H.toll j x))) ≤
      2*((n:Rat)*P.μ z + (1/2:Rat)^n + (P.xs.length:Rat)*(b-a) + 2*(1-a)) := by
  have b₀ := H.side
  have c := tail (P.pos z H.member) (unit_atom P H.member) n
  have t := H.info p
  apply Rat.le_trans (b:=2*(fee H.stage + information H.stage)) _ (by grind)
  rw [fee,information,← H.stage.marginal,← Law.add,← Law.scale]
  apply Registers.mono
  intro j h
  rw [← (H.stage.after j).const (value (H.stage.extra j)),← Posterior.add,← Posterior.scale]
  apply Posterior.mono
  intro x hx
  have m := (H.stage.range h).1.subset hx
  have e := (H.stage.range h).2
  have u := H.stage.C.unit x m
  have w := H.stage.C.pos x m
  have := (product e.1 e.2 w u).2
  have := nn e.1 e.2
  unfold toll
  grind

end Prep
end EH26.Slack
