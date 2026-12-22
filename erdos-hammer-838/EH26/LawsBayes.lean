module

public import EH26.LawsDraw

/-! Cylinder counts on a census, including the case where earlier
chain outcomes are erased after observing their cells. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem equal_prob (xs : List X) (a : X → A) (b : X → B) (c : X → C)
    (z : X) (u : ∀ y ∈ xs, a y = a z ↔ b y = b z) :
    prob xs a c z = prob xs b c z := by
  funext j
  unfold prob freq merge
  congr 1
  · exact total_eq _ _ _ (fun y hy => by simp only [pair,Prod.mk.injEq,u y hy])
  · exact total_eq _ _ _ (fun y hy => by simp only [u y hy])

namespace Census
variable {L : Law X} {m : X → Nat → Law Nat} {is : List Nat} (w : Census L m is)

theorem marginal (f : X → Rat) :
    (empirical w.xs w.pos).mean (fun z => f z.1) = L.mean f := by
  rw [w.mean]
  simp only [Law.constant]

def mass (L : Law X) (m : X → Nat → Law Nat) (a : X → A)
    (z : Path X) (js : List Nat) :=
  L.mean fun x => if a x = a z.1 then prod js (fun j => atom (m x j) (z.2 j)) else 0

theorem cylinder (nd : is.Nodup) {js : List Nat} (sub : js.Sublist is)
    (a : X → A) (b : Path X → B) (z : Path X)
    (shape : ∀ y ∈ w.xs, b y = b z ↔ a y.1 = a z.1 ∧ js.map y.2 = js.map z.2) :
    freq w.xs b (b z) = (w.xs.length:Rat) * mass L m a z js := by
  have h := w.mean (fun y => if a y.1 = a z.1 then agrees js y.2 z.2 else 0)
  rw [empirical_mean] at h
  have e : freq w.xs b (b z) =
      total w.xs (fun y => if a y.1 = a z.1 then agrees js y.2 z.2 else 0) := by
    apply total_eq
    intro y hy
    simp only [shape y hy,agrees]
    split <;> split <;> grind
  rw [e,← Rat.one_mul (total _ _),← Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr w.pos)),
    Rat.mul_assoc,h]
  unfold mass
  congr 1
  apply congr_mean
  intro x _
  by_cases he : a x = a z.1
  · simp only [he,if_true,draws_mean _ _ nd sub]
  · simp only [he,if_false,Law.constant]

theorem factored (nd : is.Nodup) {js : List Nat} {i : Nat} (sub : (js++[i]).Sublist is)
    (a : X → A) (b : Path X → B) (z : Path X)
    (shape : ∀ y ∈ w.xs, b y = b z ↔ a y.1 = a z.1 ∧
      (js++[i]).map y.2 = (js++[i]).map z.2)
    (locality : ∀ y, Occurs L y → a y = a z.1 → ∀ j ∈ js, m y j = m z.1 j) :
    freq w.xs b (b z) = (w.xs.length:Rat) *
      (prod js (fun j => atom (m z.1 j) (z.2 j)) * mass L m a z [i]) := by
  rw [w.cylinder nd sub a b z shape]
  unfold mass
  congr 1
  rw [← Law.scale]
  apply congr_mean
  intro y hy
  by_cases e : a y = a z.1
  · rw [if_pos e,if_pos e,prod_append]
    congr 1
    exact prod_eq _ _ _ (fun j hj => by rw [locality _ hy e _ hj])
  · simp only [e,if_false,Rat.mul_zero]

theorem posterior (nd : is.Nodup) {js : List Nat} {i : Nat} (sub : (js++[i]).Sublist is)
    (a : X → A) (b : Path X → B) (c : X → C) (z : Path X) (hz : z ∈ w.xs)
    (shape : ∀ y ∈ w.xs, b y = b z ↔ a y.1 = a z.1 ∧
      (js++[i]).map y.2 = (js++[i]).map z.2)
    (locality : ∀ y, Occurs L y → a y = a z.1 → ∀ j ∈ js, m y j = m z.1 j) :
    prob w.xs b (fun y => c y.1) z (c z.1) =
      mass L m (pair a c) z [i] / mass L m a z [i] := by
  have e := w.factored nd sub a b z shape locality
  have t := w.factored nd sub (pair a c) (pair b (fun y => c y.1)) z
    (fun y hy => by simp only [pair,Prod.mk.injEq,shape y hy]; grind)
    (fun y hy u => locality y hy (congrArg Prod.fst u))
  have p := freq_p w.xs b z hz
  have ne : mass L m a z [i] ≠ 0 := by
    intro h
    rw [h,Rat.mul_zero,Rat.mul_zero] at e
    exact (Rat.ne_of_gt p) e
  apply mul_cancel_p _ p
  unfold prob
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  change freq w.xs (pair b (fun y => c y.1)) (pair b (fun y => c y.1) z) = _
  rw [t,e]
  have := Rat.div_mul_cancel (a:=mass L m (pair a c) z [i]) ne
  grind

end Census
end EH26.Laws
