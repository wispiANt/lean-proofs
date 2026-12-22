module

public import EH26.NoisePair

/-! Evaluate the dual test for variation on the shortened transcript.
Only the conditional law at the *realized* cell needs to survive erasure. -/

@[expose] public section
namespace EH26.Noise
open Erdos838.Core EH25.Geo Registers Param
variable {X : Type} {H : Type} [DecidableEq H] (xs : List X) (e : Event X) (v : X → H)

def test (x : X) (j : Nat) :=
  if prob xs e.base e.cell x j < prob xs (pair e.base v) e.cell x j then (1:Rat) else 0

def delta (x y : X) := test xs e v x (e.cell x) - test xs e v x (e.cell y)

theorem delta_le (x y : X) : delta xs e v x y ≤ 1 := by
  unfold delta test
  split <;> split <;> grind

theorem delta_zero {x y : X} (h : e.base x = e.base y)
    (a : e.cell x = e.cell y ∨ v x = v y) : delta xs e v x y + delta xs e v y x = 0 := by
  rcases a with a|a
  · unfold delta; rw [a]; grind
  simp only [delta,test,prob,pair,a,h]
  grind

theorem dual {m : Nat} (small : ∀ x ∈ xs, e.cell x < m)
    (erase : ∀ x ∈ xs, prob xs e.before e.cell x (e.cell x) =
      prob xs (pair e.base v) e.cell x (e.cell x)) :
    total xs (variation xs e m) = twins xs e.base (delta xs e v) := by
  let a := pair e.base v
  let f := test xs e v
  let g := fun x j => discrepancy (prob xs a e.cell x j / prob xs e.base e.cell x j)
  have F (x y) (h : a x = a y) : f x = f y := by
    have b : e.base x = e.base y := congrArg Prod.fst h
    unfold f test
    change (fun j => if _ < prob xs a _ _ _ then _ else _) = _
    simp only [prob,b,h]
    rfl
  have G (x y) (h : a x = a y) : g x = g y := by
    have b : e.base x = e.base y := congrArg Prod.fst h
    simp only [g,prob,b,h]
  have r : loss xs e = total xs (fun x => g x (e.cell x)) := by
    apply total_eq
    intro x hx
    unfold distortion
    rw [erase x hx]
    rfl
  rw [← loss_eq xs e small,r,← posterior_total xs a]
  have q : twins xs e.base (delta xs e v) =
      total xs (fun x => f x (e.cell x)) -
        total xs (fun x => posterior xs e.base x (fun y => f x (e.cell y))) := by
    rw [← total_sub]
    apply total_eq
    intro x hx
    unfold delta
    rw [post_sub,post_const _ _ hx]
  rw [q,← posterior_total xs a (fun x => f x (e.cell x)),← total_sub]
  apply total_eq
  intro x hx
  rw [posterior_cells xs a e.cell m small g G,
    posterior_cells xs a e.cell m small f F,
    posterior_cells xs e.base e.cell m small (fun _ => f x) (by intros; rfl),
    ← total_sub]
  apply total_eq
  intro j _
  unfold g
  rw [weighted (prob_nn _ _ _ _ hx _) (prob_nn _ _ _ _ hx _)]
  change (if 0 ≤ _ then _ else (0:Rat)) =
    prob xs a e.cell x j * (if prob xs e.base e.cell x j < prob xs a e.cell x j then 1 else 0) -
      prob xs e.base e.cell x j * (if prob xs e.base e.cell x j < prob xs a e.cell x j then 1 else 0)
  split <;> split <;> grind

end EH26.Noise
