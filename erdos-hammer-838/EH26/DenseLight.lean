module

public import EH26.DenseAlbum

/-! The exception list of a cutting need not be a sublist in the
observation interface. Nonnegativity of the extended posterior
therefore matters even at points outside the sampled support. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Observe
open Geo.Words.Game.Marker EH25.Geo
open scoped Classical
variable {X : Type} {k d : Nat} {F : Band.Frame k d} {P : Band.Posterior F}

theorem outside (m : Move P) (x : Point) (u : m.test.Y)
    (h : m.test.C.sees x u) : 0 < m.test.C.width x := by
  cases m with
  | side _ _ => exact show (0:Rat) < 1 by decide
  | regular r =>
    cases r with
    | split _ _ _ _ c =>
      have e := of_decide_eq_true h.1
      change 0 < c.plan.u _
      grind
    | _ => exact show (0:Rat) < 1 by decide

def Whole (P : Band.Posterior F) := ∀ x, 0 ≤ P.μ x

theorem submass {xs ys : List X} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (f : X → Rat) (nn : ∀ x, 0 ≤ f x) : total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => exact total_nonneg _ _ (fun _ _ => nn _)
  | cons x xs ih =>
    have m := sub List.mem_cons_self
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    obtain ⟨u,v⟩ := List.nodup_cons.mp nd
    have h : xs ⊆ a++b := by
      intro z hz
      have t := sub (List.mem_cons_of_mem x hz)
      have e : z ≠ x := fun e => u (e ▸ hz)
      simp only [List.mem_append,List.mem_cons,e,false_or] at t ⊢
      exact t
    have w := ih v h
    rw [total_append] at w
    rw [total,total_append,total]
    grind

variable (S : Band.Source k d)

def dropped (P : Band.Posterior S.F) (x : Point) : Bool :=
  decide (P.μ x ≤ maxAtom d ∧ (marker S P).see x = none)

theorem low (P : Band.Posterior S.F) (h : Whole P) :
    P.avg (fun x => flag (dropped S P x)) ≤ loss d := by
  have eq : P.avg (fun x => flag (dropped S P x)) = total (P.xs.filter (dropped S P)) P.μ := by
    unfold Band.Posterior.avg
    induction P.xs with
    | nil => rfl
    | cons x xs ih =>
      rw [total,ih]
      cases e : dropped S P x <;> simp [total,e,Registers.flag,Rat.zero_add]
  rw [eq]
  apply Rat.le_trans _ (marker S P).removed
  apply submass ((S.F.valid.sub P.sub).order.nd.filter _) _ _ h
  intro x hx
  obtain ⟨u,e⟩ := List.mem_filter.mp hx
  obtain ⟨lo,r⟩ := of_decide_eq_true e
  exact (marker S P).keep x (List.mem_filter.mpr ⟨u,decide_eq_true lo⟩) r

end EH26.Dense
