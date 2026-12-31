module

public import Mathlib.Data.Finset.Card

/-! Backward determination for Ye, §4, Lemma 2. Offers are listed latest first.
An edge includes its offer identity, so the result recovers the assigned color. -/

@[expose] public section
namespace AsymmetricCovering

structure Offers (E V B A : Type) where
  vertices : E → Finset V
  reads : E → Finset B
  eligible : E → (B → A) → Prop
  localTest : ∀ e t t', (∀ b ∈ reads e, t b = t' b) → (eligible e t ↔ eligible e t')

namespace Offers
variable {E V B A : Type} [DecidableEq V] [DecidableEq B]
variable (o : Offers E V B A)

noncomputable def step (e : E) (t : B → A) (s : V → Option E) (v : V) : Option E := by
  classical
  exact if v ∈ o.vertices e ∧ o.eligible e t ∧ (∀ w ∈ o.vertices e, s w = none)
    then some e else s v

noncomputable def run (t : B → A) : List E → V → Option E
  | [] => fun _ => none
  | e :: es => o.step e t (run t es)

def queries : List E → Finset V → Finset B
  | [], _ => ∅
  | e :: es, S =>
    if Disjoint S (o.vertices e) then queries es S
    else o.reads e ∪ queries es (S ∪ o.vertices e)

theorem simultaneous (es : List E) (S : Finset V) (t t' : B → A)
    (agree : ∀ b ∈ o.queries es S, t b = t' b) :
    ∀ v ∈ S, o.run t es v = o.run t' es v := by
  induction es generalizing S with
  | nil => intro v _; rfl
  | cons e es ih =>
    intro v hv
    rw [run, run]
    rw [queries] at agree
    split at agree
    next hd =>
      have hn := Finset.disjoint_left.mp hd hv
      simp [step, hn, ih S agree v hv]
    next =>
      have ht := o.localTest e t t' (fun b hb => agree b (Finset.mem_union_left _ hb))
      have hs := ih (S ∪ o.vertices e) (fun b hb => agree b (Finset.mem_union_right _ hb))
      have he : (∀ w ∈ o.vertices e, o.run t es w = none) ↔
          (∀ w ∈ o.vertices e, o.run t' es w = none) := by
        apply forall_congr'
        intro w
        apply forall_congr'
        intro hw
        rw [hs w (Finset.mem_union_right _ hw)]
      classical
      simp only [step, ht, he, hs v (Finset.mem_union_left _ hv)]

end Offers
end AsymmetricCovering
