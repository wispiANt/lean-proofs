module

public import EH26.Reach62

/-! The deterministic row uses actual moves. It shares the same boundary
relation with answered passes in either direction. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pass62
open Std Lean.Grind Linear Trajectory Cert50 Valued
open EH25.SweepOnline EH26.Sweep.Scalar
open Valued.Indexed hiding Index Source
open Det53 Forward56
variable {A B C G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] (U : Ultra Trials) (l : Round A B) (p : Plan C)
  (recipe : Recipe C) (T : Tests) {n : Nat}
local notation "K" => Scalar U
local notation "V" => valuation U
local notation "L" => Word53.lower p.source

def Restores (paint : Index → C) (b : Entries G) (ms : Marks G)
    (test : C → Formula) :=
  ∀ (v : Nat → Tape K) (a : Entries (Gamma U)),
    (Value55.selected V L paint (v ∘ ix) a (sites n)).report =
      (Value55.template paint (sites n) b ms).report →
    ∀ y : List K, y.length = p.shared →
    let w := bindWorld (world (Value55.data (sites n) (v ∘ ix) a)) y
    eval V (w (.base ()) []) p.common →
    ∀ z : Index → Vec K l.width, ∀ us, us.Sublist (sites n) →
      (∀ x ∈ us, ∃ i : Fin (sites n).length, (sites n).get i = x ∧
        eval V (bindWorld w (List.ofFn (z x)) (.base ()) [i]) (test (paint x))) →
      recipe.fill (Linear.divisible U) a.common (us.map fun x => (paint x,a.site x)) =
        Value55.actual V T (fun x => Trajectory.push (pad (z x)) (v (ix x))) us

theorem fixed {s : Schedule A} (fine : Fine U) (hn : 0 < n) (div : Divisible G)
    {R : (Nat → A) → Marks G → Prop} {S : (Nat → B) → Marks G → Prop}
    (prev : Reach U n s L R)
    (step : ∀ a ms, R a ms → ∃ (paint : Index → C) (b : Entries G) (test : C → Formula),
      Word53.word p.source (Value55.template paint (sites n) b ms).report ∧
      (∀ x ∈ sites n, ∀ c, l.prior c = a (ix x) → c = l.extend (a (ix x))) ∧
      (∀ x ∈ sites n, (paint x,l.width,test (paint x)) ∈ p.sites) ∧
      Restores U l p recipe T (n:=n) paint b ms test ∧
      S (l.extend ∘ a) (recipe.back div (Value55.template paint (sites n) b ms)).tests) :
    Reach U n (.play s l) T S := by
  unfold Reach at *
  rw [Wins]
  apply prev.weaken
  rintro r v ⟨a,ms,h,state⟩
  obtain ⟨paint,b,test,pass,one,listed,localRule,next⟩ := step _ _ h
  have k := Boundary60.fixed U s l r v ix (sites n) (a ∘ ix) paint p b ms div recipe T
    fine.tall state (by simpa using hn) pass one test listed (localRule v)
  have win := k.play fine
  rw [positions] at win
  obtain ⟨pol,play⟩ := win
  exact ⟨pol,fun ts played => ⟨_,_,next,play ts played⟩⟩

end EH26.Frame.Pass62
