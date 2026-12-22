module

public import EH26.AnalyticSums

/-! On a path of cell widths p and ordered label widths q, charge
the total positive deficit. If a large cell has a deficit then
all excesses occur at small cells. Switch signs in that case. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)

variable {X : Type} {l : List X} {p q : X → R} {a : R}

def deficit (l : List X) (p q : X → R) := sumR l (fun x => part (p x-q x))

def entropy (l : List X) (p q : X → R) := sumR l (fun x => p x * L (q x))

theorem deficitNN (l : List X) (p q : X → R) : 0 ≤ deficit l p q :=
  snn _ _ (fun _ _ => partNN _)

theorem swapDeficit (l : List X) (p q : X → R) :
    deficit l p q = deficit l q p + (sumR l p - sumR l q) := by
  unfold deficit
  rw [← subSum,← sadd]
  exact seq_sum _ _ _ (fun x _ => partSwap _ _)

theorem chargeSum (l : List X) (a : R) (p q : X → R) :
    sumR l (fun x => charge a (p x) (q x)) =
      2*entropy l p p + 2*(a*a)*(entropy l p q - entropy l p p - (sumR l p - sumR l q)) := by
  unfold entropy
  simp only [charge,drift,sadd,smul,subSum]
  rw [← subSum l (fun x => p x * L (q x)) (fun x => p x * L (p x))]
  have eq : (fun x => p x * (L (q x) - L (p x))) =
      (fun x => p x * L (q x) - p x * L (p x)) := by funext; grind
  rw [eq]

theorem deficitBound (hp : ∀ x ∈ l, UnitWidth (p x)) (hq : ∀ x ∈ l, UnitWidth (q x))
    (one : sumR l p = 1) (sub : sumR l q ≤ 1) (ha : 2 ≤ a) :
    a*deficit l p q ≤ 2*entropy l p p + 2*(a*a)*(entropy l p q - entropy l p p) := by
  have reduceTo :
      a*deficit l p q ≤ sumR l (fun x => charge a (p x) (q x)) + a*(sumR l p - sumR l q) := by
    by_cases h : ∀ x ∈ l, q x < p x → 2*p x ≤ 1
    · have u : a*deficit l p q ≤ sumR l (fun x => charge a (p x) (q x)) := by
        rw [deficit,← smul]
        apply leSum
        intro x hx
        have t := signed (hp _ hx) (hq _ hx) ha (s:=-1) (.inr rfl) (by
          intro z; exact h x hx (by grind))
        rwa [show -1*(q x-p x) = p x-q x by grind] at t
      have := nnProd (show 0 ≤ a by grind) (show 0 ≤ sumR l p - sumR l q by grind)
      grind
    obtain ⟨x,b⟩ := Classical.not_forall.mp h
    have hx : x ∈ l := Classical.byContradiction (fun t => b (fun hx => False.elim (t hx)))
    have px : q x < p x := Classical.byContradiction (fun t => b (fun _ h => False.elim (t h)))
    have big : ¬2*p x ≤ 1 := fun t => b (fun _ _ => t)
    have u : a*deficit l q p ≤ sumR l (fun y => charge a (p y) (q y)) := by
      rw [deficit,← smul]
      apply leSum
      intro y hy
      have t := signed (hp _ hy) (hq _ hy) ha (s:=1) (.inl rfl) (by
        intro z
        have ne : x ≠ y := by intro e; subst y; grind
        have := pairLe hx hy ne (f:=p) (fun v hv => by have := (hp v hv).1; grind)
        grind)
      rwa [show 1*(q y-p y) = q y-p y by grind] at t
    rw [swapDeficit l p q]
    grind
  rw [chargeSum] at reduceTo
  have v : a ≤ 2*(a*a) := by
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ a by grind)
    grind
  have := mul_le_mul_of_nonneg_right v (show 0 ≤ sumR l p - sumR l q by grind)
  grind

end EH26.Analytic
