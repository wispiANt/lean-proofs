module

public import EH26.AnalyticLaw

/-! The log-cost range and comparison with the actual dyadic lines. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)
open EH25.Opt (cap)
open Cells.Grid (loglog)
variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}

variable (A : Layout P t i)

def avg (P : Posterior F) (f : Point → R) :=
  sumR P.xs (fun x => R.rat (P.μ x) * f x)

theorem avgLe {f g : Point → R} (h : ∀ x ∈ P.xs, f x ≤ g x) : avg P f ≤ avg P g :=
  leSum fun x hx => mul_le_mul_of_nonneg_left (h _ hx) (castLe (Rat.le_of_lt (P.pos x hx)))

theorem avgCast (P : Posterior F) (f : Point → Rat) :
    R.rat (P.avg f) = avg P (fun x => R.rat (f x)) := by
  simp only [avg,Posterior.avg,R.mul_rat,srat]

theorem avgConst (P : Posterior F) (c : R) : avg P (fun _ => c) = c := by
  rw [avg,sright,srat,P.normal]
  change (1:R)*c=c; grind

theorem avgAdd (P : Posterior F) (f g : Point → R) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  rw [avg,avg,avg,← sadd]
  exact seq_sum _ _ _ fun _ _ => by grind

theorem upperRate : cellRate A ≤ R.rat (cap k:Rat) := by
  rw [cellRate,averageRate A]
  have eq : sumR A.ids (fun j => wt A j * R.rat (cap k:Rat)) = R.rat (cap k:Rat) := by
    rw [sright,wtSum]; grind
  rw [← eq]
  apply leSum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (wtNN A hj)
  have b : entropy (A.path j) (cell A) (cell A) ≤ sumR (A.path j) (fun _ => 1) := by
    apply leSum
    intro x hx
    have p : UnitWidth (cell A x) := unit A.windows (A.legal _ hj hx)
    have := high p; have := p.1; grind
  rw [constSum] at b
  have := castLe (Rat.natCast_le_natCast.mpr (shortPath A hj))
  grind

theorem cover {x y} (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (xy : P.Cross t i x y) : 1 ≤ L (cell A x)+L (cell A y) := by
  have w : cell A x + cell A y ≤ 1 := by
    have := A.lower x hx; have := A.upper y hy; have := A.apart x hx y hy xy
    unfold cell width Layout.windows; dsimp only; grind
  have := low (show UnitWidth (cell A x) from unit A.windows hx)
  have := low (show UnitWidth (cell A y) from unit A.windows hy)
  grind

theorem coverAvg : R.rat (P.double (P.comparable t i)) ≤ 2*cellRate A := by
  let f := fun x => L (cell A x)
  have both : R.rat (P.double (P.comparable t i)) ≤
      avg P (fun x => avg P (fun y => f x + f y)) := by
    rw [Posterior.double,avgCast]
    apply avgLe
    intro x hx
    rw [avgCast]
    apply avgLe
    intro y hy
    change R.rat (bit (P.Cross t i x y ∨ P.Cross t i y x)) ≤ f x + f y
    by_cases h : P.Cross t i x y ∨ P.Cross t i y x
    · rw [bit_yes h]
      change 1 ≤ L (cell A x)+L (cell A y)
      rcases h with h|h
      · exact cover A hx hy h
      have := cover A hy hx h; grind
    rw [bit_no h]
    change 0 ≤ L (cell A x)+L (cell A y)
    have := nn (show UnitWidth (cell A x) from unit A.windows hx)
    have := nn (show UnitWidth (cell A y) from unit A.windows hy)
    grind
  simp only [avgAdd,avgConst] at both
  change _ ≤ 2*avg P f
  grind

theorem lowerRate (fine : 32 ≤ (t:Rat)*Param.density d)
    (rich : 7*Param.density d ≤ 8*P.density i) :
    R.rat (Param.density d) ≤ 3*cellRate A := by
  have b : 2*Param.density d ≤ 3*P.double (P.comparable t i) := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr A.grid)
    have := P.dense A.grid i
    have := Rat.mul_le_mul_of_nonneg_left rich (Rat.natCast_nonneg (a:=t))
    grind
  have := castLe b
  rw [← R.mul_rat,← R.mul_rat] at this
  change 2*R.rat (Param.density d) ≤ 3*R.rat (P.double (P.comparable t i)) at this
  have := coverAvg A; grind

theorem hasLine : ∃ j : Point → Nat, cellRate A ≤ 2*A.infoR j := by
  let test := fun (x : Point) (n : Nat) =>
    L (cell A x) ≤ 2*(R.rat ((n:Rat)+1) - R.rat ((2:Rat)^n)*cell A x)
  have e (x : Point) : ∃ n, x ∈ P.xs → test x n := by
    by_cases h : x ∈ P.xs
    · obtain ⟨n,t⟩ := line (show UnitWidth (cell A x) from unit A.windows h)
      exact ⟨n,fun _ => t⟩
    exact ⟨0,fun m => False.elim (h m)⟩
  let j := fun x => (e x).choose
  refine ⟨j,?_⟩
  rw [Layout.infoR,← smul]
  apply leSum
  intro x hx
  change R.rat (P.μ x)*L (cell A x) ≤ 2*(R.rat (P.μ x)*
    (R.rat ((j x:Rat)+1)-R.rat ((2:Rat)^j x)*cell A x))
  have z : test x (j x) := (e x).choose_spec hx
  unfold test at z
  have := mul_le_mul_of_nonneg_left z (castLe (Rat.le_of_lt (P.pos x hx)))
  grind

end EH26.Analytic
