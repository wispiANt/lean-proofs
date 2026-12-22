module

public import EH26.Chain65

/-! At the initial boundary all variables read zero. Compute each sign
over integers and put zero in every group coordinate. -/

@[expose] public section
namespace EH26.Frame.Start66
open Std Lean.Grind Linear Cert50 Trajectory Pass62 Chain65
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

def constant : Term → Int
  | .int k => k
  | .var _ _ _ => 0
  | .add p q => constant p + constant q
  | .mul p q => constant p * constant q

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem eval (t : Term) (xs : List Index) :
    t.eval (ops F) (Trajectory.read (xs.map (fun _ _ _ => (0:F)))) = (↑(constant t) : F) := by
  induction t with
  | int => rfl
  | var d i j =>
    simp only [Term.eval,constant,Lean.Grind.Ring.intCast_zero,Trajectory.read,List.getElem?_map]
    cases xs[i]? <;> rfl
  | add p q hp hq =>
    rw [Term.eval,hp,hq,constant,Lean.Grind.Ring.intCast_add]; rfl
  | mul p q hp hq =>
    rw [Term.eval,hp,hq,constant,Lean.Grind.Ring.intCast_mul]; rfl

theorem integer (v : Valuation F G) (k : Int) : Valued.value v (k:F) = 0 := by
  have h (n : Nat) : 1 ≤ ((↑n + 1 : Int) : F) ∧ v.val ((↑n + 1 : Int) : F) = 0 := by
    induction n with
    | zero => simp [Lean.Grind.Ring.intCast_one,v.one]
    | succ n ih =>
      rw [Int.natCast_succ,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_one]
      let x := ((↑n + 1 : Int) : F)
      have a : 1 ≤ x := ih.1
      have b : v.val x = 0 := ih.2
      have u := OrderedRing.zero_lt_one (R:=F)
      have lo := v.mono (show 0 < x by grind) (show x ≤ x+1 by grind)
      have hi := v.mono (show 0 < x+1 by grind) (show x+1 ≤ x+x by grind)
      rw [v.twice] at hi
      change 1 ≤ x+1 ∧ v.val (x+1) = 0
      grind
  unfold Valued.value
  split
  · rfl
  rename_i nz
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (nz Lean.Grind.Ring.intCast_zero)
    | succ n => exact (h n).2
  | negSucc n =>
    change v.val ((-(↑n + 1) : Int) : F) = 0
    rw [Lean.Grind.Ring.intCast_neg,v.neg]
    exact (h n).2

def signs (T : Tests) (n : Nat) :=
  (Lead52.termsAt T n).map fun t => Field.Sign.ofInt (constant t)

def initialSigns (T : Tests) (xs : List Unit) :=
  (parts xs).flatMap fun ys => signs T ys.length

def initial (T : Tests) : Prescription Unit G :=
  fun xs => (initialSigns T xs).map fun s => (s,0)

theorem actual (v : Valuation F G) (T : Tests) (xs : List Index) :
    Value55.actual v T (fun _ _ _ => 0) xs =
      (signs T xs.length).map (fun s => (s,(0:G))) := by
  simp only [Value55.actual,signs,Lead52.termsAt,List.map_map,Function.comp_def,
    eval,integer,sg_cast]

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem flat (ss : List Field.Sign) (p : Row) :
    dot p (Cert50.nonzero (ss.map fun s => (s,(0:G)))) = 0 := by
  induction ss generalizing p with
  | nil => exact Linear.empty _
  | cons s ss ih =>
    by_cases h : s = .zero
    · simpa [Cert50.nonzero,h] using ih p
    cases p with
    | nil => rfl
    | cons i p =>
      simpa [Cert50.nonzero,h,dot,IntModule.zsmul_zero,AddCommMonoid.zero_add] using ih p

variable (U : Ultra Trials) (T : Tests) (n : Nat)
theorem zero_eq :
    zeroMarks U n T = initial T (word n fun _ => ()) := by
  unfold zeroMarks initial initialSigns word sites
  rw [parts_map,parts_map,List.map_flatMap,List.flatMap_map,List.flatMap_map]
  simp only [actual,List.length_map]

theorem agreement : Boundary60.Agree (zeroMarks U n T)
    (initial (G:=G) T (word n fun _ => ())) := by
  rw [zero_eq]
  constructor
  · simp [initial]
  · funext p
    apply propext
    simp only [cone,initial,flat]
    grind

theorem start (hn : 0 < n) (div : Divisible G) :
    Checks U hn div (.start T) (initial T) :=
  .start _ _ (agreement U T n)

end EH26.Frame.Start66
