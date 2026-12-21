module

public import EH26.ValuedTail
public import EH26.FramePattern

@[expose] public section

/-! At the top of a fiber, a tied linear term beats the constant.
The uniform lower bound is needed to iterate this argument. -/
noncomputable section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Natural (mag mag_pos)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem mag_eq (v : Valuation F G) (x : F) : v.val (mag x) = v.val x := by
  unfold mag
  split
  · rfl
  exact v.neg _

theorem dom {a b : F} (v : Valuation F G) (nb : b ≠ 0)
    (big : mag a + mag a ≤ mag b) :
    sign (a+b) = sign b ∧ v.val (a+b) = v.val b ∧ mag b ≤ mag (a+b) + mag (a+b) := by
  have p := mag_pos nb
  have d : sign (a+b) = sign b ∧ mag b ≤ mag (a+b) + mag (a+b) ∧
      mag (a+b) ≤ mag b + mag b ∧ 0 < mag (a+b) := by
    unfold mag sign at *
    split at big <;> split at big <;> by_cases t : 0 < a+b <;> simp_all only [ite_true,ite_false] <;> grind
  have l := v.mono p d.2.1
  have u := v.mono d.2.2.2 d.2.2.1
  rw [v.twice,mag_eq,mag_eq] at l u
  exact ⟨d.1,le_antisymm u l,d.2.1⟩

theorem small {a b : F} (v : Valuation F G) (nb : b ≠ 0)
    (lt : v.val a < v.val b) : mag a + mag a ≤ mag b := by
  have s : v.Small (mag a + mag a) (v.val (mag b)) := .inr (by
    rw [v.twice,mag_eq,mag_eq]; exact lt)
  exact Preorder.le_of_lt (v.smaller (mag_pos nb) s).2

theorem mag_mul {x : F} (p : 0 < x) (a : F) : mag (x*a) = x * mag a := by
  by_cases t : 0 < a
  · simp [mag,t,OrderedRing.mul_pos p t]
  have n : ¬ 0 < x*a := by
    by_cases z : a = 0
    · rw [z,Semiring.mul_zero]; grind
    have := OrderedRing.mul_neg_of_pos_of_neg p (show a < 0 by grind)
    grind
  simp only [mag,ite_eq_right t,ite_eq_right n]
  grind

def Stable (v : Valuation F G) (g : G) (P : F → F) (s : Sign) (h : G) :=
  if s = .zero then h = 0 ∧ Late v g (fun x => P x = 0) else
    ∃ a, In v h a ∧ Late v g (fun x => sign (P x) = s ∧ v.val (P x) = h ∧
      a ≤ mag (P x) + mag (P x))

variable {g h : G} {P : F → F} {s : Sign}

theorem sign_zero (x : F) : sign x = .zero ↔ x = 0 := by unfold sign; grind

theorem Stable.multiply (k : Stable v g P s h) (ns : s ≠ .zero)
    {b : F} (pb : 0 < b) (e : v.val b = g+h) :
    Late v g (fun x => sign (x*P x) = s ∧ v.val (x*P x) = g+h ∧ b ≤ mag (x*P x)) := by
  rw [Stable,ite_eq_right ns] at k
  obtain ⟨a,⟨pa,va⟩,t⟩ := k
  have l := Late.mul pa (show 0 < b+b by grind) (v:=v) (g:=g) (by rw [v.twice,e,va])
  apply (t.and l).mono
  rintro x ⟨px,vx⟩ ⟨⟨sx,ex,lo⟩,hi⟩
  have n : P x ≠ 0 := fun z => ns (sx.symm.trans ((sign_zero _).mpr z))
  rw [mag_mul px,v.mul (Preorder.ne_of_gt px) n,vx,ex]
  have d := le_trans hi (OrderedRing.mul_le_mul_of_nonneg_left lo (Preorder.le_of_lt px))
  rw [Semiring.left_distrib] at d
  refine ⟨?_,rfl,by grind⟩
  rw [← sx]
  unfold sign
  rcases LinearOrder.trichotomy (P x) 0 with neg|zero|pos
  · have := OrderedRing.mul_neg_of_pos_of_neg px neg
    grind
  · contradiction
  have := OrderedRing.mul_pos px pos
  grind

theorem Stable.low (k : Stable v g P s h) (ns : s ≠ .zero) (a : F)
    (na : a ≠ 0) (lt : g+h < v.val a) :
    Stable v g (fun x => a+x*P x) (sign a) (v.val a) := by
  rw [Stable,ite_eq_right ns] at k
  obtain ⟨_,_,t⟩ := k
  rw [Stable,ite_eq_right (mt (sign_zero _).mp na)]
  refine ⟨mag a,⟨mag_pos na,mag_eq v _⟩,t.mono ?_⟩
  rintro x ⟨px,vx⟩ ⟨sx,ex,_⟩
  have n : P x ≠ 0 := fun z => ns (sx.symm.trans ((sign_zero _).mpr z))
  rw [AddCommMonoid.add_comm]
  exact dom v na (small v na (by rw [v.mul (Preorder.ne_of_gt px) n,vx,ex]; exact lt))

theorem Stable.high (o : Onto v) (k : Stable v g P s h) (ns : s ≠ .zero) (a : F)
    (le : a = 0 ∨ v.val a ≤ g+h) :
    Stable v g (fun x => a+x*P x) s (g+h) := by
  obtain ⟨b,pb,eb⟩ := o (g+h)
  have u : ∃ z, In v (g+h) z ∧ mag a + mag a ≤ z := by
    rcases le with z | le
    · exact ⟨b,⟨pb,eb⟩,by rw [z]; unfold mag; grind⟩
    by_cases n : a = 0
    · exact ⟨b,⟨pb,eb⟩,by rw [n]; unfold mag; grind⟩
    rcases LinearOrder.trichotomy (v.val a) (g+h) with lt | eq | gt
    · refine ⟨b,⟨pb,eb⟩,?_⟩
      simpa only [mag,ite_eq_left pb] using small v (Preorder.ne_of_gt pb) (show v.val a < v.val b by grind)
    · have := mag_pos n
      exact ⟨_,⟨show 0 < mag a + mag a by grind,by rw [v.twice,mag_eq,eq]⟩,le_refl _⟩
    grind
  obtain ⟨z,⟨pz,ez⟩,lz⟩ := u
  rw [Stable,ite_eq_right ns]
  refine ⟨z,⟨pz,ez⟩,(k.multiply ns pz ez).mono ?_⟩
  rintro x _ ⟨sx,ex,l⟩
  have n : x*P x ≠ 0 := fun e => ns (sx.symm.trans ((sign_zero _).mpr e))
  obtain ⟨d,f,r⟩ := dom v n (le_trans lz l)
  exact ⟨d.trans sx,f.trans ex,le_trans l r⟩

end EH26.Valued
