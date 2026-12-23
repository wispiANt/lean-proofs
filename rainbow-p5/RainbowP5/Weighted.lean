module

public import RainbowP5.Measure
public import RainbowP5.Bounds
public import RainbowP5.Scale

@[expose] public section
namespace RainbowP5.Measure
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable (μ : Measure R)

theorem castMono {n m : Nat} (h : n ≤ m) : (n : R) ≤ (m : R) := by
  have he := scale_mono (R := R) (k := 1) (by grind) h
  unfold scale at he
  grind

theorem castNN (n : Nat) : 0 ≤ (n : R) := by
  have := castMono (R := R) (Nat.zero_le n)
  grind

def mass (f : Label → Nat) := μ.I fun x => (f x : R)
def double (f : Label → Label → Nat) :=
  μ.I fun x => μ.I fun y => (f x y : R)
def form (c : Color) := μ.double (M c)

theorem massNN (f : Label → Nat) : 0 ≤ μ.mass f := μ.nonneg fun _ => castNN _
theorem massMono {f g : Label → Nat} (h : ∀ x, f x ≤ g x) :
    μ.mass f ≤ μ.mass g := μ.mono fun x => castMono (h x)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem massAdd (f g : Label → Nat) :
    μ.mass (fun x => f x + g x) = μ.mass f + μ.mass g := by
  simp only [mass,Semiring.natCast_add,add]
theorem doubleMono {f g : Label → Label → Nat} (h : ∀ x y, f x y ≤ g x y) :
    μ.double f ≤ μ.double g := μ.mono fun x => μ.mono fun y => castMono (h x y)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem doubleAdd (f g : Label → Label → Nat) :
    μ.double (fun x y => f x y + g x y) = μ.double f + μ.double g := by
  simp only [double,Semiring.natCast_add,add]
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem doubleFlip (f : Label → Label → Nat) :
    μ.double (fun x y => f y x) = μ.double f := (μ.swap (fun x y => (f x y : R))).symm
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem product (f g : Label → Nat) :
    μ.double (fun x y => f x * g y) = μ.mass f * μ.mass g := by
  simp only [double,Semiring.natCast_mul,mul,mass]
  rw [show (fun x => (f x : R) * μ.I (fun y => (g y : R))) =
      (fun x => μ.I (fun y => (g y : R)) * (f x : R)) from funext fun x => by grind, mul]
  grind

theorem mainBound : μ.form 0 + 2*(μ.mass (a 1)*μ.mass (v 1) +
    μ.mass (a 2)*μ.mass (v 2) + μ.mass (a 3)*μ.mass (v 3)) ≤ μ.mass A ^ 2 := by
  have h := μ.doubleMono primary
  rw [doubleAdd,doubleAdd,doubleFlip μ lost] at h
  unfold lost at h
  simp only [doubleAdd,product] at h
  unfold form
  grind

theorem otherBound (i : Color) (hi : i ≠ 0) :
    μ.form i + 2*μ.mass B*μ.mass (m i) + 2*μ.mass (a i)*μ.mass (u i) ≤
    μ.mass outside ^ 2 + μ.mass (z i) ^ 2 + μ.mass S ^ 2 := by
  have h := μ.doubleMono (fun x y => Nat.ble_eq.mp (secondary i hi x y))
  simp only [doubleAdd] at h
  rw [doubleFlip μ (fun x y => B x*m i y), doubleFlip μ (fun x y => a i x*u i y)] at h
  simp only [product] at h
  unfold form
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem rotatedForm (c i : Color) :
    (μ.push (turn c)).form i = μ.form (other c i) := by
  simp only [form,double,push,covariance]

def fourth (f : Label → Label → Label → Label → R) :=
  μ.I fun a => μ.I fun b => μ.I fun c => μ.I (f a b c)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ab (f : Label → Label → Label → Label → R) :
    μ.fourth f = μ.fourth (fun a b c d => f b a c d) :=
  μ.swap (fun a b => μ.I fun c => μ.I (f a b c))
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bc (f : Label → Label → Label → Label → R) :
    μ.fourth f = μ.fourth (fun a b c d => f a c b d) := by
  unfold fourth; congr 1; funext a
  exact μ.swap (fun b c => μ.I (f a b c))
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cd (f : Label → Label → Label → Label → R) :
    μ.fourth f = μ.fourth (fun a b c d => f a b d c) := by
  unfold fourth; congr 1; funext a; congr 1; funext b
  exact μ.swap (f a b)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plus (f g : Label → Label → Label → Label → R) :
    μ.fourth (fun a b c d => f a b c d + g a b c d) = μ.fourth f + μ.fourth g := by
  simp only [fourth,add]

theorem permute (p q : Label → Label → Label → Label → R)
    (hp : μ.fourth p ≤ 0) (hq : μ.fourth q ≤ 0) :
    μ.fourth (fun a b c d =>
      p a b c d + p a c b d + p a d b c + p b c a d + p b d a c + p c d a b +
      q a b c d + q a b d c + q a c d b + q b c d a) ≤ 0 := by
  simp only [plus]
  have p2 := bc μ p
  have p3 := cd μ (fun a b c d => p a c b d)
  have p4 := ab μ (fun a b c d => p a c b d)
  have p5 := cd μ (fun a b c d => p b c a d)
  have p6 := bc μ (fun a b c d => p b d a c)
  have q2 := cd μ q
  have q3 := bc μ (fun a b c d => q a b d c)
  have q4 := ab μ (fun a b c d => q a c d b)
  rw [← p6, ← p5, ← p4, ← p3, ← p2, ← q4, ← q3, ← q2]
  grind

def constraints : Prop :=
  264935*μ.total^2 ≤ 1000000*μ.form 0 ∧
  514718*μ.total ≤ 1000000*μ.mass A ∧
  1000000*μ.mass (fun x => bit core x) ≤ 948530*μ.total

theorem tests (h : μ.constraints) :
    μ.I (fun x => μ.I (fun y => (Aggregate.D x y : R))) ≤ 0 ∧
    μ.I (fun x => (Aggregate.P x : R)) ≤ 0 ∧ μ.I (fun x => (Aggregate.Q x : R)) ≤ 0 := by
  obtain ⟨hd,hp,hq⟩ := h
  have adj0 : μ.form 0 = μ.I (fun x => μ.I fun y => (bit adj (64*x.val+y.val) : R)) := by
    have E : ∀ x y : Label, M 0 x y = bit adj (64*x.val+y.val) := by decide +kernel
    simp only [form,double,E]
  rw [adj0] at hd
  unfold mass A at hp
  unfold mass at hq
  simp only [Aggregate.D,Aggregate.P,Aggregate.Q,Ring.intCast_sub,Ring.intCast_mul,
    Ring.intCast_natCast,sub,const,mul]
  rw [show ((264935:Int):R) = 264935 by grind, show ((1000000:Int):R) = 1000000 by grind,
    show ((514718:Int):R) = 514718 by grind, show ((948530:Int):R) = 948530 by grind]
  have d (x y : R) (h : 264935*x^2 ≤ 1000000*y) : 264935*x*x-1000000*y ≤ 0 := by grind
  have p (x y : R) (h : x ≤ y) : x-y ≤ 0 := by grind
  exact ⟨d _ _ hd,p _ _ hp,p _ _ hq⟩

theorem nonpositiveScore (h : μ.constraints) :
    μ.fourth (fun a b c d => (signedScore a b c d : R)) ≤ 0 := by
  simp only [signedScore,Ring.intCast_add]
  apply μ.permute (fun a b c d => (signedPair a b c d : R))
    (fun a b c d => (signedTriple a b c d : R))
  · apply μ.nonpos; intro a; apply μ.nonpos; intro b
    simp only [Aggregate.factorPair,Ring.intCast_mul,Ring.intCast_natCast,mul]
    exact mul_nonpos_of_nonneg_of_nonpos (castNN _) (μ.tests h).1
  · apply μ.nonpos; intro a; apply μ.nonpos; intro b; apply μ.nonpos; intro c
    simp only [Aggregate.factorTriple,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,add,mul]
    have addle (a b : R) (ha : a ≤ 0) (hb : b ≤ 0) : a+b ≤ 0 := by grind
    exact addle _ _ (mul_nonpos_of_nonneg_of_nonpos (castNN _) (μ.tests h).2.1)
      (mul_nonpos_of_nonneg_of_nonpos (castNN _) (μ.tests h).2.2)

theorem obstruction (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (ht : 0 < μ.total) (h : ∀ c, (μ.push (turn c)).constraints) : False := by
  have bad (c : Color) : μ.fourth (fun a b x y =>
      (contribution (relabel c) a b x y : R)) ≤ 0 :=
    (μ.push (turn c)).nonpositiveScore (h c)
  have good : μ.fourth (fun _ _ _ _ => 1) ≤
      μ.fourth (fun a b x y => (coeff a b x y : R)) := by
    apply μ.mono; intro a; apply μ.mono; intro b; apply μ.mono; intro x; apply μ.mono; intro y
    have h1 := pos a b x y
    have h2 := castMono (R := R) (show 1 ≤ (coeff a b x y).toNat by omega)
    change 1 ≤ (coeff a b x y : R)
    rw [← Int.toNat_of_nonneg (Int.le_of_lt h1),Ring.intCast_natCast]
    grind
  have hu : 0 < μ.fourth (fun _ _ _ _ => 1) := by
    simp only [fourth,const,Semiring.one_mul]
    exact mul_pos (mul_pos (mul_pos ht ht) ht) ht
  simp only [coeff,Ring.intCast_add,plus] at good
  have sum4 (x a b c d : R) (hx : 0 < x) (hle : x ≤ a+b+c+d)
      (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) (hd : d ≤ 0) : False := by grind
  exact sum4 _ _ _ _ _ hu good (bad 0) (bad 1) (bad 2) (bad 3)

theorem paletteBound {e : R} (tiny : 1000000*e ≤ 1)
    (ht' : 1000000*μ.total ≤ 5828428)
    (h : 9 ≤ μ.form 0 + e) : 514718*μ.total ≤ 1000000*μ.mass A := by
  have hh := μ.mainBound
  have nz (i : Color) := mul_nonneg (μ.massNN (a i)) (μ.massNN (v i))
  have := nz 1
  have := nz 2
  have := nz 3
  have hm := μ.massNN A
  by_cases bad : 1000000*μ.mass A < 514718*μ.total
  · have := mul_pos (show 0 < 2999999-1000000*μ.mass A by grind -ext)
      (show 0 < 2999999+1000000*μ.mass A by grind -ext)
    grind -ext
  grind -ext

theorem concentrate {r e : R} (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (hr : r^2 = 8) (hp : 0 ≤ r) (hr' : 1000000*r ≤ 2828428)
    (tiny : 1000000*e ≤ 1) (hn : μ.total = 3+r)
    (h : ∀ c, 9 ≤ μ.form c + e) : ∃ c, 10*(μ.push (turn c)).mass S ≤ 3 := by
  apply Classical.byContradiction
  intro bad
  apply μ.obstruction pos (by grind -ext)
  intro c
  let ν := μ.push (turn c)
  have ht : ν.total = 3+r := hn
  have h0 : 9 ≤ ν.form 0 + e := by
    unfold ν; rw [rotatedForm]; exact h _
  refine ⟨?_,ν.paletteBound tiny (by grind -ext) h0,?_⟩
  · change 264935*ν.total^2 ≤ 1000000*ν.form 0
    rw [ht]; grind -ext
  · have hs : ¬10*ν.mass S ≤ 3 := fun le => bad ⟨c,le⟩
    have split : ν.mass S + ν.mass (fun x => bit core x) = ν.total := by
      rw [← massAdd, show (fun x : Label => S x + bit core x) = (fun _ => 1) from
        funext (by decide +kernel)]
      simp only [mass,Semiring.natCast_one,total]
    change 1000000*ν.mass (fun x => bit core x) ≤ 948530*ν.total
    grind -ext

end RainbowP5.Measure
