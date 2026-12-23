module

public import RainbowP5.Sound
public import RainbowP5.Raw

@[expose] public section
namespace RainbowP5
namespace Aggregate

variable {V : Type}
def sum (l : List V) (f : V → Int) := (l.map f).sum
@[simp] theorem nil (f : V → Int) : sum [] f = 0 := rfl
@[simp] theorem cons (x : V) (l : List V) (f : V → Int) :
    sum (x :: l) f = f x + sum l f := by simp [sum]
theorem add (l : List V) (f g : V → Int) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [cons, ih]; omega
theorem mul (l : List V) (a : Int) (f : V → Int) :
    sum l (fun x => a * f x) = a * sum l f := by
  induction l <;> simp_all [Int.mul_add]
theorem swap (l : List V) (f : V → V → Int) :
    sum l (fun x => sum l (f x)) = sum l (fun y => sum l (fun x => f x y)) := by
  suffices ∀ r : List V, sum r (fun x => sum l (f x)) =
      sum l (fun y => sum r (fun x => f x y)) from this l
  intro r
  induction r with
  | nil =>
    simp only [nil]
    induction l with
    | nil => rfl
    | cons x l ih => rw [cons, ← ih]; rfl
  | cons x r ih => simp only [cons,add,ih]

theorem nonpos (l : List V) {f : V → Int} (h : ∀ x, f x ≤ 0) : sum l f ≤ 0 := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih => rw [cons]; have := h x; omega

theorem positive (l : List V) (hl : l ≠ []) {f : V → Int} (h : ∀ x, 0 < f x) :
    0 < sum l f := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [cons]
    have := h x
    by_cases e : l = []
    · subst l; simp_all
    · exact Int.add_pos this (ih e)

def fourth (l : List V) (f : V → V → V → V → Int) :=
  sum l fun a => sum l fun b => sum l fun c => sum l (f a b c)

theorem ab (l : List V) (f : V → V → V → V → Int) :
    fourth l f = fourth l (fun a b c d => f b a c d) :=
  swap l (fun a b => sum l fun c => sum l (f a b c))

theorem bc (l : List V) (f : V → V → V → V → Int) :
    fourth l f = fourth l (fun a b c d => f a c b d) := by
  unfold fourth
  congr 1; funext a
  exact swap l (fun b c => sum l (f a b c))

theorem cd (l : List V) (f : V → V → V → V → Int) :
    fourth l f = fourth l (fun a b c d => f a b d c) := by
  unfold fourth
  congr 1; funext a; congr 1; funext b
  exact swap l (f a b)

theorem plus (l : List V) (f g : V → V → V → V → Int) :
    fourth l (fun a b c d => f a b c d + g a b c d) = fourth l f + fourth l g := by
  simp only [fourth,add]

def D (a b : Nat) : Int := 264935 - 1000000 * (bit adj (64*a+b) : Int)
def P (a : Nat) : Int := 514718 - 1000000 * (bit pal a : Int)
def Q (a : Nat) : Int := 1000000 * (bit core a : Int) - 948530

theorem factorPair (a b c d : Nat) :
    signedPair a b c d = (slot (tabD a) b : Int) * D c d := by
  simp only [signedPair,D,Int.natCast_mul]
  grind

theorem factorTriple (a b c d : Nat) :
    signedTriple a b c d = (slot (tabP a) (64*b+c) : Int) * P d +
      (slot (tabQ a) (64*b+c) : Int) * Q d := by
  simp only [signedTriple,P,Q,Int.natCast_mul,Int.natCast_add]
  grind

def Tests (l : List V) (t : V → Nat) : Prop :=
  sum l (fun x => sum l (fun y => D (t x) (t y))) ≤ 0 ∧
  sum l (fun x => P (t x)) ≤ 0 ∧ sum l (fun x => Q (t x)) ≤ 0

theorem base (l : List V) (t : V → Nat) (h : Tests l t) :
    fourth l (fun a b c d => signedPair (t a) (t b) (t c) (t d)) ≤ 0 ∧
    fourth l (fun a b c d => signedTriple (t a) (t b) (t c) (t d)) ≤ 0 := by
  constructor
  · apply nonpos; intro a; apply nonpos; intro b
    simp only [factorPair,mul]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h.1
  · apply nonpos; intro a; apply nonpos; intro b; apply nonpos; intro c
    simp only [factorTriple,add,mul]
    exact Int.add_nonpos
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h.2.1)
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h.2.2)

theorem permute (l : List V) (p q : V → V → V → V → Int)
    (hp : fourth l p ≤ 0) (hq : fourth l q ≤ 0) :
    fourth l (fun a b c d =>
      p a b c d + p a c b d + p a d b c + p b c a d + p b d a c + p c d a b +
      q a b c d + q a b d c + q a c d b + q b c d a) ≤ 0 := by
  simp only [plus]
  have p2 := bc l p
  have p3 := cd l (fun a b c d => p a c b d)
  have p4 := ab l (fun a b c d => p a c b d)
  have p5 := cd l (fun a b c d => p b c a d)
  have p6 := bc l (fun a b c d => p b d a c)
  have q2 := cd l q
  have q3 := bc l (fun a b c d => q a b d c)
  have q4 := ab l (fun a b c d => q a c d b)
  rw [← p6, ← p5, ← p4, ← p3, ← p2, ← q4, ← q3, ← q2]
  omega

theorem scoreNonpos (l : List V) (t : V → Nat) (h : Tests l t) :
    fourth l (fun a b c d => signedScore (t a) (t b) (t c) (t d)) ≤ 0 :=
  permute l (fun a b c d => signedPair (t a) (t b) (t c) (t d))
    (fun a b c d => signedTriple (t a) (t b) (t c) (t d)) (base l t h).1 (base l t h).2

theorem obstruction (l : List V) (hl : l ≠ []) (t : V → Label)
    (h : ∀ c, Tests l (fun x => image (relabel c) (t x)))
    (pos : ∀ a b c d : Label, 0 < coeff a b c d) : False := by
  have good : 0 < fourth l (fun a b c d => coeff (t a) (t b) (t c) (t d)) := by
    exact positive l hl fun a => positive l hl fun b => positive l hl fun c =>
      positive l hl fun d => pos _ _ _ _
  simp only [coeff,plus] at good
  have bad (c : Color) :
      fourth l (fun a b u d => contribution (relabel c) (t a) (t b) (t u) (t d)) ≤ 0 :=
    scoreNonpos l _ (h c)
  exact (Int.not_le.mpr good) (Int.add_nonpos (Int.add_nonpos
    (Int.add_nonpos (bad 0) (bad 1)) (bad 2)) (bad 3))

end Aggregate
end RainbowP5
