module

public import DebSokal.Certificate.Forms
public import DebSokal.OrderFour.Determinants

/-!
# Lifting a determinant through one linear factor

Multilinearity and alternation give an explicit lift when every row is multiplied by `x +
a`. For positive `a` the shifted terms preserve weak signs and extend strict positivity to
the next interval of columns.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o)


variable (f g h t v : Vec) (a : ℝ)
set_option maxHeartbeats 1500000

lemma dadd0 : det (f+v) g h t = det f g h t + det v g h t := by
  funext i j k l; simp only [det, Three.det, Pi.add_apply]; ring
lemma dmul0 : det (a • f) g h t = a • det f g h t := by
  funext i j k l; simp only [det, Three.det, Pi.smul_apply, smul_eq_mul]; ring
lemma dzero0 : det 0 g h t = 0 := by
  funext i j k l; simp [det, Three.det]
lemma dadd1 : det f (g+v) h t = det f g h t + det f v h t := by
  funext i j k l; simp only [det, Three.det, Pi.add_apply]; ring
lemma dmul1 : det f (a • g) h t = a • det f g h t := by
  funext i j k l; simp only [det, Three.det, Pi.smul_apply, smul_eq_mul]; ring
lemma dzero1 : det f 0 h t = 0 := by
  funext i j k l; simp [det, Three.det]
lemma dadd2 : det f g (h+v) t = det f g h t + det f g v t := by
  funext i j k l; simp only [det, Three.det, Pi.add_apply]; ring
lemma dmul2 : det f g (a • h) t = a • det f g h t := by
  funext i j k l; simp only [det, Three.det, Pi.smul_apply, smul_eq_mul]; ring
lemma dzero2 : det f g 0 t = 0 := by
  funext i j k l; simp [det, Three.det]
lemma dadd3 : det f g h (t+v) = det f g h t + det f g h v := by
  funext i j k l; simp only [det, Three.det, Pi.add_apply]; ring
lemma dmul3 : det f g h (a • t) = a • det f g h t := by
  funext i j k l; simp only [det, Three.det, Pi.smul_apply, smul_eq_mul]; ring
lemma dzero3 : det f g h 0 = 0 := by
  funext i j k l; simp [det, Three.det]
lemma dswap01 : det g f h t = -det f g h t := by
  funext i j k l; simp only [det,Three.det,Pi.neg_apply]; ring
lemma dswap23 : det f g t h = -det f g h t := by
  funext i j k l; simp only [det,Three.det,Pi.neg_apply]; ring
lemma dswap02 : det h g f t = -det f g h t := by
  funext i j k l; simp only [det,Three.det,Pi.neg_apply]; ring
lemma dswap13 : det f t h g = -det f g h t := by
  funext i j k l; simp only [det,Three.det,Pi.neg_apply]; ring
lemma dswap12 : det f h g t = -det f g h t := by
  funext i j k l; simp only [det,Three.det,Pi.neg_apply]; ring
lemma deq0 : det f f h t = 0 := by
  funext i j k l; simp only [det,Three.det,Pi.zero_apply]; ring
lemma deq1 : det f g g t = 0 := by
  funext i j k l; simp only [det,Three.det,Pi.zero_apply]; ring
lemma deq2 : det f g h h = 0 := by
  funext i j k l; simp only [det,Three.det,Pi.zero_apply]; ring

def Alt (B : Quad) := ∀ i j k, B i i j k = 0 ∧ B i j j k = 0 ∧ B i j k k = 0
def Good (B : Quad) := ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → 0 ≤ B i j k l
def Strong (n : ℕ) (B : Quad) :=
  ∀ i j k l, 0 ≤ i → i < j → j < k → k < l → l ≤ (n:ℤ)+3 → 0 < B i j k l

lemma altDet : Alt (det f g h t) := by
  intro i j k; unfold det Three.det; constructor
  · ring
  constructor <;> ring

lemma ordered {B : Quad} (h : Alt B)
    (p : ∀ i j k l, i < j → j < k → k < l → 0 ≤ B i j k l) : Good B := by
  intro i j k l x y z
  rcases x.eq_or_lt with rfl|x
  · exact (h _ _ _).1.ge
  rcases y.eq_or_lt with rfl|y
  · exact (h _ _ _).2.1.ge
  rcases z.eq_or_lt with rfl|z
  · exact (h _ _ _).2.2.ge
  exact p _ _ _ _ x y z

lemma altAdd {B C : Quad} (h : Alt B) (g : Alt C) : Alt (B+C) := by
  intro i j k; simp only [Pi.add_apply,(h i j k).1,(h i j k).2.1,(h i j k).2.2,
    (g i j k).1,(g i j k).2.1,(g i j k).2.2,add_zero,and_self]
lemma altSmul {B : Quad} (h : Alt B) (a : ℝ) : Alt (a • B) := by
  intro i j k; simp only [Pi.smul_apply,smul_eq_mul,(h i j k).1,(h i j k).2.1,
    (h i j k).2.2,mul_zero,and_self]

def c0 (a : ℝ) (B : Quad) : Quad := fun i j k l =>
  a*B i j k l + B (i-1) j k l
def c1 (a : ℝ) (B : Quad) : Quad := fun i j k l =>
  a*B i j k l + B i (j-1) k l
def c2 (a : ℝ) (B : Quad) : Quad := fun i j k l =>
  a*B i j k l + B i j (k-1) l
def c3 (a : ℝ) (B : Quad) : Quad := fun i j k l =>
  a*B i j k l + B i j k (l-1)

def lift (a : ℝ) (B : Quad) : Quad := c0 a (c1 a (c2 a (c3 a B)))

lemma lift_add (a : ℝ) (B C : Quad) : lift a (B+C) = lift a B + lift a C := by
  funext i j k l; simp only [lift,c0,c1,c2,c3,Pi.add_apply]; ring
lemma lift_mul (a b : ℝ) (B : Quad) : lift a (b • B) = b • lift a B := by
  funext i j k l; simp only [lift,c0,c1,c2,c3,Pi.smul_apply,smul_eq_mul]; ring
lemma lift_zero (a : ℝ) : lift a 0 = 0 := by
  funext i j k l; simp [lift,c0,c1,c2,c3]

abbrev Col := ℝ × ℝ × ℝ × ℝ
def col (f g h t : Vec) (i : ℤ) : Col := (f i,g i,h i,t i)
def dd (F G H T : ℤ → Col) : Quad := fun i j k l =>
  let u := F i
  let v := G j
  let w := H k
  let z := T l
  let tri := fun a b c : Col =>
    a.2.1*(b.2.2.1*c.2.2.2-c.2.2.1*b.2.2.2) -
    b.2.1*(a.2.2.1*c.2.2.2-c.2.2.1*a.2.2.2) +
    c.2.1*(a.2.2.1*b.2.2.2-b.2.2.1*a.2.2.2)
  u.1*tri v w z - v.1*tri u w z + w.1*tri u v z - z.1*tri u v w

def push (a : ℝ) (x : ℤ → Col) : ℤ → Col := fun i =>
  (a*(x i).1+(x (i-1)).1, a*(x i).2.1+(x (i-1)).2.1,
   a*(x i).2.2.1+(x (i-1)).2.2.1, a*(x i).2.2.2+(x (i-1)).2.2.2)

variable (F G H T : ℤ → Col)

lemma dd0 : dd (push a F) G H T = c0 a (dd F G H T) := by
  funext i j k l; simp only [dd,c0,push]; ring
lemma dd1 : dd F (push a G) H T = c1 a (dd F G H T) := by
  funext i j k l; simp only [dd,c1,push]; ring
lemma dd2 : dd F G (push a H) T = c2 a (dd F G H T) := by
  funext i j k l; simp only [dd,c2,push]; ring
lemma dd3 : dd F G H (push a T) = c3 a (dd F G H T) := by
  funext i j k l; simp only [dd,c3,push]; ring

lemma lift_det : det (A a f) (A a g) (A a h) (A a t) = lift a (det f g h t) := by
  let x := col f g h t
  change dd (push a x) (push a x) (push a x) (push a x) = lift a (dd x x x x)
  rw [dd0,dd1,dd2,dd3]; rfl

lemma next {B : Quad} (h : Good B) {a : ℝ} (ha : 0 ≤ a)
    {i j k l : ℤ} (x : i < j) (y : j < k) (z : k < l) : 0 ≤ lift a B i j k l := by
  unfold lift c0 c1 c2 c3
  repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h <;> omega

lemma keep {n : ℕ} {B : Quad} (h : Good B) (s : Strong n B) {a : ℝ} (ha : 0 < a) :
    Strong (n+1) (lift a B) := by
  intro i j k l e x y z u
  have p (j' k' l' : ℤ) (x' : i ≤ j') (y' : j' ≤ k') (z' : k' ≤ l') := h i j' k' l' x' y' z'
  unfold lift c0 c1 c2 c3

  by_cases h0 : 0 < i
  · refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · apply h <;> omega
    · apply s <;> omega
  by_cases h1 : 1 < j
  · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · apply h <;> omega
    · apply s <;> omega
    repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
  by_cases h2 : 2 < k
  · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · apply h <;> omega
    · apply s <;> omega
    all_goals repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
  by_cases h3 : 3 < l
  · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le ?_) ?_
    · apply h <;> omega
    · apply s <;> omega
    all_goals repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
  refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
  · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
    · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
      · refine add_pos_of_pos_of_nonneg (mul_pos ha ?_) ?_
        · apply s <;> omega
        · apply h <;> omega
      · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
    · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega
  · repeat' first | apply add_nonneg | apply mul_nonneg ha.le | apply h <;> omega

end DebSokal.Four
