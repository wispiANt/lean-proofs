module

public import DebSokal.Roots.Interlacing
public import Mathlib.Tactic.Linarith

/-!
# Three-row determinants under multiplication by a factor

Following the root-subset expansion in Jianxi Mao, arXiv:2608.29224, Theorem 4.1, insert
one linear factor at a time. Multiplication by `x + a` on all rows induces the operator
`L` on determinants. Its shifted terms preserve nonnegativity on ordered columns.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
abbrev Vec := ℤ → ℝ
abbrev Box := ℤ → ℤ → ℤ → ℝ

def S (f : Vec) : Vec := fun k => f (k-1)
def A (a : ℝ) (f : Vec) : Vec := fun k => a*f k+f (k-1)
def det (f g h : Vec) : Box := fun i j k =>
  f i*(g j*h k-g k*h j) - f j*(g i*h k-g k*h i) + f k*(g i*h j-g j*h i)
def Good (B : Box) := ∀ i j k, i ≤ j → j ≤ k → 0 ≤ B i j k
def L (a : ℝ) (B : Box) : Box := fun i j k =>
  a^3*B i j k+a^2*(B (i-1) j k+B i (j-1) k+B i j (k-1))+
  a*(B (i-1) (j-1) k+B (i-1) j (k-1)+B i (j-1) (k-1))+B (i-1) (j-1) (k-1)

lemma alt (f g h : Vec) (i k : ℤ) :
    det f g h i i k = 0 ∧ det f g h i k k = 0 := by unfold det;constructor <;> ring

def Alt (B : Box) := ∀ i k, B i i k = 0 ∧ B i k k = 0

lemma ordered {B : Box} (a : Alt B) (h : ∀ i j k, i < j → j < k → 0 ≤ B i j k) : Good B := by
  intro i j k u v
  rcases u.eq_or_lt with rfl|u
  · exact (a _ _).1.ge
  rcases v.eq_or_lt with rfl|v
  · exact (a _ _).2.ge
  exact h _ _ _ u v

lemma expand (a : ℝ) (f g h : Vec) :
    det (A a f) (A a g) (A a h) = L a (det f g h) := by
  funext i j k
  unfold L det A;ring

lemma L_add (a : ℝ) (B C : Box) : L a (B+C) = L a B + L a C := by
  funext i j k; simp only [L,Pi.add_apply];ring
lemma L_smul (a x : ℝ) (B : Box) : L a (x • B) = x • L a B := by
  funext i j k; simp only [L,Pi.smul_apply,smul_eq_mul];ring

variable {B C : Box} {a : ℝ} {i j k : ℤ}

lemma Good.next (h : Good B) (ha : 0 ≤ a) (x : i < j) (y : j < k) :
    0 ≤ L a B i j k := by
  unfold L
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) ?_)
    (mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)))
    (mul_nonneg ha (add_nonneg (add_nonneg ?_ ?_) ?_))) ?_ <;> apply h <;> omega

lemma Good.keep (h : Good B) (ha : 0 < a) (x : i < j) (y : j < k)
    (u : 0 < B i j k ∨ 0 < B (i-1) (j-1) (k-1)) : 0 < L a B i j k := by
  have p : 0 ≤ B (i-1) j k+B i (j-1) k+B i j (k-1) :=
    by apply add_nonneg <;> first | apply h <;> omega | apply add_nonneg <;> apply h <;> omega
  have q : 0 ≤ B (i-1) (j-1) k+B (i-1) j (k-1)+B i (j-1) (k-1) :=
    by apply add_nonneg <;> first | apply h <;> omega | apply add_nonneg <;> apply h <;> omega
  unfold L
  rcases u with u|u
  · have v := h (i-1) (j-1) (k-1) (by omega) (by omega)
    positivity
  have v := h i j k x.le y.le
  positivity

end DebSokal.Three
