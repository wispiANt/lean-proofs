module

public import DebSokal.OrderThree.UnitVector

/-!
# Extending the interval of strict positivity

For a product of degree `n`, require strict positivity on increasing triples in columns
zero through `n + 2`. A positive factor enlarges this interval by one. The auxiliary
determinant `extra` has its own lift identity.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

def Strong (n : ℕ) (B : Box) := Good B ∧
  ∀ i j k, 0 ≤ i → i < j → j < k → k ≤ (n:ℤ)+2 → 0 < B i j k

lemma first : Strong 0 (E o o o) := by
  refine ⟨ordered (alt _ _ _) baseE,?_⟩
  intro i j k u v w t
  rw [show i=0 by omega,show j=1 by omega,show k=2 by omega]
  norm_num [E,det,S,o]

lemma Strong.extend {a : ℝ} {n : ℕ} {B C : Box} (h : Strong n B) (ha : 0 < a)
    (hg : Good C) (al : Alt (L a B+C)) : Strong (n+1) (L a B+C) := by
  refine ⟨ordered al fun i j k p q => add_nonneg (h.1.next ha.le p q) (hg i j k p.le q.le),?_⟩
  intro i j k hi p q t
  apply add_pos_of_pos_of_nonneg _ (hg i j k p.le q.le)
  by_cases e : 0 < i
  · exact h.1.keep ha p q (.inr (h.2 _ _ _ (by omega) (by omega) (by omega) (by omega)))
  have a₁ := h.1 i j k p.le q.le
  have a₂ := h.1 (i-1) j k (by omega) q.le
  have a₃ := h.1 i (j-1) k (by omega) (by omega)
  have a₄ := h.1 i j (k-1) p.le (by omega)
  have a₅ := h.1 (i-1) (j-1) k (by omega) (by omega)
  have a₆ := h.1 (i-1) j (k-1) (by omega) (by omega)
  have a₇ := h.1 i (j-1) (k-1) (by omega) (by omega)
  have a₈ := h.1 (i-1) (j-1) (k-1) (by omega) (by omega)
  unfold L
  by_cases r : i < j-1
  · have u := h.2 i (j-1) (k-1) hi r (by omega) (by omega)
    positivity
  by_cases z : j < k-1
  · have u := h.2 i j (k-1) hi p z (by omega)
    positivity
  have u := h.2 i j k hi p q (by omega)
  positivity

def extra (f g : Vec) := det f (S g) (S f)

lemma extra_step (a : ℝ) (f g : Vec) :
    extra (A a f) (G a f g) = L a (extra f g) + (a*(1+a)) • E f f f := by
  unfold extra E
  rw [← expand]
  funext i j k
  simp only [G,det,A,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma altE (f g h : Vec) : Alt (E f g h) := alt _ _ _
lemma altExtra (f g : Vec) : Alt (extra f g) := alt _ _ _

end DebSokal.Three
