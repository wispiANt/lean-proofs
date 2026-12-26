module

public import FourPSD.Kernel

@[expose] public section

namespace Four.Cert

inductive Expr where
  | zero
  | atom (i : ℕ)
  | plus (a b : Expr)
  | mul (k : ℤ) (a : Expr)
instance : Add Expr := ⟨Expr.plus⟩
instance : Sub Expr := ⟨fun a b => a + Expr.mul (-1) b⟩
instance : SMul ℤ Expr := ⟨Expr.mul⟩
instance : Zero Expr := ⟨Expr.zero⟩

noncomputable def ev (f : ℕ → ℝ) : Expr → ℝ
  | .zero => 0
  | .atom i => f i
  | .plus a b => ev f a + ev f b
  | .mul k a => (k : ℝ) * ev f a

variable (f : ℕ → ℝ)
@[simp] theorem ev_add (a b : Expr) : ev f (a + b) = ev f a + ev f b := rfl
@[simp] theorem ev_zero : ev f 0 = 0 := rfl
@[simp] theorem ev_sub (a b : Expr) : ev f (a - b) = ev f a - ev f b := by
  change ev f a + ((-1 : ℤ) : ℝ) * ev f b = _
  simp [sub_eq_add_neg]
@[simp] theorem ev_mul (k : ℤ) (a : Expr) : ev f (k • a) = (k : ℝ) * ev f a := rfl

inductive Trie where
  | nil
  | node (k : ℤ) (l r : Trie)

namespace Trie
def put (k : ℤ) : ℕ → Trie → Trie
  | 0, nil => node k nil nil
  | 0, node t l r => node (k+t) l r
  | i+1, nil =>
    if i%2 = 0 then node 0 (put k (i/2) nil) nil else node 0 nil (put k (i/2) nil)
  | i+1, node t l r =>
    if i%2 = 0 then node t (put k (i/2) l) r else node t l (put k (i/2) r)
termination_by i _ => i

noncomputable def read : Trie → (ℕ → ℝ) → ℝ
  | nil, _ => 0
  | node k l r, g => (k : ℝ) * g 0 + read l (fun i => g (2*i+1)) + read r (fun i => g (2*i+2))

theorem read_put (k : ℤ) (i : ℕ) (t : Trie) (g : ℕ → ℝ) :
    read (put k i t) g = (k : ℝ) * g i + read t g := by
  induction i using Nat.strong_induction_on generalizing t g with
  | h i ih =>
    cases i with
    | zero => cases t <;> simp [put, read]; ring
    | succ i =>
      have h := ih (i/2) (by omega)
      by_cases e : i%2 = 0
      · have eq : 2*(i/2)+1 = i+1 := by omega
        cases t <;> simp [put, e, read, h, eq]; ring
      · have eq : 2*(i/2)+2 = i+1 := by omega
        cases t <;> simp [put, e, read, h, eq]; ring

def ok : Trie → Bool
  | nil => true
  | node k l r => decide (k = 0) && ok l && ok r

lemma read_zero (t : Trie) (h : t.ok) : t.read f = 0 := by
  induction t generalizing f with
  | nil => rfl
  | node k l r il ir =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [read, h.1.1, il _ h.1.2, ir _ h.2]
end Trie

def accum : Expr → ℤ → Trie → Trie
  | .zero, _, t => t
  | .atom i, k, t => Trie.put k i t
  | .plus a b, k, t => accum b k (accum a k t)
  | .mul c a, k, t => accum a (k*c) t

theorem accum_read (a : Expr) (k : ℤ) (t : Trie) :
    (accum a k t).read f = (k : ℝ) * ev f a + t.read f := by
  induction a generalizing t k with
  | zero => simp [accum, ev]
  | atom => exact Trie.read_put _ _ _ _
  | plus a b ha hb => rw [accum, hb, ha, ev]; ring
  | mul c a ha => rw [accum, ha, ev, Int.cast_mul]; ring

theorem cancel (a : Expr) (h : (accum a 1 .nil).ok) : ev f a = 0 := by
  have e := Trie.read_zero f _ h
  simpa [accum_read, Trie.read] using e
end Four.Cert
