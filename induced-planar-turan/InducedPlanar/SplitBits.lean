module

public import InducedPlanar.MatrixBits

@[expose] public section

open Replay
namespace PlanarTuran

def eraseAt (g v : ℕ) := g - (row g v <<< (32*v)) - (deposit (row g v) <<< v)

structure Valid (n g : ℕ) : Prop where
  small : n < 20
  packed : g < 2^(32*n)
  bounds : ∀ i < n, row g i < 2^n
  sym : ∀ i < n, ∀ j < n, (row g i).testBit j = (row g j).testBit i
  diag : ∀ i < n, (row g i).testBit i = false

variable {n g v : ℕ}

theorem below {x a b : ℕ} (h : x < 2^a) (hab : a ≤ b) : x < 2^b :=
  h.trans_le (Nat.pow_le_pow_right (by decide) hab)

theorem Valid.erase (h : Valid n g) (hv : v < n) (i j : ℕ) (hj : j < 32) :
    (eraseAt g v).testBit (32*i+j) = true ↔
    i < n ∧ j < n ∧ i ≠ v ∧ j ≠ v ∧ (row g i).testBit j = true := by
  have hn := h.small
  let r := row g v
  have hr : r < 2^31 := below (h.bounds v hv) (by omega)
  have rm (p : ℕ) (hp : (r <<< (32*v)).testBit p) : g.testBit p := by
    rw [← Nat.div_add_mod p 32,rowBit (below hr (by decide)) (Nat.mod_lt _ (by decide))] at hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    have := hp.2
    unfold r at this
    rw [at_row _ _ (Nat.mod_lt _ (by decide)),← hp.1,Nat.div_add_mod] at this
    exact this
  have cm (p : ℕ) (hp : (deposit r <<< v).testBit p) :
      (g - (r <<< (32*v))).testBit p := by
    rw [← Nat.div_add_mod p 32,colBit hr (by omega) (Nat.mod_lt _ (by decide))] at hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    have ht := hp.1.2
    have hi : p/32 < n := by
      by_contra! he
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (below (h.bounds v hv) he)).symm.trans ht)
    have ne : p/32 ≠ v := by
      intro he
      rw [he] at ht
      exact Bool.false_ne_true ((h.diag v hv).symm.trans ht)
    rw [clearBits rm,← Nat.div_add_mod p 32,rowBit (below hr (by decide)) (Nat.mod_lt _ (by decide)),
        ← at_row _ _ (Nat.mod_lt _ (by decide)),hp.1.1,h.sym _ hi _ hv]
    simp [ne,show (row g v).testBit (p/32) = true from ht]
  unfold eraseAt
  rw [clearBits cm,clearBits rm,colBit hr (by omega) hj,rowBit (below hr (by decide)) hj]
  by_cases hi : i < n
  · rw [← at_row _ _ hj]
    by_cases hj' : j < n
    · by_cases a : i = v
      · subst i; simp [r]
      by_cases b : j = v
      · subst j; rw [h.sym i hi v hv]; simp [r,a,show i < 20 by omega]
      simp [a,b,hi,hj']
    · simp [Nat.testBit_lt_two_pow (below (h.bounds i hi) (Nat.le_of_not_gt hj')),hj']
  · simp [Nat.testBit_lt_two_pow (below h.packed (show 32*n ≤ 32*i+j by omega)),hi]

theorem Valid.split_iff (h : Valid n g) (hv : v < n) {x y : ℕ}
    (hx : x < 2^n) (hy : y < 2^n) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (row (split (eraseAt g v) v n x y) i).testBit j = true ↔
    (i < n ∧ j < n ∧ i ≠ v ∧ j ≠ v ∧ (row g i).testBit j = true) ∨
    (i = v ∧ (x.testBit j = true ∨ j = n)) ∨
    (i = n ∧ (y.testBit j = true ∨ j = v)) ∨
    (j = v ∧ x.testBit i = true) ∨ (j = n ∧ y.testBit i = true) := by
  have hn := h.small
  have bn (a : ℕ) (ha : a ≤ n) : bit a < 2^32 := by
    simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hj' : j < 32 := by omega
  rw [at_row _ _ hj',split]
  simp only [Nat.testBit_or,Bool.or_eq_true,h.erase hv i j hj',
    rowBit (Nat.or_lt_two_pow (below hx (by omega)) (bn n le_rfl)) hj',
    rowBit (Nat.or_lt_two_pow (below hy (by omega)) (bn v hv.le)) hj',
    colBit (below hx (by omega)) (show v < 20 by omega) hj',
    colBit (below hy (by omega)) hn hj',Bool.and_eq_true,bit_at,decide_eq_true_eq]
  grind

end PlanarTuran
