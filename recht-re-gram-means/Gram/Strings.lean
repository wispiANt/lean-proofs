module

public import Gram.Paths
public import Mathlib.Data.Fintype.List

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram.Strings

abbrev Words (n : ℕ) := {L : List (Fin n) // L.Nodup}
abbrev dim (n : ℕ) := Fintype.card (Words n)
abbrev V (n : ℕ) := Fin (dim n)
variable {n m : ℕ}
def code (n : ℕ) := Fintype.equivFin (Words n)
def word (w : V n) := ((code n).symm w).val
def depth (w : V n) := (word w).length
def root (n : ℕ) : V n := code n ⟨[], by simp⟩
def fresh (w : V n) := (word w).toFinsetᶜ
def child (w : V n) (i : Fin n) :=
  if h : i ∈ fresh w then
    code n ⟨i :: word w, List.nodup_cons.mpr
      ⟨by simpa [fresh] using h, ((code n).symm w).property⟩⟩
  else w

lemma word_inj : Function.Injective (word (n := n)) :=
  fun _ _ he => (code n).symm.injective (Subtype.ext he)

@[simp] lemma word_child {i : Fin n} {w : V n} (hi : i ∈ fresh w) :
    word (child w i) = i :: word w := by simp [child, hi, word]

lemma child_depth {i : Fin n} {w : V n} (hi : i ∈ fresh w) :
    depth (child w i) = depth w + 1 := by simp [depth, word_child hi]

lemma child_inj {i j : Fin n} {w u : V n} (hi : i ∈ fresh w) (hj : j ∈ fresh u)
    (he : child w i = child u j) : i = j ∧ w = u := by
  have h := congrArg word he
  rw [word_child hi, word_child hj, List.cons.injEq] at h
  exact ⟨h.1,word_inj h.2⟩

lemma count (w : V n) : (fresh w).card = n-depth w := by
  rw [fresh, card_compl, Fintype.card_fin,
    List.toFinset_card_of_nodup (l := word w) ((code n).symm w).property]
  rfl

/-- A block vector on a parent and its children, stored with the most
recent letter first. Coefficients are indexed by depth. -/
def vec (p : ℕ → ℝ) (q : ℕ → Fin n → Fin n → ℝ) (i : Fin n) (w x : V n) :=
  (if x = w then p (depth w) else 0) +
    ∑ j ∈ fresh w, if x = child w j then q (depth w) i j else 0

def parents (m : ℕ) (i : Fin n) := univ.filter fun w : V n => depth w < m ∧ i ∈ fresh w

def family (m : ℕ) (p : ℕ → ℝ) (q : ℕ → Fin n → Fin n → ℝ) (i : Fin n) : Mat (dim n) :=
  ∑ w ∈ parents m i, vecMulVec (vec p q i w) (vec p q i w)

variable (p : ℕ → ℝ) (q : ℕ → Fin n → Fin n → ℝ)
lemma positive (i : Fin n) : (family m p q i).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro w _
  apply nonneg_iff_posSemidef.mpr
  simpa using posSemidef_vecMulVec_self_star (vec p q i w)

lemma support {i : Fin n} {w x : V n} (h : vec p q i w x ≠ 0) :
    x = w ∨ ∃ j ∈ fresh w, x = child w j := by
  by_contra! he
  apply h
  rw [vec, ite_eq_right he.1, zero_add]
  exact sum_eq_zero fun j hj => ite_eq_right (he.2 j hj)

lemma levels {i : Fin n} {w x : V n} (h : vec p q i w x ≠ 0) :
    depth w ≤ depth x ∧ depth x ≤ depth w + 1 := by
  rcases support p q h with rfl | ⟨j,hj,rfl⟩
  · omega
  · rw [child_depth hj]; omega

lemma at_parent (i : Fin n) (w : V n) : vec p q i w w = p (depth w) := by
  rw [vec, ite_eq_left rfl, add_eq_left]
  apply sum_eq_zero
  intro j hj
  have e : w ≠ child w j := by
    intro e
    have := congrArg depth e
    rw [child_depth hj] at this
    omega
  exact ite_eq_right e

lemma at_child (i : Fin n) {w : V n} {j : Fin n} (hj : j ∈ fresh w) :
    vec p q i w (child w j) = q (depth w) i j := by
  have e : child w j ≠ w := by
    intro e
    have := congrArg depth e
    rw [child_depth hj] at this
    omega
  rw [vec, ite_eq_right e, zero_add, sum_eq_single_of_mem j hj, ite_eq_left rfl]
  exact fun b hb h => ite_eq_right (fun eq => h (child_inj hj hb eq).1.symm)

lemma band (i : Fin n) (a b : V n) (he : depth b + 1 < depth a) :
    family m p q i a b = 0 := by
  rw [family, Matrix.sum_apply]
  apply sum_eq_zero
  intro w _
  rw [vecMulVec_apply]
  by_contra h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  have := levels p q h1
  have := levels p q h2
  omega

lemma rising {i : Fin n} {w b : V n} (hw : depth w < m) (hi : i ∈ fresh w)
    (hb : depth b ≤ depth w) :
    family m p q i (child w i) b =
      if b = w then q (depth w) i i * p (depth w) else 0 := by
  have hmem : w ∈ parents m i := by simp [parents, hw, hi]
  rw [family, Matrix.sum_apply, sum_eq_single_of_mem w hmem, vecMulVec_apply, at_child p q i hi]
  · split
    · subst b; rw [at_parent]
    · have e : vec p q i w b = 0 := by
        by_contra h
        rcases support p q h with e | ⟨j,hj,rfl⟩
        · contradiction
        rw [child_depth hj] at hb
        omega
      rw [e,mul_zero]
  · intro u _ hu
    rw [vecMulVec_apply]
    by_contra h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
    have e := levels p q h2
    rcases support p q h1 with rfl | ⟨j,hj,he⟩
    · rw [child_depth hi] at e; omega
    exact hu (child_inj hi hj he).2.symm

def tree (m : ℕ) : Tree (family m p q) m where
  level := depth
  root := root n
  start := by simp [root, depth, word]
  fresh := fresh
  child := child
  rises := fun _ _ _ hi => child_depth hi
  removes := by
    intro w i _ hi j hj
    simp only [fresh, word_child hi, mem_compl, List.mem_toFinset, List.mem_cons,
      not_or] at hj
    simpa [fresh] using hj
  band := band p q
  unique := fun _ _ _ hw hi hb he => (rising p q hw hi hb).trans (ite_eq_right he)

theorem distinct_lower (hn : m ≤ n) (a : ℕ → ℝ) (ha : ∀ k i, q k i i = a k) :
    (∏ k ∈ range m, ((n-k : ℕ) : ℝ) * (a k * p k)^2) / (n : ℝ)^m ≤
      Gram.q m n * ‖distinct (family m p q) m‖ := by
  apply (tree p q m).lower _ _ hn
  intro w hw
  change (∑ i ∈ fresh w, (family m p q i (child w i) w)^2) = _
  have e (i : Fin n) (hi : i ∈ fresh w) :
      (family m p q i (child w i) w)^2 = (a (depth w)*p (depth w))^2 := by
    rw [rising p q hw hi le_rfl, ite_eq_left rfl, ha]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, count]
  rfl
end Gram.Strings
