module

public import Four.DerivForm
public import UI4.Scalar

@[expose] public section

open Finset UI4.Gram
namespace UI4.Deriv
noncomputable section
set_option maxHeartbeats 1800000

abbrev Family := ℕ → RMat
structure Admissible (A : Family) : Prop where
  symm : ∀ k, Symm (A k)
  center : ∀ i < 6, ∀ j < 9, 6 ≤ j → A 0 i j = 0
  xp : PSD 6 (fun i j => A 1 i j + A 2 i j)
  xm : PSD 6 (fun i j => A 1 i j - A 2 i j)
  xu : PSD 6 (fun i j => A 0 i j - A 1 i j)
  up : PSD 9 (fun i j => A 3 i j + A 4 i j)
  um : PSD 9 (fun i j => A 3 i j - A 4 i j)
  uu : PSD 9 (fun i j => A 0 i j - A 3 i j)
  hp : PSD 3 (fun i j => A 5 i j + A 6 i j)
  hm : PSD 3 (fun i j => A 5 i j - A 6 i j)
  hu : PSD 3 (fun i j => A 0 (6+i) (6+j) - A 5 i j)
  x0 : ∀ j < 6, A 1 0 j = A 0 0 j
  x1 : ∀ j < 6, A 1 1 j = A 0 2 j
  b0 : ∀ j < 6, A 2 0 j = A 0 1 j
  u0 : ∀ j < 9, A 3 0 j = A 0 3 j + A 0 6 j
  u1 : ∀ j < 9, A 3 1 j = A 0 4 j + A 0 7 j
  v0 : ∀ j < 9, A 4 0 j = A 0 5 j + A 0 8 j

variable {A : Family}
lemma Admissible.dec (h : Admissible A) (k i j : ℕ) (hi : i < 10) (hj : j < 10) :
    eval (encode A) (sym k i j) = A k i j := decode A k (h.symm k) i j hi hj

lemma Admissible.decG (h : Admissible A) (i j : ℕ) (hi : i < 9) (hj : j < 9) :
    eval (encode A) (gs i j) = A 0 i j := by
  unfold gs
  split
  · exact h.dec _ _ _ (by omega) (by omega)
  · rename_i bad
    by_cases h' : i < 6
    · rw [h.center i h' j hj (by omega)]; simp [eval]
    · rw [h.symm 0,h.center j (by omega) i hi (by omega)]; simp [eval]

lemma Admissible.valid (h : Admissible A) : valid (encode A) dBlocks := by
  intro z hz
  simp only [dBlocks,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply h.xp.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec]
  · apply h.xm.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,sub_eq_add_neg]
  · apply h.xu.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,h.decG,sub_eq_add_neg]
  · apply h.up.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec]
  · apply h.um.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,sub_eq_add_neg]
  · apply h.uu.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,h.decG,sub_eq_add_neg]
  · apply h.hp.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec]
  · apply h.hm.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,sub_eq_add_neg]
  · apply h.hu.congr
    intro i hi j hj
    simp (disch := omega) [decoded,eval_combine,h.dec,h.decG,sub_eq_add_neg]

lemma Admissible.rows (h : Admissible A) : zeroRows (encode A) dRows := by
  intro z hz
  simp only [dRows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.x0 i hi]
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.x1 i hi]
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.b0 i hi]
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.u0 i hi]
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.u1 i hi]
  · intro i hi
    dsimp only at hi ⊢
    simp (disch := omega) [h.dec,h.decG,h.v0 i hi]

def ddR (m : RMat) (j i : ℕ) := m 0 i - m 3 i - (m 0 (3+j) - m 3 (3+j))
def dzR (m : RMat) (j i : ℕ) := m 0 (6+j) - m 3 (6+j) + (m 6 i - m 6 (3+j))
def C₀ (A : Family) := 4 * A 0 0 0 +
  ((ddR (A 4) 0 0 + ddR (A 3) 1 2 + 2*ddR (A 3) 2 1) -
   (ddR (A 2) 0 0 + ddR (A 1) 1 2 + 2*ddR (A 1) 2 1))
def C₁ (A : Family) := dzR (A 4) 0 0 + dzR (A 3) 1 2 + 2*dzR (A 3) 2 1
def C₂ (A : Family) := A 4 6 6 + A 3 6 7 + 2*A 3 6 8 -
  (A 6 0 0 + A 5 0 1 + 2*A 5 0 2)

lemma Admissible.target (h : Admissible A) (r s : ℤ) :
    eval (encode A) (dTarget r s) = 36*C₀ A + r*C₁ A + s*C₂ A := by
  simp (disch := decide) [dTarget,dZero,dOne,dTwo,dd,dz,triplet,h.decG,h.dec,
    C₀,C₁,C₂,ddR,dzR,add_assoc]

lemma Admissible.strict (h : Admissible A) {data : List ℤ × ℤ} {r s : ℤ}
    (ok : verify data dBlocks dRows (dTarget r s) = true) :
    0 ≤ 36*C₀ A + r*C₁ A + s*C₂ A ∧
    (36*C₀ A + r*C₁ A + s*C₂ A = 0 → A 3 0 0 = 0) := by
  obtain ⟨p,k⟩ := verify_sound _ h.rows h.valid ok
  rw [h.target] at p k
  refine ⟨p,fun e => ?_⟩
  have u := killed_diag (d := 9) (by decide)
    (k e (9,0,combine (sym 3) (sym 4) 1) (by simp [dBlocks]))
  have v := killed_diag (d := 9) (by decide)
    (k e (9,0,combine (sym 3) (sym 4) (-1)) (by simp [dBlocks]))
  simp (disch := decide) [adjusted_zero,decoded,h.dec] at u v
  linarith

theorem abstract_derivative (h : Admissible A) {z : ℝ} (hz : 1 ≤ z) (hu : z ≤ 4/3) :
    0 ≤ C₀ A + C₁ A*z + C₂ A*z^2 ∧
    (C₀ A + C₁ A*z + C₂ A*z^2 = 0 → A 3 0 0 = 0) := by
  have a := h.strict dCheck₀
  have b := h.strict dCheck₁
  have c := h.strict dCheck₂
  push_cast at a b c
  obtain ⟨g,t⟩ := bernstein _ _ _ _ hz hu a.1 b.1 c.1
  exact ⟨g,fun e => (t e).elim a.2 c.2⟩
