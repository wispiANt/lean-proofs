module

public import Bourin.Multiplier

@[expose] public section

noncomputable section
namespace Bourin
open Matrix Complex Finset Filter Topology
open scoped Matrix ComplexConjugate
variable {n : ℕ}
set_option maxHeartbeats 800000

lemma ky_add (k : ℕ) (A B : Mat n) : ky k (A+B) ≤ ky k A + ky k B := by
  apply ky_le
  intro R S r s h g
  rw [test_add]
  exact add_le_add (test_le r s h g A) (test_le r s h g B)

lemma ky_nonneg (k : ℕ) (A : Mat n) : 0 ≤ ky k A := by
  obtain ⟨_,_,_,h,_⟩ := paired A Aᴴ (by simp)
  exact le_csSup ⟨_,h.upper k 0 le_rfl⟩ (scores_zero A k)

lemma ky_scale (k : ℕ) (A : Mat n) {c : ℝ} (hc : 0 ≤ c) : ky k (c • A) ≤ c * ky k A := by
  apply ky_le
  intro R S r s h g
  rw [test_scale]
  exact mul_le_mul_of_nonneg_left (test_le r s h g A) hc

lemma at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : ℝ, 0 < x → f x ≤ g x) : f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
    (hg.continuousWithinAt (s := Set.Ioi 0)) (eventually_mem_nhdsWithin.mono h)

lemma perturb (a b : Fin n → ℝ) (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (Z : Mat n) (k : ℕ)
    (c : ℝ) (hc : 0 ≤ c)
    (pos : ∀ a b : Fin n → ℝ, Monotone a → Monotone b →
      (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ky k (middle a b Z) ≤ c * ky k (source a b Z)) :
    ky k (middle a b Z) ≤ c * ky k (source a b Z) := by
  let M := D a * Z + Z * D b
  let N := Z * D (fun i => a i + b i)
  apply ky_le
  intro R S r s h g
  let f := fun x : ℝ => test R S (middle a b Z) + x * test R S M + x^2 * test R S Z
  let l := fun x : ℝ => c * (ky k (source a b Z) + x * ky k N + x^2 * ky k Z)
  suffices f 0 ≤ l 0 by simpa [f,l]
  apply at_zero (by unfold f; fun_prop) (by unfold l; fun_prop)
  intro x hx
  let A := fun i => a i+x
  let B := fun i => b i+x
  have e : middle A B Z = middle a b Z + x • M + x^2 • Z := by
    ext i j : 1
    simp [middle,A,B,M,Complex.real_smul]
    ring
  have m : source A B Z = source a b Z + x • N + x^2 • Z := by
    ext i j : 1
    simp [source,A,B,N,Complex.real_smul]
    ring
  have t := pos A B (fun _ _ h => add_le_add (ma h) le_rfl)
    (fun _ _ h => add_le_add (mb h) le_rfl)
    (fun i => add_pos_of_nonneg_of_pos (ha i) hx) (fun i => add_pos_of_nonneg_of_pos (hb i) hx)
  have u := (test_le r s h g _).trans t
  rw [e,m,test_add,test_add,test_scale,test_scale] at u
  exact u.trans (mul_le_mul_of_nonneg_left ((ky_add _ _ _).trans
    (add_le_add ((ky_add _ _ _).trans (add_le_add le_rfl (ky_scale k N hx.le)))
      (ky_scale k Z (sq_nonneg x)))) hc)

theorem diagonal_ky (a b : Fin n → ℝ) (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (Z : Mat n) (normal : Z * Zᴴ = Zᴴ * Z) (k : ℕ) :
    ky k (middle a b Z) ≤ 2 * ky k (source a b Z) := by
  apply perturb a b ma mb ha hb Z k 2 (by norm_num)
  intro A B m l u v
  obtain ⟨I,h,t,ht,e⟩ := threshold (singular (source A B Z)) (fun i => Real.sqrt_nonneg _) k
  apply (positive_split A B m l u v Z normal k t ht).trans
  have g := singular_lower (source A B Z) k I h
  rw [← e] at g
  have r : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have z : 0 ≤ ∑ j, max (singular (source A B Z) j - t) 0 :=
    sum_nonneg fun _ _ => le_max_right ..
  nlinarith

theorem diagonal_trace (a b : Fin n → ℝ) (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (Z : Mat n) (normal : Z * Zᴴ = Zᴴ * Z) :
    ky n (middle a b Z) ≤ Real.sqrt 3 * ky n (source a b Z) := by
  apply perturb a b ma mb ha hb Z n _ (Real.sqrt_nonneg _)
  intro A B m l u v
  rw [ky_trace (source A B Z)]
  simpa [singular,max_eq_left (Real.sqrt_nonneg _)] using
    positive_split A B m l u v Z normal n 0 le_rfl

lemma move_frame {Q : Mat n} (h : Q*Qᴴ = 1) {R : Mat n} (r : Frame R) :
    Frame (Q*R) ∧ total (Q*R) ≤ total R := by
  have q : Frame Qᴴ := frame_one (by simpa)
  constructor
  · intro M j
    rw [conjTranspose_mul,Matrix.mul_assoc]
    apply (r _ _).trans
    exact frame_one (U := Q) (by
      simpa using (mul_eq_one_comm.mp h : Qᴴ*Q = 1)) M j
  · apply sum_le_sum
    intro j _
    simpa using q R j

lemma ky_rotate_le (k : ℕ) (A Q : Mat n) (h : Qᴴ*Q = 1) :
    ky k (Q*A*Qᴴ) ≤ ky k A := by
  apply ky_le
  intro R S r s u v
  have p : Qᴴ*Qᴴᴴ = 1 := by simpa
  obtain ⟨m,l⟩ := move_frame p r
  obtain ⟨x,y⟩ := move_frame p s
  simpa [test,Matrix.mul_assoc] using test_le m x (l.trans u) (y.trans v) A

lemma ky_rotate (k : ℕ) (A Q : Mat n) (h : Qᴴ*Q = 1) (g : Q*Qᴴ = 1) :
    ky k (Q*A*Qᴴ) = ky k A := by
  apply le_antisymm (ky_rotate_le _ _ _ h)
  have l := ky_rotate_le k (Q*A*Qᴴ) Qᴴ (by simpa)
  rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_one] at l
  exact l

/-- A simultaneous orthonormal eigenbasis with both lists increasing. -/
def MonotonePair (A B : Mat n) : Prop :=
  ∃ (Q : Mat n) (a b : Fin n → ℝ), Qᴴ*Q = 1 ∧ Q*Qᴴ = 1 ∧
    Monotone a ∧ Monotone b ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    A = Q*D a*Qᴴ ∧ B = Q*D b*Qᴴ

theorem bourin {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z) :
    (∀ k, ky k (A*Z*B) ≤ 2 * ky k (Z*(A*B))) ∧
    ky n (A*Z*B) ≤ Real.sqrt 3 * ky n (Z*(A*B)) := by
  obtain ⟨Q,a,b,h,g,ma,mb,ha,hb,rfl,rfl⟩ := pair
  let T := Qᴴ*Z*Q
  have m : T*Tᴴ = Tᴴ*T := by
    unfold T
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ,g,Matrix.one_mul,← Matrix.mul_assoc Q Qᴴ,g,Matrix.one_mul,
      ← Matrix.mul_assoc Z,normal,Matrix.mul_assoc]
  have l : Q*D a*Qᴴ*Z*(Q*D b*Qᴴ) = Q*middle a b T*Qᴴ := by
    simp [middle,T,Matrix.mul_assoc]
  have r : Z*(Q*D a*Qᴴ*(Q*D b*Qᴴ)) = Q*source a b T*Qᴴ := by
    have d : D (fun i => a i*b i) = D a * D b := by simp [D,diagonal_mul_diagonal]
    unfold source T
    rw [d]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ Q,h,Matrix.one_mul,← Matrix.mul_assoc Q Qᴴ,g,Matrix.one_mul]
  rw [l,r]
  simp only [ky_rotate _ _ _ h g]
  exact ⟨diagonal_ky a b ma mb ha hb T m,diagonal_trace a b ma mb ha hb T m⟩
