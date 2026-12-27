module

public import Four.Complement
public import Four.Relative
public import Four.DerivSand
public import Four.SmallCyclic

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ
lemma four_num : ∀ a b c : Fin 4, Gram.numerator 4 a.val b.val c.val false = Small.intNum a b c := by decide +kernel


lemma sand_num (hn : 4 ≤ n) (hu : n ≤ 6) (a b c : Fin n) :
    (Gram.numerator n a.val b.val c.val false : ℝ) = denom n * coefficient a b c := by
  have t : Gram.numerator n a.val b.val c.val false = Small.intNum a b c := by
    rcases hn.eq_or_lt with h|h
    · subst n; exact four_num a b c
    · have e : (n == 4) = false := by simp only [beq_eq_false_iff_ne]; omega
      rw [← e]; exact Small.table (by omega) (by omega) a b c
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  have z : 0 < denom n := by unfold denom; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [t,Small.cast_num,coefficient,← factor hn,mul_div_cancel₀ _ z.ne']

lemma sand_upper (hn : 4 ≤ n) (hu : n ≤ 6) {X : Fin n → M}
    (h : ∀ i, 0 ≤ X i) (u : ∀ i, X i ≤ 1) : cubicForm X ≤ 1 := by
  apply le_one_of_test (cubic_herm h)
  intro P
  let A : ℕ → M := fun i => X ⟨i % n,Nat.mod_lt _ (NeZero.pos n)⟩
  have e (i : Fin n) : A i.val = X i := by simp [A,Nat.mod_eq_of_lt i.isLt]
  let L : ℕ → M := fun i => Nat.casesOn (motive := fun _ => M) i P (fun j => A j * P)
  let g := insertGram L 1
  let x := fun b => insertGram L (A b)
  have hp (b : ℕ) : 0 ≤ A b := h _
  have hq (b : ℕ) : A b ≤ 1 := u _
  have z (b : ℕ) :
      (fun i j => g i j - x b i j) = insertGram L (1-A b) := by
    funext i j
    simp only [g,x,insertGram,Matrix.mul_sub,Matrix.sub_mul,tr_sub]
  have row (b j : ℕ) : x b 0 j = g (b+1) j := by
    change tr (Pᴴ * A b * L j) = tr ((A b * P)ᴴ * 1 * L j)
    rw [Matrix.mul_one,conjTranspose_mul,herm (hp _)]
  have a := Deriv.small n hn hu g x (insert_symm L zero_le_one)
    (fun b _ => insert_symm L (hp b)) (fun b _ => insert_pos L (hp b) _)
    (fun b _ => by rw [z]; exact insert_pos L (sub_nonneg.mpr (hq b)) _)
    (fun b _ j _ => row b j)
  have t (i j k : Fin n) : x j.val (i.val+1) (k.val+1) =
      tr (Pᴴ * (X i * X j * X k) * P) := by
    change tr ((A i.val * P)ᴴ * A j.val * (A k.val * P)) = _
    simp only [e,conjTranspose_mul,herm (h _),Matrix.mul_assoc]
  have hc : (((n-1)*(n-2)*(n-3) : ℕ) : ℝ) = denom n := by
    simp only [denom,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_one,Nat.cast_ofNat]
  have f : ∀ F : ℕ → ℝ, ∑ i ∈ range n, F i = ∑ i : Fin n, F i.val :=
    fun F => (Fin.sum_univ_eq_sum_range F n).symm
  simp only [f,t,sand_num hn hu,hc,mul_assoc (denom n),← mul_sum] at a
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < denom n := by unfold denom; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have r := le_of_mul_le_mul_left a pos
  simp only [cubicForm,Matrix.mul_sum,Matrix.sum_mul,tr_sum,Matrix.mul_smul,
    Matrix.smul_mul,tr_smul]
  rw [sum_comm]
  exact r

theorem all_bounds (hn : 4 ≤ n) : CubicBound n d := by
  intro X h u
  by_cases t : 7 ≤ n
  · exact large_bounds t h u
  have b := sand_upper hn (by omega) (fun i => sub_nonneg.mpr (u i)) (fun i => sub_le_self _ (h i))
  rw [cubic_compl hn,neg_le] at b
  exact ⟨b,sand_upper hn (by omega) h u⟩

omit [NeZero n] in
theorem relative_sandwich (hn : 4 ≤ n) {A : Fin n → Mat d K} (ha : ∀ i, 0 ≤ A i) :
    -((rate n * ‖S A‖^3) • S A) ≤ F₄ A ∧ F₄ A ≤ (rate n * ‖S A‖^3) • S A := by
  let : NeZero n := ⟨by omega⟩
  exact relative_of_cubic hn (all_bounds hn) ha

end
end UI4
