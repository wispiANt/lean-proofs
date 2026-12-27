module
public import Recht
public import Norms.Dominance
public import Norms.Trace

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P Q : Mat d K}

omit [DecidableEq d] in
lemma compress_words (hn : 4 ≤ n) {Z : Mat d K}
    (h : ∀ i j k l, i ≠ j → j ≠ k → k ≠ l →
      P * (A i * A j * A k * A l) * Q = Z) :
    P * F₄ A * Q = count n • Z := by
  have er (j : Fin n) : (rest j).card = n-1 := by simp [rest]
  have ec (j k : Fin n) (hk : k ∈ rest j) : (both j k).card = n-2 := by
    rw [both,card_erase_of_mem hk,er]; omega
  have f (j k : Fin n) (hk : k ∈ rest j) (i : Fin n) (hi : i ∈ both j k) :
      (∑ l ∈ (both j k).erase i, P * (A i * A j * A k * A l) * Q) = (n-3) • Z := by
    have c : ((both j k).erase i).card = n-3 := by rw [card_erase_of_mem hi,ec j k hk]; omega
    rw [sum_congr rfl (fun l hl => h i j k l
      (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hk).1.symm
      (mem_erase.mp (mem_erase.mp hl).2).1.symm),sum_const,c]
  rw [F₄,ifFour]
  simp only [mul_sum,sum_mul]
  have g (j k : Fin n) (hk : k ∈ rest j) :
      (∑ i ∈ both j k, ∑ l ∈ (both j k).erase i, P * (A i * A j * A k * A l) * Q) =
        (n-2) • ((n-3) • Z) := by
    rw [sum_congr rfl (f j k hk),sum_const,ec j k hk]
  conv_lhs =>
    arg 2; ext j
    rw [sum_congr rfl (g j),sum_const,er]
  simp only [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,count,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_one,Nat.cast_ofNat,smul_smul,mul_assoc]

lemma hermF (ha : ∀ i, 0 ≤ A i) : (F₄ A).IsHermitian := by
  change (F₄ A)ᴴ = _
  simp only [F₄,conjTranspose_sum,apply_ite conjTranspose,conjTranspose_zero,
    conjTranspose_mul,herm (ha _),Matrix.mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> grind

def scaled (A : Fin n → Mat d K) := (rate n)⁻¹ • F₄ A

lemma scaledHerm (ha : ∀ i, 0 ≤ A i) : (scaled A).IsHermitian := by
  change (scaled A)ᴴ = _
  simp [scaled,(hermF ha).eq]

lemma fourthPos (ha : ∀ i, 0 ≤ A i) : 0 ≤ S A ^ 4 := by
  have h := (posSemidef_conjTranspose_mul_self (S A * S A)).nonneg
  rw [conjTranspose_mul,sHerm ha] at h
  simpa only [pow_succ,pow_zero,one_mul,Matrix.mul_assoc] using h

lemma fourthHerm (ha : ∀ i, 0 ≤ A i) : (S A ^ 4).IsHermitian :=
  (fourthPos ha).posSemidef.isHermitian

lemma count_rate (hn : 4 ≤ n) : count n * avg n ^ 4 = rate n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold count avg rate
  field_simp

lemma common_action (hn : 4 ≤ n) (comm : S A * P = P * S A)
    (h : ∀ i, A i * P = avg n • (S A * P)) :
    scaled A * P = S A ^ 4 * P := by
  have g (i) : A i * P = avg n • (P * S A) := by rw [h,comm]
  have e : F₄ A * P = count n • (avg n ^ 4 • (S A ^ 4 * P)) := by
    rw [← Matrix.one_mul (F₄ A)]
    apply compress_words hn
    intro i j k l _ _ _
    rw [Matrix.one_mul,Matrix.mul_assoc _ (A l),g,mul_smul_comm,← Matrix.mul_assoc _ P,
      Matrix.mul_assoc _ (A k),g,mul_smul_comm,← Matrix.mul_assoc _ P,
      Matrix.mul_assoc _ (A j),g,mul_smul_comm,← Matrix.mul_assoc _ P,g]
    simp only [pow_succ,pow_zero,mul_assoc,smul_mul_assoc,
      ← comm,smul_smul,one_mul]
  rw [scaled,smul_mul_assoc,e,smul_smul (count n),count_rate hn,inv_smul_smul₀
    (Recht.rate_pos hn).ne']

def TopCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧ S A * P = P * S A ∧
    tr (P*S A^4) = ky (fourthHerm ha) k ∧ ∀ i, A i * P = avg n • (S A * P)

theorem common_lower (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) {k : ℕ} (hk : k ≤ Fintype.card d)
    (h : TopCommon ha k) : ky (fourthHerm ha) k ≤ ky (scaledHerm ha) k := by
  obtain ⟨P,p,t,c,e,g⟩ := h
  have a := ky_bound (scaledHerm ha) hk p.pos p.le t.le
  rw [cyc,common_action hn c g,cyc,e] at a
  exact a

end
end UI4
