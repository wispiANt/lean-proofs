module

public import Four.Factor

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 800000

def inside (b : Fin n) := univ.filter (interior b)

lemma size_inside (b : Fin n) :
    ((inside b).card : ℝ) = if b = 0 then (n-1 : ℝ) else (n-2 : ℝ) := by
  have h : inside b = (univ.erase (0 : Fin n)).erase b := by
    ext i
    simp [inside,interior,and_comm]
  rw [h]
  have hn := NeZero.pos n
  split
  · subst b
    rw [erase_idem,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub hn,Nat.cast_one]
  · rename_i hb
    have m : b ∈ univ.erase (0 : Fin n) := by simp [hb]
    have g := card_pos.mpr ⟨b,m⟩
    rw [card_erase_of_mem m,Nat.cast_sub g,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,Nat.cast_sub hn]
    push_cast
    ring

/-- Twice the orthogonal projection onto the symmetric mean-zero subspace
supported away from the two endpoints. -/
def kernel (b : Fin n) : Mat (Fin n) ℝ := Matrix.of fun a c =>
  if interior b a ∧ interior b c then pairs a b c - 2 / ((inside b).card : ℝ) else 0

lemma kernel_symm (b a c : Fin n) : kernel b a c = kernel b c a := by
  simp only [kernel,of_apply,pairs,add_comm c a,eq_comm (a := c) (b := a),
    and_comm (a := interior b c)]

lemma reflected {b a : Fin n} (ha : interior b a) : interior b (b-a) := by
  exact ⟨sub_ne_zero.mpr ha.2.symm,fun h => ha.1 (by simpa using h)⟩

lemma kernel_reflect {b a : Fin n} (ha : interior b a) (c : Fin n) :
    kernel b (b-a) c = kernel b a c := by
  have e : b-a = c ↔ a+c = b := by rw [sub_eq_iff_eq_add,add_comm c,eq_comm]
  have f : b-a+c = b ↔ a = c := by
    rw [eq_comm (a := b-a+c) (b := b),← sub_eq_iff_eq_add' (a := b) (b := b-a) (c := c)]
    simp
  simp only [kernel,of_apply,reflected ha,ha,pairs,e,f]
  rw [add_comm (if a+c = b then (1:ℝ) else 0)]

lemma kernel_apply {b a : Fin n} (ha : interior b a) (f : Fin n → ℝ) :
    ∑ i, kernel b a i * f i =
      f a + f (b-a) - 2 / ((inside b).card : ℝ) * ∑ i ∈ inside b, f i := by
  have e (i : Fin n) : a+i = b ↔ i = b-a := by rw [eq_sub_iff_add_eq,add_comm]
  have m : a ∈ inside b := by simp [inside,ha]
  have t : b-a ∈ inside b := by simp [inside,reflected ha]
  simp only [kernel,of_apply,ha,true_and,ite_mul,zero_mul,← sum_filter]
  change (∑ i ∈ inside b, (pairs a b i - _) * f i) = _
  simp only [pairs,e,sub_mul,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
    sum_sub_distrib,sum_ite_eq,sum_ite_eq',m,t,ite_true,← mul_sum]

lemma kernel_sum (hn : 4 ≤ n) (b a : Fin n) : ∑ i, kernel b a i = 0 := by
  by_cases ha : interior b a
  · have g : (4:ℝ) ≤ n := by exact_mod_cast hn
    have h : ((inside b).card : ℝ) ≠ 0 := by rw [size_inside]; split <;> linarith
    have e := kernel_apply ha (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at e
    rw [e,div_mul_cancel₀ _ h]
    norm_num
  · simp [kernel,ha]

lemma kernel_square (hn : 4 ≤ n) (b : Fin n) : (kernel b)ᴴ * kernel b = (2:ℝ) • kernel b := by
  ext a c
  simp only [mul_apply,conjTranspose_apply,star_trivial,Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ i, kernel b i a = kernel b a i from fun i => kernel_symm ..]
  by_cases ha : interior b a
  · have g : ∑ i ∈ inside b, kernel b i c = 0 := by
      rw [inside,sum_filter]
      have e (i) : (if interior b i then kernel b i c else 0) = kernel b c i := by
        rw [kernel_symm b c i]
        split
        · rfl
        · rename_i h; simp [kernel,h]
      simp only [e,kernel_sum hn]
    rw [kernel_apply ha (fun i => kernel b i c),kernel_reflect ha,g]
    ring
  · simp [kernel,ha]

theorem remainder_psd (hn : 4 ≤ n) (b : Fin n) :
    (Matrix.of fun a c => remainder a b c).PosSemidef := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < denom n := by
    unfold denom
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have e : (Matrix.of fun a c => remainder a b c) =
      ((n:ℝ) / denom n / 2) • ((kernel b)ᴴ * kernel b) := by
    rw [kernel_square hn]
    ext a c
    simp only [Matrix.smul_apply,smul_eq_mul,kernel,of_apply,remainder,size_inside]
    split <;> ring
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

end
end UI4
