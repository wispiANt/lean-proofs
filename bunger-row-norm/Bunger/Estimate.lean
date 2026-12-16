module

public import Bunger.Balance

@[expose] public section

open Matrix Finset
noncomputable section
namespace Bunger
variable {I : Type} [Fintype I] [DecidableEq I]

def energy (v : I → ℝ) := ∑ i, v i ^ 2
def proj (v : I → ℝ) (s : Cube I) := ∑ i, v i * sign s i

def Balanced (X : Matrix I I ℝ) := ∀ i j, X i j + X j i = if i = j then 2 else 0

lemma pythagoras {X : Matrix I I ℝ} (h : Balanced X) (v : I → ℝ) :
    energy (X *ᵥ v) = energy v + energy (X *ᵥ v - v) := by
  have he : 2 * (∑ i, v i * (X *ᵥ v) i) = 2 * energy v := by
    rw [two_mul, energy, mul_sum]
    simp only [mulVec, dotProduct, mul_sum]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    trans ∑ j, (X i j + X j i) * (v i * v j)
    · exact sum_congr rfl fun j _ ↦ by ring
    simp [h _ _, ite_mul, sq]
  have eq : energy (X *ᵥ v - v) =
      energy (X *ᵥ v) + energy v - 2 * (∑ i, v i * (X *ᵥ v) i) := by
    simp only [energy, Pi.sub_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith

lemma onto {X : Matrix I I ℝ} (h : Balanced X) (w : I → ℝ) :
    ∃ v, X *ᵥ v = w := by
  suffices Function.Injective X.mulVecLin from LinearMap.surjective_of_injective this w
  intro a b hab
  have e : X *ᵥ (a - b) = 0 := by rw [mulVec_sub, show X *ᵥ a = X *ᵥ b from hab, sub_self]
  have hp := pythagoras h (a - b)
  rw [e] at hp
  simp [energy] at hp
  have hz : energy (a - b) = 0 := by
    unfold energy
    simp only [Pi.sub_apply]
    linarith [sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (a i - b i)), sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (b i - a i))]
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg ((a - b) j))).mp hz i (mem_univ i)))

lemma proj_bound (v : I → ℝ) (s : Cube I) (j : I) {m : ℝ}
    (hm : m = (Fintype.card I : ℝ) - 1) :
    proj v s ^ 2 ≤ m * energy v - (m+1) * v j ^ 2 + 2 * v j * (sign s j * proj v s) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase j) v (sign s)
  have hc : ((univ.erase j).card : ℝ) = m := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨j⟩),
      Nat.cast_one, hm]
  have es : ∀ i, sign s i ^ 2 = 1 := fun i ↦ by rw [sq, sign_sq]
  simp only [es, sum_const, nsmul_eq_mul, mul_one, hc] at h
  rw [show (∑ i ∈ univ.erase j, v i * sign s i) = proj v s - v j * sign s j from
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ j)),
    show (∑ i ∈ univ.erase j, v i ^ 2) = energy v - v j ^ 2 from
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ j))] at h
  nlinarith [congrArg (fun r ↦ v j ^ 2 * r) (es j)]

lemma moment_proj (q : I → Cube I → ℝ) (v : I → ℝ) (j : I) :
    (∑ s, q j s * (sign s j * proj v s)) = ∑ i, moment q j i * v i := by
  simp only [proj, mul_sum, moment, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ by ring

lemma second_bound (q : I → Cube I → ℝ) (hq : ∀ i s, 0 ≤ q i s)
    (hu : ∀ i, ∑ s, q i s = 1) (v w : I → ℝ) (j : I)
    (hw : ∀ i, ∑ k, moment q i k * v k = w i)
    {m : ℝ} (hm : m = (Fintype.card I : ℝ) - 1) :
    (∑ s, q j s * proj v s ^ 2) ≤
      m * energy v - (m+1) * v j ^ 2 + 2 * v j * w j := by
  have h := sum_le_sum (s := univ) fun s _ ↦
    mul_le_mul_of_nonneg_left (proj_bound v s j hm) (hq j s)
  refine h.trans (le_of_eq ?_)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu, one_mul]
  rw [← hw, ← moment_proj, mul_sum]
  congr 1
  exact sum_congr rfl fun s _ ↦ by ring

def gamma (n : ℝ) := (n-1)*(2*n-1)/n^2

lemma loss {m : ℝ} (hm : 2 ≤ m) (x c : ℝ) :
    let g := gamma (m+1)
    m * (g^2-g) * c^2 ≤ (m+1)*x^2 - 2*x*(g*c) + m*(g*c-x)^2 := by
  let g := gamma (m+1)
  have eg : g * (m+1)^2 = m*(2*m+1) := by
    unfold g gamma
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  dsimp only
  apply le_of_mul_le_mul_left _ (show 0 < 2*m+1 by linarith)
  change (2*m+1)*(m*(g^2-g)*c^2) ≤ (2*m+1)*((m+1)*x^2 - 2*x*(g*c) + m*(g*c-x)^2)
  nlinarith only [sq_nonneg ((2*m+1)*x-(m+1)*g*c),
    congrArg (fun r ↦ r*g*c^2) eg]

omit [DecidableEq I] in
lemma coordinate_le (v : I → ℝ) (j : I) : v j ^ 2 ≤ energy v :=
  single_le_sum (f := fun i ↦ v i ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)

end Bunger
