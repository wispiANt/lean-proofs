module

public import Bunger.Estimate

@[expose] public section

open Matrix Finset
set_option linter.deprecated false
noncomputable section
namespace Bunger

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma young {u z a : ℝ} (hu : |u| < z) (ha : 0 < a) (b : ℝ) :
    2*a*u*b < z*(a^2+b^2) := by
  have h := abs_lt.mp hu
  have hz := (abs_nonneg _).trans_lt hu
  rcases le_total 0 b with hb|hb
  · by_cases h0 : b = 0
    · subst b
      simp
      positivity
    nlinarith only [mul_nonneg hz.le (sq_nonneg (a-b)),
      mul_pos (mul_pos ha (hb.lt_of_ne (Ne.symm h0))) (sub_pos.mpr h.2)]
  by_cases h0 : b = 0
  · subst b
    simp
    positivity
  nlinarith only [mul_nonneg hz.le (sq_nonneg (a+b)),
    mul_pos (mul_pos ha (neg_pos.mpr (hb.lt_of_ne h0))) (show 0 < z+u by linarith)]

def Certificate (A : Matrix I I ℝ) (m : ℝ) (d : I → ℝ) (q : I → Cube I → ℝ) :=
  (∀ i, 0 < d i) ∧ (∀ i s, 0 ≤ q i s) ∧ (∀ i, ∑ s, q i s = 1) ∧
  Balanced (Matrix.of (moment q)) ∧
  ∀ j (v : I → ℝ), 2*m*(∑ i, d i * A i j * (Matrix.of (moment q) *ᵥ v) i) <
    (m*d j)^2 + ∑ s, q j s * proj v s ^ 2

theorem certificate [Nonempty I] (A : Matrix I I ℝ) (h : ¬ Weak A) {m : ℝ} (hm : 0 < m) :
    ∃ d q, Certificate A m d q ∧ ∑ i, d i = 1 := by
  choose b hb hu₀ using dual A h
  let Z := fun s ↦ ∑ i, b s i
  have hZ (s) : 0 < Z s := sum_pos (fun i _ ↦ hb s i) univ_nonempty
  let z := fun s i ↦ b s i / Z s
  have hz (s i) : 0 < z s i := div_pos (hb s i) (hZ s)
  have hu (s j) : |∑ i, z s i * sign s i * A i j| < z s j := by
    simp only [z, div_mul_eq_mul_div, ← sum_div, abs_div, abs_of_pos (hZ s)]
    exact div_lt_div_of_pos_right (hu₀ s j) (hZ s)
  obtain ⟨p,hp,hb⟩ := balance z hz
  let d := mass z p
  let q := prob z p
  have hd := mass_pos z hz hp
  refine ⟨d,q,?_,?_⟩
  case refine_2 =>
    unfold d mass
    rw [sum_comm]
    simp only [← mul_sum, z, ← sum_div, show ∀ s, (∑ i, b s i) / Z s = 1 from fun s ↦ div_self (hZ s).ne', mul_one]
    exact hp.2
  refine ⟨hd,fun i s ↦ mul_nonneg (hp.1 s) (div_nonneg (hz s i).le (hd i).le),
    prob_sum z hz hp,hb,fun j v ↦ ?_⟩
  let u := fun s ↦ ∑ i, z s i * sign s i * A i j
  have eq (i s) : d i * q i s = p s * z s i := by
    unfold q prob d
    rw [← mul_div_assoc, mul_div_cancel₀ _ (hd i).ne']
  have e : (∑ i, d i * A i j * (Matrix.of (moment q) *ᵥ v) i) =
      ∑ s, p s * (u s * proj v s) := by
    simp only [mulVec, dotProduct, of_apply, ← moment_proj, u, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ ?_
    linear_combination A i j * sign s i * proj v s * eq i s
  rw [e]
  apply lt_of_mul_lt_mul_left _ (hd j).le
  have hy (s) := young (hu s j) (mul_pos hm (hd j)) (proj v s)
  have hex : ∃ s, 0 < p s := by
    by_contra! hn
    have hnp := sum_nonpos (s := univ) fun s _ ↦ hn s
    linarith [hp.2]
  obtain ⟨s,hs⟩ := hex
  have hh := sum_lt_sum (s := univ) (fun t _ ↦ mul_le_mul_of_nonneg_left (hy t).le (hp.1 t))
    ⟨s,mem_univ _,mul_lt_mul_of_pos_left (hy s) hs⟩
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hh ?_)
  · rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold u; ring
  · simp only [mul_add, sum_add_distrib, mul_sum]
    change _ = d j * (m*d j)^2 + ∑ t, d j * (q j t * proj v t ^ 2)
    congr 1
    · unfold d mass
      rw [sum_mul]
      exact sum_congr rfl fun t _ ↦ by ring
    exact sum_congr rfl fun t _ ↦ by rw [← mul_assoc (d j), eq]; ring

def weighted (g : ℝ) (c : I → ℝ) (j : I) := energy c + (g-1)*c j^2

theorem column {A : Matrix I I ℝ} {m : ℝ} {d : I → ℝ} {q : I → Cube I → ℝ}
    (hm : m = (Fintype.card I : ℝ) - 1) (hm2 : 2 ≤ m)
    (h : Certificate A m d q) (j : I) :
    weighted (gamma (m+1)) (fun i ↦ d i * A i j) j < m*d j^2 := by
  obtain ⟨_,hq,hu,hb,he⟩ := h
  let c := fun i ↦ d i * A i j
  let g := gamma (m+1)
  let w := Function.update c j (g*c j)
  have wj : w j = g*c j := Function.update_self ..
  obtain ⟨v,hv⟩ := onto hb w
  have hp := pythagoras hb v
  rw [hv] at hp
  have hw : energy w = energy c + (g^2-1)*c j^2 := by
    have ho : ∑ i ∈ univ.erase j, w i ^ 2 = ∑ i ∈ univ.erase j, c i ^ 2 :=
      sum_congr rfl fun i hi ↦ by rw [show w i = c i from Function.update_of_ne (mem_erase.mp hi).1 ..]
    unfold energy
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add univ (fun i ↦ c i ^ 2) (mem_univ j),
      ho,wj]
    ring
  have ec : (∑ i, d i * A i j * w i) = weighted g c j := by
    change (∑ i, c i * w i) = _
    have ho : ∑ i ∈ univ.erase j, c i * w i = ∑ i ∈ univ.erase j, c i ^ 2 :=
      sum_congr rfl fun i hi ↦ by rw [show w i = c i from Function.update_of_ne (mem_erase.mp hi).1 .., sq]
    unfold weighted energy
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add univ (fun i ↦ c i ^ 2) (mem_univ j),
      ho,wj]
    ring
  have he' := he j v
  rw [hv,ec] at he'
  have hs := second_bound q hq hu v w j (congrFun hv) hm
  have hi := coordinate_le (w-v) j
  rw [Pi.sub_apply,wj] at hi
  rw [wj] at hs
  have hl := loss hm2 (v j) (c j)
  change m * (g^2-g) * c j^2 ≤ _ at hl
  have hm0 : 0 < m := by linarith
  change weighted g c j < _
  apply lt_of_mul_lt_mul_left _ hm0.le
  unfold weighted at *
  nlinarith only [he', hs, hl, mul_le_mul_of_nonneg_left hi hm0.le,
    congrArg (fun r ↦ m*r) hw, congrArg (fun r ↦ m*r) hp]

end Bunger
