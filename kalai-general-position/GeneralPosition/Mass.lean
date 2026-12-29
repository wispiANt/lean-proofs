module

public import GeneralPosition.Ideal

@[expose] public section

open Finset
namespace Cascade.Scalar
noncomputable section
variable {ι : Type} [Fintype ι] {r : ι → ℕ} {q : ℕ} {v : ℕ → ℝ}

theorem Ideal.own (h : Ideal r q v) {i} (hi : 1 ≤ i) (hq : i ≤ q) :
    (i:ℝ)*((low r q i).filter fun j => r j = i).card ≤ v i := by
  let D := (low r q i).filter fun j => r j = i
  by_cases hn : D.Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have hp : 0 < v i := by
      rw [← he]
      exact h.pos a (by simp [he,hi,hq])
    apply le_of_mul_le_mul_right _ hp
    rw [← sq,h.eq i hi hq,low_split,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => h.nn _)) (by positivity)
  change (i:ℝ)*D.card ≤ _
  simpa [not_nonempty_iff_eq_empty.mp hn] using h.nn i

def Mass (q i : ℕ) (a b : ℝ) :=
  ∀ {ι : Type} [Fintype ι] {r : ι → ℕ} {v : ℕ → ℝ} {V : ℝ}, Ideal r q v →
    (∀ j, 1 ≤ j → j ≤ q → v j ≤ V) →
    (↑(∑ j ∈ low r q i, r j) : ℝ) ≤ a*v i + b*V

theorem Mass.base (hq : 1 ≤ q) : Mass q q 1 0 := by
  intro ι inst r v V h _
  have he : low r q (q+1) = ∅ := by ext; simp
  rw [low_split r q q (fun x => x),he,sum_empty,add_zero,smul_eq_mul,mul_comm]
  simpa using h.own hq le_rfl

theorem Mass.step {i : ℕ} {a b A B : ℝ} (h : Mass q (i+1) a b)
    (hi : 1 ≤ i) (hq : i+1 ≤ q) (hB : b ≤ B)
    (hs : (a+b-B)^2 ≤ 4*((i:ℝ)/(i+1))*(A-1)) : Mass q i A B := by
  intro ι inst r v V hv hm
  have hh := h hv hm
  let e : ℝ := (i:ℝ)/(i+1)
  have he : 0 < e := by unfold e;positivity
  have hl := mul_le_mul_of_nonneg_left (hm (i+1) (by omega) hq) (sub_nonneg.mpr hB)
  have hb : (i:ℝ)*((low r q i).filter fun j => r j = i).card +
      (a+b-B)*v (i+1) ≤ A*v i := by
    have hz := hv.mass_step hi hq
    dsimp only at hz
    change _ = _ + e * _ at hz
    by_cases h0 : v i = 0
    · rw [h0] at hz
      have h1 : v (i+1) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
        (show e * v (i+1)^2 = 0 by linarith)).resolve_left he.ne')
      rw [h1,h0]
      simpa [h0] using hv.own hi (by omega)
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (hv.nn _) (Ne.symm h0))
    apply le_of_mul_le_mul_left _ (show 0 < 4*e by positivity)
    have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (v i))
    change _ ≤ 4 * e * _ * _ at ht
    linarith only [ht,congrArg (fun z => (4*e)*z) hz,
      sq_nonneg ((a+b-B)*v i-2*e*v (i+1))]
  rw [low_split r q i (fun x => x),smul_eq_mul]
  simp only [Nat.cast_add,Nat.cast_mul]
  linarith only [hh,hl,hb]

def Factor (q num den : ℕ) :=
  0 < den ∧ 0 < num ∧ ∀ {ι : Type} [Fintype ι] {r : ι → ℕ} {v : ℕ → ℝ} {V : ℝ},
    Ideal r q v → (∀ j, 1 ≤ j → j ≤ q → v j ≤ V) →
    (↑(∑ j ∈ low r q 1, r j) : ℝ) * den ≤ num * V

theorem Mass.finish {a b : ℝ} {num den : ℕ} (h : Mass q 1 a b)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (hd : 0 < den) (hn : 0 < num)
    (he : (a+b)*den = num) : Factor q num den := by
  refine ⟨hd,hn,?_⟩
  intro ι inst r v V hv hm
  have hl := (h hv hm).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hm 1 le_rfl hq) ha) (b*V))
  rw [← add_mul] at hl
  rw [← he,mul_right_comm (a+b)]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem factor1 : Factor 1 1 1 := by
  have h1 : Mass 1 1 1 0 := Mass.base (by decide)
  apply h1.finish <;> norm_num

theorem factor2 : Factor 2 3 2 := by
  have h2 : Mass 2 2 1 0 := Mass.base (by decide)
  have h1 : Mass 2 1 (3/2) (0) := by
    apply Mass.step (i := 1) h2 <;> norm_num
  apply h1.finish <;> norm_num

theorem factor3 : Factor 3 15 8 := by
  have h3 : Mass 3 3 1 0 := Mass.base (by decide)
  have h2 : Mass 3 2 (11/8) (0) := by
    apply Mass.step (i := 2) h3 <;> norm_num
  have h1 : Mass 3 1 (3/2) (3/8) := by
    apply Mass.step (i := 1) h2 <;> norm_num
  apply h1.finish <;> norm_num

theorem factor4 : Factor 4 13 6 := by
  have h4 : Mass 4 4 1 0 := Mass.base (by decide)
  have h3 : Mass 4 3 (4/3) (0) := by
    apply Mass.step (i := 3) h4 <;> norm_num
  have h2 : Mass 4 2 (5/3) (0) := by
    apply Mass.step (i := 2) h3 <;> norm_num
  have h1 : Mass 4 1 (3/2) (2/3) := by
    apply Mass.step (i := 1) h2 <;> norm_num
  apply h1.finish <;> norm_num

theorem factor5 : Factor 5 1849 768 := by
  have h5 : Mass 5 5 1 0 := Mass.base (by decide)
  have h4 : Mass 5 4 (21/16) (0) := by
    apply Mass.step (i := 4) h5 <;> norm_num
  have h3 : Mass 5 3 (403/256) (0) := by
    apply Mass.step (i := 3) h4 <;> norm_num
  have h2 : Mass 5 2 (5/3) (185/768) := by
    apply Mass.step (i := 2) h3 <;> norm_num
  have h1 : Mass 5 1 (3/2) (697/768) := by
    apply Mass.step (i := 1) h2 <;> norm_num
  apply h1.finish <;> norm_num

theorem factor6 : Factor 6 2507 960 := by
  have h6 : Mass 6 6 1 0 := Mass.base (by decide)
  have h5 : Mass 6 5 (13/10) (0) := by
    apply Mass.step (i := 5) h6 <;> norm_num
  have h4 : Mass 6 4 (489/320) (0) := by
    apply Mass.step (i := 4) h5 <;> norm_num
  have h3 : Mass 6 3 (7/4) (9/320) := by
    apply Mass.step (i := 3) h4 <;> norm_num
  have h2 : Mass 6 2 (5/3) (427/960) := by
    apply Mass.step (i := 2) h3 <;> norm_num
  have h1 : Mass 6 1 (3/2) (1067/960) := by
    apply Mass.step (i := 1) h2 <;> norm_num
  apply h1.finish <;> norm_num

end
end Cascade.Scalar
