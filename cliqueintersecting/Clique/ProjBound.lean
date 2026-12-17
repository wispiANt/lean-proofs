module
public import Clique.ProjEstimate
@[expose] public section
noncomputable section
open Finset
namespace Clique.Proj
variable {E I : Type} [DecidableEq E] [Fintype E] [Fintype I] (C : I → Finset E)
  {m d : ℕ} (hc : ∀ i, (C i).card = m)
  (hd : ∀ i j, i ≠ j → m + d ≤ (C i ∪ C j).card)

/-- Allow a larger value at the empty set. Nonempty fibers never encounter this term. -/
def ctrl (m : ℕ) (u : Finset E → ℝ) (b : ℝ) :=
  ∀ R, |u R| ≤ b + if R = ∅ then 2^m * b else 0

include hc hd
omit [Fintype E] in
lemma count (i : I) (X : Finset E) (hx : X ≠ ∅) :
    (((B C).filter (fun R => X = R \ C i)).card : ℝ) ≤
      Fintype.card I * ((2 : ℝ)^m / 2^d) := by
  let Y := fun j => (C j).powerset.filter (fun R => X = R \ C i)
  rw [show (B C).filter (fun R => X = R \ C i) = univ.biUnion Y by
    ext; simp [Y, B]]
  rw [← card_univ (α := I)]
  refine unionBound Y _ univ fun j _ => ?_
  by_cases hij : i = j
  · subst j
    rw [show Y i = ∅ by ext; simp [Y]; grind [sdiff_eq_empty_iff_subset]]
    simp; positivity
  have hin : (Y j).card ≤ (C i ∩ C j).powerset.card := by
    apply card_le_card_of_injOn (fun R => R ∩ C i)
    · intro R hr
      simp [Y] at hr
      simp [Finset.subset_iff] at *
      grind
    · intro R hr S hs h
      simp [Y] at hr hs
      simp only [Finset.ext_iff, mem_inter, mem_sdiff] at h hr hs; ext; grind
  refine le_trans (by exact_mod_cast hin : ((Y j).card : ℝ) ≤
      ((C i ∩ C j).powerset.card : ℝ)) ?_
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity), ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h := card_union_add_card_inter (C i) (C j)
  rw [hc, hc] at h
  have := hd i j hij
  omega

omit [Fintype E] in
lemma single (u : Finset E → ℝ) (hu : u ∈ U C) {b : ℝ} (hb : 0 ≤ b)
    (h : ctrl m u b) (S : Finset E) (i : I) :
    |∑ R ∈ B C, L C m i S R * u R| ≤ Fintype.card I * b / 2^d := by
  simp only [L, ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  by_cases hs : S \ C i = ∅
  · rw [hs, show (B C).filter (fun R => ∅ = R \ C i) = (C i).powerset by
          ext; simp [memB, small, eq_comm (a := (∅ : Finset E)), sdiff_eq_empty_iff_subset]; grind,
        hu i, mul_zero, abs_zero]
    positivity
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2^m)]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ b ?_)) (by positivity)) ?_
  · intro R hr
    have hn : R ≠ ∅ := by
      have := (mem_filter.mp hr).2
      rintro rfl; simp_all
    simpa [hn] using h R
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (count C hc hd i _ hs) hb) (by positivity : (0 : ℝ) ≤ 1 / 2^m)).trans_eq (by field_simp)

lemma bound [Nonempty I] (he : 4 * (Fintype.card I)^3 * m^5 ≤ 2^d)
    (u : Finset E → ℝ) (hu : u ∈ U C) {b : ℝ} (hb : 0 ≤ b)
    (h : ctrl m u b) (S : Finset E) :
    |P C u S| * (m : ℝ)^5 ≤ b := by
  let q : ℝ := Fintype.card I
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α := I)
  have hq0 : 0 ≤ q := by linarith
  have hcB : ((B C).card : ℝ) ≤ q * 2^m := by
    simpa [q,B] using unionBound (fun i => (C i).powerset) ((2 : ℝ)^m) univ
      (fun i _ => by simp [hc])
  have hs : (∑ R ∈ B C, |u R|) ≤ (q + 1) * 2^m * b := by
    refine (sum_le_sum (s := B C) (fun R _ => h R)).trans ?_
    have heB : ∅ ∈ B C := (memB C _).mpr ⟨Classical.arbitrary I, empty_subset _⟩
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left heB, sum_const, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hcB hb]
  let M := ∑ i, ∑ R ∈ B C, L C m i S R * u R
  have hM : |M| ≤ q * (q * b / 2^d) := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      (fun i _ => single C hc hd u hu hb h S i)).trans_eq (by rw [card_univ, nsmul_eq_mul]))
  have hD : |P C u S - M| ≤ q^2 / (2^m * 2^d) * ((q + 1) * 2^m * b) := by
    unfold P M
    rw [sum_comm (s := univ), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ q^2 / (2^m * 2^d))))
    rw [mul_sum]
    refine sum_le_sum fun R _ => ?_
    rw [← sum_mul, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (discrepancy C hc hd S R) (abs_nonneg _)
  have he' : 4 * q^3 * (m : ℝ)^5 ≤ 2^d := by unfold q; exact_mod_cast he
  have ht : |P C u S| ≤ 4 * q^3 * b / 2^d := by
    refine le_trans (by simpa using abs_add_le (P C u S - M) M :
      |P C u S| ≤ |P C u S - M| + |M|) ((add_le_add hD hM).trans ?_)
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 3*q - 2 by linarith) (show 0 ≤ q^2*b by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ m^5)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right he' hb]

end Clique.Proj
