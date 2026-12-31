module
public import OneSymbol.Counting

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma Real
open scoped Classical
variable {n l : ℕ} {p t b m s ε : ℝ} {E : Submodule (RF n l) (Coeff (RF n l) n)}

def near (m : ℝ) (S Z : Sites n) := S ⊆ Z ∧ ((Z \ S).card : ℝ) ≤ 2*m

def reached (m : ℝ) (B : Finset (Sites n)) (S X : Sites n) :=
  ∃ Z ∈ B, near m S Z ∧ Z \ S ⊆ X

def bill (t m : ℝ) (Z S : Sites n) :=
  if near m S Z then t^(Z \ S).card else 0

theorem bill_bound (ht : (1-p)*t = p) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s)
    (Z : Sites n) (hz : (Z.card : ℝ) ≤ b+2*m) :
    avg p (bill t m Z) ≤ biasedW p Z * exp (costBound s b m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_deletions hs Z hz)
    (biasedW_nonneg hp hp1 Z))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro S _
  by_cases h : near m S Z
  · rw [bill,ite_eq_left h,charge ht S Z h.1,flag_yes (show S ⊆ Z ∧
      ((Z \ S).card : ℝ) ≤ 2*m from h),mul_one]
  rw [bill,ite_eq_right h,flag_no (show ¬ (S ⊆ Z ∧ ((Z \ S).card : ℝ) ≤ 2*m) from h),mul_zero,mul_zero]

theorem reached_bound (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℝ)
    (B : Finset (Sites n)) (S : Sites n) :
    avg t (fun X => flag (reached m B S X)) ≤ ∑ Z ∈ B, bill t m Z S := by
  let f := fun (Z X : Sites n) => flag (near m S Z ∧ Z \ S ⊆ X)
  calc
    _ ≤ avg t (fun X => ∑ Z ∈ B, f Z X) := by
      apply avg_mono ht ht1
      intro X
      by_cases h : reached m B S X
      · obtain ⟨Z,hz,hn,hd⟩ := h
        refine le_trans ?_ (single_le_sum (f := fun Y => f Y X)
          (fun _ _ => flag_nonneg _) hz)
        change flag _ ≤ flag _
        rw [flag_yes (show reached m B S X from ⟨Z,hz,hn,hd⟩),flag_yes (And.intro hn hd)]
      rw [flag_no h]
      exact sum_nonneg fun _ _ => flag_nonneg _
    _ = _ := by
      rw [avg_sum t B f]
      apply sum_congr rfl
      intro Z _
      by_cases h : near m S Z
      · simpa [avg,f,bill,h,flag,mul_ite] using sum_biasedW_superset t (Z \ S)
      simp [avg,f,bill,h,flag]

def outputs (a : Plan n t ε b m) (E : Submodule (RF n l) (Coeff (RF n l) n)) :=
  univ.filter fun Z : Sites n => Output E a.p a.L Z ∧ (Z.card : ℝ) ≤ b+2*m

end OneSymbol
