module
public import Critical.RareTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem atom_tilt (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (l : y < x) (A B : PointSet n) (h : A.card ≤ B.card) :
    ((B.card:ℝ)-A.card)*(x-y)*(atomMass x A*atomMass y B) ≤
      atomMass y A*atomMass x B-atomMass x A*atomMass y B := by
  have u := hx.1
  have v := hy.1
  have i := sub_pos.mpr hx.2
  have j := sub_pos.mpr hy.2
  let R := x*(1-y)/(y*(1-x))
  have r : 1+(x-y) ≤ R := by
    apply (le_div_iff₀ (by positivity : 0 < y*(1-x))).mpr
    have g := mul_le_of_le_one_right v.le (by linarith : 1-x ≤ 1)
    linarith only [mul_le_of_le_one_right (sub_pos.mpr l).le (g.trans hy.2.le)]
  let d := B.card-A.card
  have q : 1+(d:ℝ)*(x-y) ≤ R^d := (one_add_mul_le_pow
    (by linarith : -2 ≤ x-y) d).trans (pow_le_pow_left₀ (by linarith) r d)
  have e : atomMass y A*atomMass x B = R^d*(atomMass x A*atomMass y B) := by
    let m := n-B.card
    have b := card_finset_fin_le B
    have w : n-A.card = m+d := by unfold m d; omega
    have a : B.card = A.card+d := by unfold d; omega
    unfold atomMass R
    rw [w,show n-B.card = m from rfl,a]
    simp only [pow_add,mul_pow,div_pow]
    field_simp
  rw [e,← Nat.cast_sub h]
  linarith only [mul_le_mul_of_nonneg_right q
    (show 0 ≤ atomMass x A*atomMass y B by unfold atomMass; positivity)]

theorem tilt_gain (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (l : y < x) (z : n*x-√n ≤ (a:ℝ)) :
    √n*(x-y)*μ x (cutoff n (n*x-2*√n))*(1-cdf n y a) ≤ cdf n y a-cdf n x a := by
  let D := ball (univ : PointSet n) a
  let C := cutoff n (n*x-2*√n)
  let f := fun (A B : PointSet n) => atomMass y A*atomMass x B-atomMass x A*atomMass y B
  have h {A B} (p : A ∈ D) (q : B ∈ Dᶜ) : (A.card:ℝ) < B.card := by
    have u : A.card ≤ a := by simpa [D] using p
    have v : a < B.card := by simpa [D] using q
    exact_mod_cast u.trans_lt v
  have e : C ⊆ D := (cutoff_mono n (show n*x-2*√n ≤ (a:ℝ) by
    linarith [sqrt_nonneg (n:ℝ)])).trans_eq cutoff_eq
  have g (A) (b : A ∈ D) (B) (c : B ∈ Dᶜ) :
      0 ≤ f A B := by
    have v := h b c
    exact le_trans (mul_nonneg (mul_nonneg (sub_nonneg.mpr v.le) (sub_pos.mpr l).le)
      (mul_nonneg (wt_pos hx n A.card).le (wt_pos hy n B.card).le))
      (atom_tilt hx hy l A B (by exact_mod_cast v.le))
  have q : √n*(x-y)*(μ x C*μ y Dᶜ) ≤ ∑ A ∈ D, ∑ B ∈ Dᶜ, f A B := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg e (fun A b _ => sum_nonneg (g A b)))
    rw [μ,μ,sum_mul,mul_sum]
    apply sum_le_sum
    intro A b
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro B c
    have u : a < B.card := by simpa [D] using c
    have t : √n ≤ (B.card:ℝ)-A.card := by
      linarith [(mem_filter.mp b).2,show (a:ℝ) < B.card by exact_mod_cast u]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (sub_pos.mpr l).le)
      (mul_nonneg (wt_pos hx n A.card).le (wt_pos hy n B.card).le)).trans
      (atom_tilt hx hy l A B (by exact_mod_cast (h (e b) c).le))
  have s : (∑ A ∈ D, ∑ B ∈ Dᶜ, f A B) = μ y D*μ x Dᶜ-μ x D*μ y Dᶜ := by
    simp only [μ,f,atomMass,sum_sub_distrib,← mul_sum,← sum_mul]
  rw [s,complement,complement] at q
  change _ * μ x C*(1-μ y D) ≤ μ y D-μ x D
  linarith only [q]
end Critical.Obstruction
