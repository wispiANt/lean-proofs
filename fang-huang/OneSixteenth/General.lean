module
public import OneEighth.Expect

@[expose] public section


/-! Averages and Walsh coefficients of arbitrary functions on the cube, and the level masses of a
down-closed family of density one sixteenth. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- Uniform average over the cube. -/
noncomputable def ex (φ : Vertex n → ℝ) : ℝ := (∑ x, φ x) / 2^n

/-- Walsh coefficient. -/
noncomputable def ft (φ : Vertex n → ℝ) (S : Finset (Fin n)) : ℝ := ex fun x => φ x * chi S x

/-- A multiple of an indicator. -/
noncomputable def ind (c : ℝ) (F : Finset (Vertex n)) (x : Vertex n) : ℝ := if x ∈ F then c else 0

theorem two_pow_pos' : (0 : ℝ) < 2^n := by positivity

theorem ex_add (φ ψ : Vertex n → ℝ) : ex (fun x => φ x + ψ x) = ex φ + ex ψ := by
  simp [ex, sum_add_distrib, add_div]
theorem ex_sub (φ ψ : Vertex n → ℝ) : ex (fun x => φ x - ψ x) = ex φ - ex ψ := by
  simp [ex, sum_sub_distrib, sub_div]
theorem ex_mul (c : ℝ) (φ : Vertex n → ℝ) : ex (fun x => c * φ x) = c * ex φ := by
  simp [ex, ← mul_sum, mul_div_assoc]
theorem ex_const (c : ℝ) : ex (fun _ : Vertex n => c) = c := by simp [ex]
theorem ex_mono {φ ψ : Vertex n → ℝ} (h : ∀ x, φ x ≤ ψ x) : ex φ ≤ ex ψ :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) two_pow_pos'.le
theorem ex_nonneg {φ : Vertex n → ℝ} (h : ∀ x, 0 ≤ φ x) : 0 ≤ ex φ :=
  div_nonneg (sum_nonneg fun x _ => h x) two_pow_pos'.le
theorem ex_sum {ι : Type*} (s : Finset ι) (φ : ι → Vertex n → ℝ) :
    ex (fun x => ∑ i ∈ s, φ i x) = ∑ i ∈ s, ex (φ i) := by
  simp only [ex]; rw [sum_comm, sum_div]
theorem ex_anti (φ : Vertex n → ℝ) : ex (fun x => φ (anti x)) = ex φ := by
  simp only [ex, sum_anti φ]
theorem ex_congr {φ ψ : Vertex n → ℝ} (h : ∀ x, φ x = ψ x) : ex φ = ex ψ := by
  rw [funext h]

theorem ft_add (φ ψ : Vertex n → ℝ) (S) : ft (fun x => φ x + ψ x) S = ft φ S + ft ψ S := by
  simp only [ft, add_mul, ex_add]
theorem ft_sub (φ ψ : Vertex n → ℝ) (S) : ft (fun x => φ x - ψ x) S = ft φ S - ft ψ S := by
  simp only [ft, sub_mul, ex_sub]
theorem ft_mul (c : ℝ) (φ : Vertex n → ℝ) (S) : ft (fun x => c * φ x) S = c * ft φ S := by
  simp only [ft, mul_assoc, ex_mul]

theorem ex_cauchy (φ ψ : Vertex n → ℝ) : (ex fun x => φ x * ψ x)^2 ≤ ex (fun x => φ x^2) * ex (fun x => ψ x^2) := by
  have := sum_mul_sq_le_sq_mul_sq univ φ ψ
  simp only [ex, div_pow]
  rw [div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right this (by positivity)

theorem parseval_two (φ ψ : Vertex n → ℝ) : ∑ S, ft φ S * ft ψ S = ex fun x => φ x * ψ x := by
  have h (S : Finset (Fin n)) : ft φ S * ft ψ S =
      (∑ x, ∑ y, φ x * ψ y * (chi S x * chi S y)) / (2^n * 2^n) := by
    simp only [ft, ex]
    rw [div_mul_div_comm, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [h, ← sum_div]
  rw [sum_comm]
  have k (x : Vertex n) : ∑ S, ∑ y, φ x * ψ y * (chi S x * chi S y) = 2^n * (φ x * ψ x) := by
    rw [sum_comm]
    simp_rw [← mul_sum, chi_orthogonal]
    simp [mul_comm]
  simp_rw [k, ← mul_sum, ex]
  rw [mul_div_mul_left _ _ two_pow_pos'.ne']

theorem ft_comp_anti (φ : Vertex n → ℝ) (S : Finset (Fin n)) :
    ft (fun x => φ (anti x)) S = (-1)^S.card * ft φ S := by
  unfold ft
  rw [← ex_mul, ← ex_anti]
  refine ex_congr fun x => ?_
  simp only [anti_anti, chi_anti]; ring

theorem parseval_anti (φ ψ : Vertex n → ℝ) :
    ∑ S : Finset (Fin n), (-1)^S.card * (ft φ S * ft ψ S) = ex fun x => φ x * ψ (anti x) := by
  rw [← parseval_two φ (fun x => ψ (anti x))]
  refine sum_congr rfl fun S _ => ?_
  rw [ft_comp_anti]; ring

theorem ft_empty (φ : Vertex n → ℝ) : ft φ ∅ = ex φ := by simp [ft, chi]

theorem ex_ind (c : ℝ) (F : Finset (Vertex n)) : ex (ind c F) = c * F.card / 2^n := by
  simp [ex, ind, mul_comm]

theorem ft_ind (c : ℝ) (F : Finset (Vertex n)) (S) :
    ft (ind c F) S = c * (∑ x ∈ F, chi S x) / 2^n := by
  simp only [ft, ex, ind, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, mul_sum]

theorem ex_ind_mul (c : ℝ) (F : Finset (Vertex n)) (φ : Vertex n → ℝ) :
    ex (fun x => ind c F x * φ x) = c * (∑ x ∈ F, φ x) / 2^n := by
  simp only [ex, ind, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, mul_sum]

/-! ### Density one sixteenth -/

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card)
include hF

theorem card_pos16 : (0 : ℝ) < F.card := by
  have : (0 : ℝ) < 2^n := by positivity
  linarith

theorem ft_eq_coe (S) : ft (ind 16 F) S = coe F S := by
  have h0 := card_pos16 F hF
  rw [ft_ind, coe, hF, mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)]

theorem ex_ind16 : ex (ind 16 F) = 1 := by
  have h0 := card_pos16 F hF
  rw [ex_ind, hF]; exact div_self (by positivity)

theorem levels_total16 : ∑ j ∈ range (n+1), lev F j = 16 := by
  have h0 := card_pos16 F hF
  have h := sum_levels F (fun _ => 1)
  simp only [one_mul] at h
  rw [← h]
  simp_rw [coe_sq]
  rw [← sum_div, parseval, hF]
  field_simp

theorem tau_eq16 : tau F = 16 * (F.filter fun x => anti x ∈ F).card / F.card := by
  have h0 := card_pos16 F hF
  unfold tau
  rw [pair_levels F (by exact_mod_cast h0)]
  have (x y : Vertex n) : ∑ s : Finset (Fin n), (-1 : ℝ)^s.card * (chi s x * chi s y) =
      if anti x = y then 2^n else 0 := by
    simp_rw [← mul_assoc, ← chi_anti]
    exact chi_orthogonal _ _
  simp_rw [this, sum_ite_eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, hF]
  field_simp

theorem tau_nonneg16 : 0 ≤ tau F := by
  rw [tau_eq16 F hF]; positivity
end

/-- Negative correlation of a down-closed set with the reflection of another. -/
theorem anti_card_le (F G : Finset (Vertex n)) (hF : DownClosed F) (hG : DownClosed G) :
    2^n * ((F.filter fun x => anti x ∈ G).card : ℝ) ≤ F.card * G.card := by
  let f : Vertex n → ℝ := fun x => if x ∈ F then 0 else 1
  let g : Vertex n → ℝ := fun x => if anti x ∈ G then 1 else 0
  have hf : Monotone f := by
    intro x y hxy
    simp only [f]
    by_cases hy : y ∈ F
    · simp [hy, down_iff F hF hy hxy]
    · by_cases hx : x ∈ F <;> simp [hx, hy]
  have hg : Monotone g := by
    intro x y hxy
    simp only [g]
    by_cases hx : anti x ∈ G
    · have : anti y ∈ G := down_iff G hG hx (by
        intro i
        have := hxy i
        cases h1 : x i <;> cases h2 : y i <;> simp_all [anti])
      simp [hx, this]
    · by_cases hy : anti y ∈ G <;> simp [hx, hy]
  have key := fkg (μ := fun _ : Vertex n => (1 : ℝ)) (f := f) (g := g)
    (fun _ => zero_le_one) (fun x => by simp only [f]; split <;> simp)
    (fun x => by simp only [g]; split <;> simp) hf hg (by simp)
  simp only [one_mul] at key
  have s1 : ∑ x, g x = G.card := by
    have : ∑ x : Vertex n, g x = ∑ x : Vertex n, if x ∈ G then (1:ℝ) else 0 :=
      sum_anti (fun x => if x ∈ G then (1 : ℝ) else 0)
    rw [this]; simp
  have s2 : ∑ x, f x = 2^n - F.card := by
    have : ∀ x, f x = 1 - if x ∈ F then (1 : ℝ) else 0 := by
      intro x; simp only [f]; split <;> simp
    simp_rw [this, sum_sub_distrib]; simp
  have s3 : ∑ x, f x * g x = G.card - (F.filter fun x => anti x ∈ G).card := by
    have : ∀ x, f x * g x = g x - if x ∈ F then (if anti x ∈ G then (1 : ℝ) else 0) else 0 := by
      intro x; simp only [f, g]; split <;> simp
    simp_rw [this, sum_sub_distrib, s1]
    congr 1
    rw [sum_ite_mem, univ_inter, ← sum_filter]; simp
  have s4 : ∑ _x : Vertex n, (1 : ℝ) = 2^n := by simp
  rw [s1, s2, s3, s4] at key
  linarith

theorem tau_le_one16 (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) :
    tau F ≤ 1 := by
  have h0 := card_pos16 F hF
  have := anti_card_le F F hd hd
  rw [tau_eq16 F hF, div_le_one h0]
  rw [hF] at this
  nlinarith

/-- The parity sum as an antipodal average. -/
theorem ex_anti_ind (c : ℝ) (F G : Finset (Vertex n)) :
    ex (fun x => ind c F x * ind c G (anti x)) = c^2 * (F.filter fun x => anti x ∈ G).card / 2^n := by
  rw [ex_ind_mul]
  simp only [ind]
  rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-! ### Influences -/

theorem toggle_mem_iff (F : Finset (Vertex n)) (hd : DownClosed F) (i : Fin n) (x : Vertex n) :
    (x ∈ F ∧ toggle i x ∉ F) → x i = false := by
  rintro ⟨h1, h2⟩
  cases h : x i
  · rfl
  · exact absurd (hd x h1 i h) h2

/-- Half-difference identity: the mass of the characters through `i` is twice the density times
the bias. -/
theorem influence (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (i : Fin n) :
    ∑ S : Finset (Fin n) with i ∈ S, coe F S^2 = 8 * coe F {i} := by
  have h0 := card_pos16 F hF
  let f := ind 16 F
  let φ : Vertex n → ℝ := fun x => f x - f (toggle i x)
  have hφ (S) : ft φ S = if i ∈ S then 2 * coe F S else 0 := by
    have e : ft (fun x => f (toggle i x)) S = if i ∈ S then - ft f S else ft f S := by
      unfold ft ex
      rw [← sum_toggle i]
      simp_rw [toggle_twice]
      split
      · next h =>
        rw [← neg_div, ← sum_neg_distrib]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        have h (y : Vertex n) : chi S y = chi {i} y * chi (S.erase i) y := by
          unfold chi
          rw [prod_singleton, mul_prod_erase S (fun j => if y j then (-1 : ℝ) else 1) h]
        rw [h, h, chi_toggle (notMem_erase _ _), chi_single, chi_single, toggle_self]
        cases x i <;> simp
      · next h => simp_rw [chi_toggle h]
    rw [show φ = fun x => f x - f (toggle i x) from rfl, ft_sub, e, ft_eq_coe F hF]
    split <;> ring
  have p := parseval_two φ φ
  simp_rw [hφ] at p
  have l : ∑ S : Finset (Fin n), (if i ∈ S then 2 * coe F S else 0) * (if i ∈ S then 2 * coe F S else 0)
      = 4 * ∑ S : Finset (Fin n) with i ∈ S, coe F S^2 := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split <;> ring
  rw [l] at p
  have r : ex (fun x => φ x * φ x) = 16 * (ex fun x => φ x * chi {i} x) := by
    rw [← ex_mul]
    refine ex_congr fun x => ?_
    simp only [φ, f, ind]
    rw [chi_single]
    by_cases h1 : x ∈ F <;> by_cases h2 : toggle i x ∈ F
    · simp [h1, h2]
    · have := toggle_mem_iff F hd i x ⟨h1, h2⟩
      simp [h1, h2, this]
    · have := toggle_mem_iff F hd i (toggle i x) ⟨h2, by rwa [toggle_twice]⟩
      rw [toggle_self] at this
      have hx : x i = true := by simpa using this
      simp [h1, h2, hx]
    · simp [h1, h2]
  rw [r, show (ex fun x => φ x * chi {i} x) = ft φ {i} from rfl, hφ, ite_eq_left (mem_singleton_self i)] at p
  linarith

theorem sum_level_index (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) :
    ∑ j ∈ range (n+1), (j:ℝ) * lev F j = 8 * ∑ i, coe F {i} := by
  rw [← sum_levels F (fun j => (j:ℝ)), mul_sum]
  simp_rw [← influence F hF hd, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp

theorem level_index_row (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (b : ℝ) (hb : ∀ i, coe F {i} ≤ b) :
    8 * lev F 1 ≤ b * ∑ j ∈ range (n+1), (j:ℝ) * lev F j := by
  rw [sum_level_index F hF hd, lev_one, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hb i) (coe_nonneg F hd i)

end FangHuang
