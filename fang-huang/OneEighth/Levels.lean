module
public import OneEighth.Krawtchouk

@[expose] public section
/-! Normalized level masses of a family of density one eighth. -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem mass_eval' (F : Finset (Vertex n)) (b : Finset (Fin n) → ℝ) :
    (∑ s, b s * mass F s) = ∑ x ∈ F, ∑ y ∈ F, ∑ s, b s * (chi s x * chi s y) := by
  simp only [mass, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def anti (x : Vertex n) : Vertex n := fun i => !(x i)

@[simp] theorem anti_anti (x : Vertex n) : anti (anti x) = x := by funext i; simp [anti]

theorem chi_anti (s : Finset (Fin n)) (x : Vertex n) : chi s (anti x) = (-1 : ℝ)^s.card * chi s x := by
  rw [← prod_const, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : x i <;> simp [anti, h]

theorem chi_mul (s : Finset (Fin n)) (x y : Vertex n) :
    chi s x * chi s y = chi s (fun i => x i ^^ y i) := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

theorem wt_xor (x y : Vertex n) : wt (fun i => x i ^^ y i) = hammingDist x y := by
  unfold wt hammingDist
  congr 1
  ext i
  rw [mem_filter, mem_filter]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Character averages over the family. -/
noncomputable def coe (F : Finset (Vertex n)) (s : Finset (Fin n)) : ℝ :=
  (∑ x ∈ F, chi s x) / F.card

/-- Level masses, normalized so that level zero is one. -/
noncomputable def lev (F : Finset (Vertex n)) (j : ℕ) : ℝ :=
  ∑ s : Finset (Fin n) with s.card = j, coe F s ^ 2

theorem lev_nonneg (F : Finset (Vertex n)) (j : ℕ) : 0 ≤ lev F j :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem coe_sq (F : Finset (Vertex n)) (s : Finset (Fin n)) :
    coe F s ^ 2 = mass F s / F.card ^ 2 := by rw [coe, div_pow, mass]

theorem sum_levels (F : Finset (Vertex n)) (b : ℕ → ℝ) :
    ∑ s, b s.card * coe F s ^ 2 = ∑ j ∈ range (n+1), b j * lev F j := by
  unfold lev
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := card)]
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.mp hs).2]
  · intro s _
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)

theorem coe_empty (F : Finset (Vertex n)) (hF : 0 < F.card) : coe F ∅ = 1 := by
  have : (F.card : ℝ) ≠ 0 := by positivity
  simp [coe, chi, this]

theorem lev_zero (F : Finset (Vertex n)) (hF : 0 < F.card) : lev F 0 = 1 := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = 0) = {∅} := by ext s; simp
  rw [lev, this, sum_singleton, coe_empty F hF, one_pow]

theorem lev_one (F : Finset (Vertex n)) : lev F 1 = ∑ i, coe F {i} ^ 2 := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = 1) = univ.image (fun i => {i}) := by
    ext s; simp [card_eq_one, eq_comm]
  rw [lev, this, sum_image (by intro a _ b _ h; simpa using h)]

theorem lev_top (F : Finset (Vertex n)) : lev F n = coe F univ ^ 2 := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = n) = {univ} := by
    ext s
    have := card_eq_iff_eq_univ s
    rw [Fintype.card_fin] at this
    simp [this]
  rw [lev, this, sum_singleton]

/-- Radial sums over ordered pairs in terms of levels. -/
theorem pair_levels (F : Finset (Vertex n)) (_ : 0 < F.card) (b : ℕ → ℝ) :
    ∑ j ∈ range (n+1), b j * lev F j =
      (∑ x ∈ F, ∑ y ∈ F, ∑ s, b s.card * (chi s x * chi s y)) / F.card^2 := by
  rw [← sum_levels, ← mass_eval', sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [coe_sq]; ring

theorem levels_total (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) :
    ∑ j ∈ range (n+1), lev F j = 8 := by
  have h0 : (0 : ℝ) < F.card := by have : (0 : ℝ) < 2^n := by positivity
                                   linarith
  have h := sum_levels F (fun _ => 1)
  simp only [one_mul] at h
  rw [← h]
  simp_rw [coe_sq]
  rw [← sum_div, parseval, hF]
  field_simp

noncomputable def tau (F : Finset (Vertex n)) : ℝ := ∑ j ∈ range (n+1), (-1)^j * lev F j

theorem tau_eq (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) :
    tau F = 8 * (F.filter fun x => anti x ∈ F).card / F.card := by
  have h0 : (0 : ℝ) < F.card := by have : (0 : ℝ) < 2^n := by positivity
                                   linarith
  unfold tau
  rw [pair_levels F (by exact_mod_cast h0)]
  have (x y : Vertex n) : ∑ s : Finset (Fin n), (-1 : ℝ)^s.card * (chi s x * chi s y) =
      if anti x = y then 2^n else 0 := by
    simp_rw [← mul_assoc, ← chi_anti]
    exact chi_orthogonal _ _
  simp_rw [this, sum_ite_eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, hF]
  field_simp

theorem tau_nonneg (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) : 0 ≤ tau F := by
  rw [tau_eq F hF]; positivity

/-- Distance counts are nonnegative. -/
theorem distance_row (F : Finset (Vertex n)) (hF : 0 < F.card) (m : ℕ) :
    0 ≤ ∑ j ∈ range (n+1), (kr j (n-j) m : ℝ) * lev F j := by
  rw [pair_levels F hF]
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) (by positivity)
  simp_rw [chi_mul, ← sum_sphere, sum_mul]
  rw [sum_comm]
  refine sum_nonneg fun z _ => ?_
  simp_rw [ite_mul, zero_mul]
  split
  · rw [chi_orthogonal]; split <;> positivity
  · simp

/-- The cost of a truncated kernel in terms of levels. -/
theorem cost_levels (t : ℕ) (F : Finset (Vertex n)) (hF : 0 < F.card) :
    -(2 : ℝ)^n * cost (fun d => ((min d t : ℕ) : ℝ)) F =
      F.card^2 * ∑ j ∈ range (n+1), (lam n t j : ℝ) * lev F j := by
  have h0 : (F.card : ℝ) ≠ 0 := by positivity
  rw [cost_expansion, ← sum_levels, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [coe_sq]
  have : eig (fun d => ((min d t : ℕ) : ℝ)) s = lam n t s.card := by
    unfold eig lam
    rw [radial_sum (fun d => -((min d t : ℕ) : ℝ))]
    push_cast; rfl
  rw [this]; field_simp

/-! ### Down-closed families -/

theorem down_iff (F : Finset (Vertex n)) (hd : DownClosed F) {x y : Vertex n} (hx : x ∈ F)
    (h : y ≤ x) : y ∈ F := by
  induction hw : wt x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases he : y = x
    · exact he ▸ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hxi : x i = true ∧ y i = false := by
      have := h i
      cases hx : x i <;> cases hy : y i <;> rw [hx, hy] at this hi
      · simp at hi
      · exact absurd (this rfl) Bool.false_ne_true
      · simp
      · simp at hi
    have hs : wt (toggle i x) < w := by
      have := wt_toggle (i := i) (x := toggle i x) (by simp [toggle_self, hxi.1])
      rw [toggle_twice] at this; omega
    refine ih _ hs (hd x hx i hxi.1) ?_ rfl
    intro j
    by_cases hj : j = i
    · subst hj; simp [hxi.2]
    · simpa [toggle, hj] using h j

theorem tau_le_one (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) (hd : DownClosed F) :
    tau F ≤ 1 := by
  have h0 : (0 : ℝ) < F.card := by have : (0 : ℝ) < 2^n := by positivity
                                   linarith
  let f : Vertex n → ℝ := fun x => if x ∈ F then 0 else 1
  let g : Vertex n → ℝ := fun x => if anti x ∈ F then 1 else 0
  have hf : Monotone f := by
    intro x y hxy
    simp only [f]
    by_cases hy : y ∈ F
    · simp [hy, down_iff F hd hy hxy]
    · by_cases hx : x ∈ F <;> simp [hx, hy]
  have hg : Monotone g := by
    intro x y hxy
    simp only [g]
    by_cases hx : anti x ∈ F
    · have : anti y ∈ F := down_iff F hd hx (by
        intro i
        have := hxy i
        cases h1 : x i <;> cases h2 : y i <;> simp_all [anti])
      simp [hx, this]
    · by_cases hy : anti y ∈ F <;> simp [hx, hy]
  have key := fkg (μ := fun _ : Vertex n => (1 : ℝ)) (f := f) (g := g)
    (fun _ => zero_le_one) (fun x => by simp only [f]; split <;> simp)
    (fun x => by simp only [g]; split <;> simp) hf hg (by simp)
  simp only [one_mul] at key
  have s1 : ∑ x, g x = F.card := by
    have : ∑ x : Vertex n, g x = ∑ x : Vertex n, if x ∈ F then (1:ℝ) else 0 :=
      Equiv.sum_comp (Function.Involutive.toPerm (anti (n := n)) anti_anti)
        (fun x => if x ∈ F then (1 : ℝ) else 0)
    rw [this]; simp
  have s2 : ∑ x, f x = 2^n - F.card := by
    have : ∀ x, f x = 1 - if x ∈ F then (1 : ℝ) else 0 := by
      intro x; simp only [f]; split <;> simp
    simp_rw [this, sum_sub_distrib]; simp
  have s3 : ∑ x, f x * g x = F.card - (F.filter fun x => anti x ∈ F).card := by
    have : ∀ x, f x * g x = g x - if x ∈ F then (if anti x ∈ F then (1 : ℝ) else 0) else 0 := by
      intro x; simp only [f, g]; split <;> simp
    simp_rw [this, sum_sub_distrib, s1]
    congr 1
    rw [sum_ite_mem, univ_inter, ← sum_filter]; simp
  have s4 : ∑ _x : Vertex n, (1 : ℝ) = 2^n := by simp
  rw [s1, s2, s3, s4, hF] at key
  rw [tau_eq F hF, div_le_one h0]
  nlinarith

/-- Pairing along a coordinate of the character leaves only boundary vertices. -/
theorem abs_sum_chi_le (F : Finset (Vertex n)) (hd : DownClosed F) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∈ s) : |∑ x ∈ F, chi s x| ≤ ∑ x ∈ F, chi {i} x := by
  let B := F.filter fun x => toggle i x ∉ F
  have red (s : Finset (Fin n)) (hi : i ∈ s) : ∑ x ∈ F, chi s x = ∑ x ∈ B, chi s x := by
    rw [← sum_filter_add_sum_filter_not F (fun x => toggle i x ∉ F)]
    simp only [not_not]
    rw [add_eq_left]
    apply sum_involution (fun x _ => toggle i x)
    · intro x _
      have h (y : Vertex n) : chi s y = chi {i} y * chi (s.erase i) y := by
        unfold chi
        rw [prod_singleton, mul_prod_erase s (fun j => if y j then (-1 : ℝ) else 1) hi]
      rw [h, h, chi_toggle (notMem_erase _ _)]
      cases hx : x i <;> simp [chi, toggle, hx]
    · intro x _ _ h
      have := congrFun h i
      rw [toggle_self] at this
      cases hx : x i <;> simp [hx] at this
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h2, by rwa [toggle_twice]⟩
    · intro x _; exact toggle_twice i x
  rw [red s hi, red {i} (mem_singleton_self i)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  have hx0 : x i = false := by
    cases h : x i
    · rfl
    · exact absurd (hd x h1 i h) h2
  have : |chi s x| = 1 := by
    have := chi_sq s x
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (chi s x)]
  rw [this]; simp [chi, hx0]

theorem abs_coe_le (F : Finset (Vertex n)) (hd : DownClosed F) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∈ s) : |coe F s| ≤ coe F {i} := by
  unfold coe
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_chi_le F hd s i hi) (Nat.cast_nonneg _)

theorem coe_nonneg (F : Finset (Vertex n)) (hd : DownClosed F) (i : Fin n) : 0 ≤ coe F {i} :=
  (abs_nonneg _).trans (abs_coe_le F hd {i} i (mem_singleton_self i))

theorem abs_chi (s : Finset (Fin n)) (x : Vertex n) : |chi s x| = 1 := by
  have := chi_sq s x
  rw [← sq_abs] at this
  nlinarith [abs_nonneg (chi s x)]

theorem coe_le_one (F : Finset (Vertex n)) (s : Finset (Fin n)) : coe F s ≤ 1 := by
  unfold coe
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  calc _ ≤ ∑ _x ∈ F, (1 : ℝ) := sum_le_sum fun x _ => (le_abs_self _).trans (abs_chi s x).le
    _ = _ := by simp

end FangHuang
