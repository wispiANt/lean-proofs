module

public import Joined.Short.LargeCore
public import Joined.Short.Rounding

@[expose] public section

/-! The large-coefficient estimate at the start of §28. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- `f` with its average on each part removed. -/
noncomputable def centreParts {a : Parameters} (b : Split a) (f : Fin a.n → ℝ) (x : Fin a.n) : ℝ :=
  f x + if x.val < b.m then -((∑ y ∈ initialSegment a.n b.m, f y) / b.m)
    else -((∑ y ∈ (initialSegment a.n b.m)ᶜ, f y) / b.N)

variable {a : Parameters} {b : Split a}

theorem centreParts_facts (hm : b.m ≤ a.n) (hm₀ : 0 < b.m) (hN₀ : 0 < b.N) (f : Fin a.n → ℝ) :
    CenteredOnParts b (centreParts b f) ∧ ∑ x, (centreParts b f x)^2 ≤ ∑ x, (f x)^2 := by
  classical
  let P := initialSegment a.n b.m
  have cP : P.card = b.m := card_initialSegment hm
  have cQ : Pᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, cP]; rfl
  have hmR : (0 : ℝ) < b.m := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < b.N := by exact_mod_cast hN₀
  have memP (x : Fin a.n) : x ∈ P ↔ x.val < b.m := by simp [P, initialSegment]
  have ein (x) (hx : x ∈ P) : centreParts b f x = f x + -((∑ y ∈ P, f y) / b.m) := by
    simp only [centreParts, if_pos ((memP x).mp hx), P]
  have eout (x) (hx : x ∈ Pᶜ) : centreParts b f x = f x + -((∑ y ∈ Pᶜ, f y) / b.N) := by
    simp only [centreParts, if_neg fun h => mem_compl.mp hx ((memP x).mpr h), P]
  have zin : ∑ x ∈ P, (f x + -((∑ y ∈ P, f y) / b.m)) = 0 := by
    rw [sum_add_distrib, sum_const, cP, nsmul_eq_mul]; field_simp; ring
  have zout : ∑ x ∈ Pᶜ, (f x + -((∑ y ∈ Pᶜ, f y) / b.N)) = 0 := by
    rw [sum_add_distrib, sum_const, cQ, nsmul_eq_mul]; field_simp; ring
  refine ⟨⟨(sum_congr rfl ein).trans zin, (sum_congr rfl eout).trans zout⟩, ?_⟩
  rw [← sum_add_sum_compl P, ← sum_add_sum_compl P (fun x => (f x)^2)]
  refine add_le_add ?_ ?_
  · rw [sum_congr rfl fun x hx => by rw [ein x hx]]
    exact sum_sq_shift P _ zin
  · rw [sum_congr rfl fun x hx => by rw [eout x hx]]
    exact sum_sq_shift Pᶜ _ zout

/-- Products with a centred function see `f` itself on each part. -/
theorem centreParts_inner (hm : b.m ≤ a.n) {c : Fin a.n → ℝ} (hc : CenteredOnParts b c)
    (f : Fin a.n → ℝ) :
    ∑ x, insideCoeff hm c x * insideCoeff hm (centreParts b f) x =
        ∑ x, insideCoeff hm c x * insideCoeff hm f x ∧
      ∑ x, outsideCoeff hm c x * outsideCoeff hm (centreParts b f) x =
        ∑ x, outsideCoeff hm c x * outsideCoeff hm f x := by
  obtain ⟨hI, hO⟩ := hc
  rw [← sum_insideCoeff hm] at hI
  rw [compl_eq_univ_sdiff, ← sum_outsideCoeff hm] at hO
  have e₁ (x : Fin b.m) : insideCoeff hm (centreParts b f) x = insideCoeff hm f x +
      -((∑ y ∈ initialSegment a.n b.m, f y) / b.m) := by
    have : (insideLabel hm x).val < b.m := x.isLt
    simp only [insideCoeff, centreParts, if_pos this]
  have e₂ (x : Fin b.N) : outsideCoeff hm (centreParts b f) x = outsideCoeff hm f x +
      -((∑ y ∈ (initialSegment a.n b.m)ᶜ, f y) / b.N) := by
    have : ¬ (outsideLabel hm x).val < b.m := not_lt.mpr (Nat.le_add_right _ _)
    simp only [outsideCoeff, centreParts, if_neg this]
  constructor
  · simp only [e₁, mul_add, sum_add_distrib, ← sum_mul]
    rw [hI, zero_mul, add_zero]
  · simp only [e₂, mul_add, sum_add_distrib, ← sum_mul]
    rw [hO, zero_mul, add_zero]

/-- The part of the coefficients above `R`. -/
noncomputable def above {n : ℕ} (R : ℝ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if R < |c x| then c x else 0

theorem above_bounds {n : ℕ} {R : ℝ} (hR : 0 < R) (c : Fin n → ℝ) (x : Fin n) :
    |above R c x| ≤ (above R c x)^2 / R ∧
      (if R < |c x| then (1 : ℝ) else 0) ≤ (above R c x)^2 / R^2 := by
  unfold above
  split_ifs with h
  · rw [le_div_iff₀ hR, le_div_iff₀ (by positivity), one_mul, ← sq_abs (c x)]
    constructor <;> nlinarith [abs_nonneg (c x)]
  · simp

set_option maxHeartbeats 800000 in
/-- Finite form of the large-coefficient estimate. -/
theorem large_finite (hm : b.m ≤ a.n) (hm₀ : 0 < b.m) (hN₀ : 0 < b.N)
    (hK₂ : 2 ≤ b.K) (hg₂ : 2 ≤ b.g) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N)
    {c : Fin a.n → ℝ} (hc : CenteredOnParts b c) {κ ρ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : κ ≤ (b.K : ℝ) * (b.m - b.K) / (b.m * (b.m - 1)))
    (h₂ : κ ≤ (b.g : ℝ) * (b.N - b.g) / (b.N * (b.N - 1)))
    (hρ₁ : (b.K : ℝ) / b.m ≤ ρ) (hρ₂ : (b.g : ℝ) / b.N ≤ ρ)
    {U : ChainOrders b → ℝ} {A S C F ε θ φ : ℝ} (hA : 0 < A) (hS : 0 < S) (hθ : 0 < θ)
    (hφ : 0 < φ) (hsq : ρ * ∑ x, (c x)^2 ≤ C * S^2)
    (hF : expectation univ (fun o => (U o)^4) ≤ F * S^4)
    (hR : expectation univ (fun o => (U o - score c ((chainOfOrders o).row 0))^2) ≤ ε * S^2) :
    κ * ∑ x ∈ univ.filter (fun x => A * S < |c x|), (c x)^2 ≤
      S^2 * (θ * (3 * (2 * C) + 2 * (C^2 / A^2) + 1 + F) +
        (φ * F + C / A^2 / (4 * φ) + C^2 / A^2 + ε) / (4 * θ)) := by
  classical
  let f := above (A * S) c
  let d := centreParts b f
  let e := b.K * ((∑ y ∈ initialSegment a.n b.m, f y) / b.m) +
    b.g * ((∑ y ∈ (initialSegment a.n b.m)ᶜ, f y) / b.N)
  have hAS : 0 < A * S := mul_pos hA hS
  obtain ⟨hd, hds⟩ : CenteredOnParts b d ∧ ∑ x, (d x)^2 ≤ ∑ x, (f x)^2 :=
    centreParts_facts hm hm₀ hN₀ f
  have hQf : ∑ x ∈ univ.filter (fun x => A * S < |c x|), (c x)^2 = ∑ x, (f x)^2 := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [f, above]; split_ifs <;> simp
  have hQc : ∑ x, (f x)^2 ≤ ∑ x, (c x)^2 := by
    refine sum_le_sum fun x _ => ?_
    simp only [f, above]; split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (c x)
  have hQC : ρ * ∑ x, (f x)^2 ≤ C * S^2 := (mul_le_mul_of_nonneg_left hQc hρ).trans hsq
  have hcf (x) : c x * f x = (f x)^2 := by
    simp only [f, above]; split_ifs <;> ring
  obtain ⟨i₁, i₂⟩ := centreParts_inner hm hc f
  have j₁ : 0 ≤ ∑ x, insideCoeff hm c x * insideCoeff hm d x := by
    rw [i₁]; exact sum_nonneg fun x _ => by rw [insideCoeff, insideCoeff, hcf]; positivity
  have j₂ : 0 ≤ ∑ x, outsideCoeff hm c x * outsideCoeff hm d x := by
    rw [i₂]; exact sum_nonneg fun x _ => by rw [outsideCoeff, outsideCoeff, hcf]; positivity
  have hin : ∑ x, c x * d x = ∑ x, (f x)^2 := by
    obtain ⟨z₁, z₂⟩ := hc
    rw [← sum_add_sum_compl (initialSegment a.n b.m)]
    rw [← sum_add_sum_compl (initialSegment a.n b.m) (fun x => (f x)^2)]
    have memP (x : Fin a.n) : x ∈ initialSegment a.n b.m ↔ x.val < b.m := by simp [initialSegment]
    congr 1
    · rw [sum_congr rfl fun x hx => by
        rw [show c x * d x = (f x)^2 + c x * -((∑ y ∈ initialSegment a.n b.m, f y) / b.m) by
          simp only [d, centreParts, if_pos ((memP x).mp hx)]; rw [mul_add, hcf]]]
      rw [sum_add_distrib, ← sum_mul, z₁, zero_mul, add_zero]
    · rw [sum_congr rfl fun x hx => by
        rw [show c x * d x = (f x)^2 + c x * -((∑ y ∈ (initialSegment a.n b.m)ᶜ, f y) / b.N) by
          simp only [d, centreParts, if_neg fun h => mem_compl.mp hx ((memP x).mpr h)]
          rw [mul_add, hcf]]]
      rw [sum_add_distrib, ← sum_mul, z₂, zero_mul, add_zero]
  have hscore (o : ChainOrders b) : score d ((chainOfOrders o).row 0) =
      score f ((chainOfOrders o).row 0) - e := by
    have h := score_step hm (-((∑ y ∈ initialSegment a.n b.m, f y) / b.m))
      (-((∑ y ∈ (initialSegment a.n b.m)ᶜ, f y) / b.N)) o (j := 0)
      ⟨by omega, by omega, by omega, by omega⟩
    have h' : score d ((chainOfOrders o).row 0) = score f ((chainOfOrders o).row 0) + _ :=
      sum_add_distrib
    rw [h']
    refine (congrArg _ h).trans ?_
    simp only [e, Int.cast_zero]; ring
  -- both parts of a nonnegative function
  have hparts (t : Fin a.n → ℝ) (ht : ∀ x, 0 ≤ t x) :
      (b.K : ℝ) / b.m * ∑ x, insideCoeff hm t x + (b.g : ℝ) / b.N * ∑ x, outsideCoeff hm t x ≤
        ρ * ∑ x, t x := by
    have q₁ : 0 ≤ ∑ x, insideCoeff hm t x := sum_nonneg fun _ _ => ht _
    have q₂ : 0 ≤ ∑ x, outsideCoeff hm t x := sum_nonneg fun _ _ => ht _
    have q₃ : ∑ x, t x = ∑ x, insideCoeff hm t x + ∑ x, outsideCoeff hm t x := by
      rw [sum_insideCoeff, sum_outsideCoeff, add_comm, sum_sdiff (subset_univ _)]
    rw [q₃]
    have := mul_le_mul_of_nonneg_right hρ₁ q₁
    have := mul_le_mul_of_nonneg_right hρ₂ q₂
    linarith
  have habs : |e| ≤ C / A * S := by
    have hmR : (0 : ℝ) < b.m := by exact_mod_cast hm₀
    have hNR : (0 : ℝ) < b.N := by exact_mod_cast hN₀
    have k₁ : |e| ≤ (b.K : ℝ) / b.m * ∑ x, insideCoeff hm (fun x => |f x|) x +
        (b.g : ℝ) / b.N * ∑ x, outsideCoeff hm (fun x => |f x|) x := by
      rw [sum_insideCoeff, sum_outsideCoeff, ← compl_eq_univ_sdiff]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, mul_div_assoc', div_mul_eq_mul_div]
        gcongr; exact abs_sum_le_sum_abs _ _
      · rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, mul_div_assoc', div_mul_eq_mul_div]
        gcongr; exact abs_sum_le_sum_abs _ _
    refine (k₁.trans (hparts _ fun _ => abs_nonneg _)).trans ?_
    calc
      _ ≤ ρ * ∑ x, (f x)^2 / (A * S) := by
        gcongr with x; exact (above_bounds hAS c x).1
      _ = ρ * (∑ x, (f x)^2) / (A * S) := by rw [← sum_div]; ring
      _ ≤ C * S^2 / (A * S) := by gcongr
      _ = _ := by field_simp
  let hit (o : ChainOrders b) : Prop := ∃ x ∈ (chainOfOrders o).row 0, A * S < |c x|
  have hp : density univ hit ≤ C / A^2 := by
    rw [density_eq_expectation]
    have k₁ : expectation univ (fun o : ChainOrders b => if hit o then (1 : ℝ) else 0) ≤
        expectation univ (fun o : ChainOrders b => score (fun x => if A * S < |c x| then (1 : ℝ) else 0)
          ((chainOfOrders o).row 0)) := by
      refine expectation_mono' fun o _ => ?_
      have hn : ∀ x ∈ (chainOfOrders o).row 0, (0 : ℝ) ≤ if A * S < |c x| then (1 : ℝ) else 0 :=
        fun x _ => by split_ifs <;> norm_num
      split_ifs with h
      · obtain ⟨x, hx, hh⟩ := h
        have := single_le_sum hn hx
        rwa [if_pos hh] at this
      · exact sum_nonneg hn
    rw [row_mean hm hK hg] at k₁
    refine (k₁.trans (hparts _ fun _ => by split_ifs <;> norm_num)).trans ?_
    calc
      _ ≤ ρ * ∑ x, (f x)^2 / (A * S)^2 := by
        gcongr with x; exact (above_bounds hAS c x).2
      _ = ρ * (∑ x, (f x)^2) / (A * S)^2 := by rw [← sum_div]; ring
      _ ≤ C * S^2 / (A * S)^2 := by gcongr
      _ = _ := by field_simp
  have hV := row_square hm hd (j := 0) (by omega) (by omega) (by omega) (by omega)
    (ρ := ρ) (by simpa using hρ₁) (by simpa using hρ₂)
  have hcov := row_covariance_lower hm hK hg hc hd h₁ h₂ j₁ j₂
  rw [hin] at hcov
  rw [hQf]
  simp only [hscore] at hV hcov
  refine large_core (univ : Finset (ChainOrders b)) (U := U)
    (Z := fun o => score c ((chainOfOrders o).row 0))
    (R := fun o => U o - score c ((chainOfOrders o).row 0))
    (W := fun o => score f ((chainOfOrders o).row 0)) (e := e) hit hS hθ hφ
    (fun o => by ring) ?_ hcov ?_ ?_ hp hF hR univ_nonempty
  · intro o ho
    refine sum_eq_zero fun x hx => ?_
    exact if_neg fun h => ho ⟨x, hx, h⟩
  · refine hV.trans ?_
    have := mul_le_mul_of_nonneg_left hds hρ
    linarith
  · have := pow_le_pow_left₀ (abs_nonneg e) habs 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    ring

end WindowShort
