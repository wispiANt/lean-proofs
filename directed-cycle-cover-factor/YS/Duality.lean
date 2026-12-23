module

public import YS.Statement
import YS.Vendor.Farkas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # Attainment and linear programming duality

The proof of `strong_duality` follows the module `Loom.Duality` of the fractional matching package,
with capacities `w` in place of `1`. -/

namespace YusterSharp

open Finset Matrix

namespace MultiDigraph

variable {V A : Type} (G : MultiDigraph V A) {k : ℕ} {w : A → ℝ}

variable {G} in
lemma IsDirCycle.injective {e : Fin k → A} (h : G.IsDirCycle e) : Function.Injective e :=
  Function.Injective.of_comp (f := G.src) h.1

lemma finite_covers [Finite A] : {t | ∃ U : Finset A, G.IsCover k U ∧ t = ∑ a ∈ U, w a}.Finite := by
  have := Fintype.ofFinite A
  exact (Set.finite_range fun U : Finset A => ∑ a ∈ U, w a).subset
    fun _ ⟨U, _, h⟩ => ⟨U, h.symm⟩

lemma tau_le_sum [Finite A] {U : Finset A} (hU : G.IsCover k U) : G.tau k w ≤ ∑ a ∈ U, w a :=
  csInf_le G.finite_covers.bddBelow ⟨U, hU, rfl⟩

lemma exists_cover [Fintype A] (hk : 0 < k) :
    ∃ U, G.IsCover k U ∧ G.tau k w = ∑ a ∈ U, w a := by
  have hne : {t | ∃ U : Finset A, G.IsCover k U ∧ t = ∑ a ∈ U, w a}.Nonempty :=
    ⟨_, univ, fun _ _ => ⟨⟨0, hk⟩, mem_univ _⟩, rfl⟩
  exact hne.csInf_mem G.finite_covers

variable [Fintype A] [DecidableEq A]

variable {G} in
/-- Weak duality. -/
lemma IsFracPacking.sum_le {y : Finset A → ℝ} (hy : G.IsFracPacking k w y) {x : A → ℝ}
    (hx : G.IsFracCover k x) : ∑ C, y C ≤ ∑ a, w a * x a := by
  calc ∑ C, y C ≤ ∑ C, y C * ∑ a ∈ C, x a := sum_le_sum fun C _ => by
        by_cases h : y C = 0
        · simp [h]
        obtain ⟨e, he, rfl⟩ := hy.2.1 C h
        rw [sum_image fun i _ j _ h => he.injective h]
        exact le_mul_of_one_le_right (hy.1 _) (hx.2 e he)
    _ = ∑ a, (∑ C with a ∈ C, y C) * x a := by
        simp only [mul_sum, sum_mul]
        exact sum_comm' (by simp)
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hy.2.2 a) (hx.1 a)

omit [Fintype A] [DecidableEq A] in
lemma isFracCover_one (hk : 0 < k) : G.IsFracCover k fun _ => 1 :=
  ⟨fun _ => zero_le_one, fun e _ => by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hk⟩

variable {G} in
lemma IsFracPacking.le_nuStar (hk : 0 < k) {y : Finset A → ℝ} (hy : G.IsFracPacking k w y) :
    ∑ C, y C ≤ G.nuStar k w :=
  le_csSup ⟨_, fun _ ⟨_, hy, h⟩ => h.trans_le (hy.sum_le (G.isFracCover_one hk))⟩ ⟨y, hy, rfl⟩

lemma isFracPacking_zero (hw : ∀ a, 0 ≤ w a) : G.IsFracPacking k w fun _ => 0 :=
  ⟨fun _ => le_rfl, fun _ h => absurd rfl h, fun a => by simpa using hw a⟩

lemma nuStar_nonneg (hk : 0 < k) (hw : ∀ a, 0 ≤ w a) : 0 ≤ G.nuStar k w := by
  simpa using (G.isFracPacking_zero hw).le_nuStar hk

lemma nuStar_le (hw : ∀ a, 0 ≤ w a) {x : A → ℝ} (hx : G.IsFracCover k x) :
    G.nuStar k w ≤ ∑ a, w a * x a :=
  csSup_le ⟨_, _, G.isFracPacking_zero hw, rfl⟩ fun _ ⟨_, hy, h⟩ => h.trans_le (hy.sum_le hx)

/-- Strong duality: a lower bound for all fractional covers is reached by a fractional packing. -/
theorem strong_duality (hw : ∀ a, 0 ≤ w a) {b : ℝ}
    (h : ∀ x, G.IsFracCover k x → b ≤ ∑ a, w a * x a) :
    ∃ y, G.IsFracPacking k w y ∧ b ≤ ∑ C, y C := by
  classical
  let H : Finset (Finset A) := univ.filter fun C => ∃ e : Fin k → A, G.IsDirCycle e ∧ C = univ.image e
  let M : Matrix (Option A) (Finset A ⊕ Option A) ℝ := Matrix.of fun i j =>
    Sum.elim (fun e => if e ∈ H then Option.elim i (-1) (fun v => if v ∈ e then 1 else 0)
      else 0) (fun k => if i = k then 1 else 0) j
  let c : Option A → ℝ := fun i => Option.elim i (-b) w
  have feasible : ∃ x, 0 ≤ x ∧ M *ᵥ x = c := by
    apply (Matrix.exists_nonneg_mulVec_eq_iff M c).2
    intro y hy
    have yn (i : Option A) : 0 ≤ y i := by
      simpa [vecMul, dotProduct, M] using hy (Sum.inr i)
    simp only [dotProduct, Fintype.sum_option, c, Option.elim_none, Option.elim_some]
    by_cases hz : y none = 0
    · simpa [hz] using sum_nonneg (s := univ) (fun v _ => mul_nonneg (yn (some v)) (hw v))
    have hp := lt_of_le_of_ne (yn none) (Ne.symm hz)
    have cv : G.IsFracCover k fun v => y (some v) / y none := by
      refine ⟨fun v => div_nonneg (yn _) hp.le, fun e he => ?_⟩
      have hh := hy (Sum.inl (univ.image e))
      have hm : univ.image e ∈ H := mem_filter.2 ⟨mem_univ _, e, he, rfl⟩
      rw [← sum_image (g := e) (f := fun v => y (some v) / y none) fun i _ j _ h => he.injective h,
        ← sum_div, le_div_iff₀ hp, one_mul]
      simp only [Pi.zero_apply, vecMul, dotProduct, Fintype.sum_option, M, of_apply, Sum.elim_inl,
        hm, ite_true, Option.elim_none, Option.elim_some, mul_ite, mul_one, mul_zero,
        sum_ite_mem, univ_inter] at hh
      linarith
    have cost := h _ cv
    simp only [← mul_div_assoc] at cost
    rw [← sum_div, le_div_iff₀ hp] at cost
    have : ∑ v, y (some v) * w v = ∑ v, w v * y (some v) := sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  obtain ⟨x, hx, heq⟩ := feasible
  refine ⟨fun e => if e ∈ H then x (.inl e) else 0, ⟨fun C => ?_, fun C hC => ?_, fun v => ?_⟩, ?_⟩
  · dsimp only; split_ifs
    exacts [hx _, le_rfl]
  · by_cases h : C ∈ H
    · exact (mem_filter.1 h).2
    · simp [h] at hC
  · have hv := congrFun heq (some v)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, M, c, of_apply, Sum.elim_inl, Sum.elim_inr,
      Option.elim_some, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at hv
    rw [sum_filter]
    have h1 : ∀ C, (if v ∈ C then if C ∈ H then x (.inl C) else 0 else 0) =
        if C ∈ H then if v ∈ C then x (.inl C) else 0 else 0 := fun C => by split_ifs <;> rfl
    simp only [h1]
    linarith [show 0 ≤ x (.inr (some v)) from hx _]
  · have hn := congrFun heq none
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, M, c, of_apply, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, neg_mul] at hn
    have h1 : ∑ C, (if C ∈ H then x (.inl C) else 0) = -∑ C, (if C ∈ H then -x (.inl C) else 0) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun C _ => by split_ifs <;> simp
    rw [h1]
    linarith [show 0 ≤ x (.inr none) from hx _]

/-- If every fractional cover rounds to a cover with loss `c`, then
`τ_k ≤ c ν*_k`. -/
theorem of_rounding (hk : 0 < k) (hw : ∀ a, 0 ≤ w a) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, G.IsFracCover k x → ∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a ≤ c * ∑ a, w a * x a) :
    G.tau k w ≤ c * G.nuStar k w := by
  obtain ⟨y, hy, hb⟩ := G.strong_duality (k := k) hw (b := G.tau k w / c) fun x hx => by
    obtain ⟨U, hU, h1⟩ := h x hx
    rw [div_le_iff₀ hc, mul_comm]
    exact (G.tau_le_sum hU).trans h1
  rw [div_le_iff₀ hc, mul_comm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (hy.le_nuStar hk) hc.le)

end MultiDigraph

end YusterSharp
