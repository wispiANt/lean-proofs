module

public import FixedProof.Corner.MainNode
public import FixedProof.LargeT.RowCap

@[expose] public section

/-! Masses count sets, comparison of `F` with balls, the tangent inequality. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C : ℝ} {P : Dat r}

theorem tangent {f : ℝ → ℝ} {a b c B y : ℝ} (hf : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ f z)
    (hf' : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z) (hc : ∀ z ∈ Set.Icc a b, deriv (deriv f) z ≤ -(2 * c))
    (hB : B ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f y ≤ f B + deriv f B * (y - B) - c * (y - B) ^ 2 := by
  have h1 : AntitoneOn (fun z => deriv f z + 2 * c * (z - B)) (Set.Icc a b) := by
    have hd : ∀ z ∈ Set.Icc a b, HasDerivAt (fun z => deriv f z + 2 * c * (z - B)) (deriv (deriv f) z + 2 * c) z := fun z hz => by
      have h2 := (hf' z hz).hasDerivAt.add (((hasDerivAt_id z).sub_const B).const_mul (2 * c))
      rw [mul_one] at h2
      exact h2
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [(hd z (interior_subset hz)).deriv]; linarith [hc z (interior_subset hz)]
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun z => f z - deriv f B * (z - B) + c * (z - B) ^ 2 := ⟨_, rfl⟩
  have kd : ∀ z ∈ Set.Icc a b, HasDerivAt k (deriv f z - deriv f B + 2 * c * (z - B)) z := fun z hz => by
    rw [hk]
    have h2 := ((hf z hz).hasDerivAt.sub (((hasDerivAt_id z).sub_const B).const_mul (deriv f B))).add
      ((((hasDerivAt_id z).sub_const B).pow 2).const_mul c)
    refine h2.congr_deriv ?_
    simp only [id]; push_cast; ring
  have key : k y ≤ k B := by
    rcases le_total B y with h | h
    · have hsub : Set.Icc B y ⊆ Set.Icc a b := Set.Icc_subset_Icc hB.1 hy.2
      refine antitoneOn_of_deriv_nonpos (convex_Icc B y) (fun z hz => (kd z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz => (kd z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
        (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      have hz := interior_subset hz
      rw [(kd z (hsub hz)).deriv]
      have := h1 hB (hsub hz) hz.1
      simp only [sub_self, mul_zero, add_zero] at this; linarith
    · have hsub : Set.Icc y B ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hB.2
      refine monotoneOn_of_deriv_nonneg (convex_Icc y B) (fun z hz => (kd z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz => (kd z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
        (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      have hz := interior_subset hz
      rw [(kd z (hsub hz)).deriv]
      have := h1 (hsub hz) hB hz.2
      simp only [sub_self, mul_zero, add_zero] at this; linarith
  rw [hk] at key
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero] at key
  linarith

/-- the mass of a family is the size of its lift -/
theorem mass_card (P : Dat r) {m : ℕ} (hm : m ≤ P.n) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset)
    (hd : ∀ I ∈ T, I.card ≤ P.d) : P.mass m P.d T = ((lift P.n P.d m T).card : ℝ) := by
  have h : ∀ A ∈ lift P.n P.d m T, A ∩ range m ∈ T := fun A hA => (mem_lift.mp hA).2
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  unfold Dat.mass
  refine sum_congr rfl fun J hJ => ?_
  have e : (lift P.n P.d m T).filter (fun A => A ∩ range m = J) = fib P.n P.d m J := by
    ext A; simp only [mem_filter, mem_lift, mem_fib]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hJ⟩, h2⟩
  rw [e, fib_card hm (mem_powerset.mp (hT hJ)) (hd J hJ), ← gb_nat, Nat.cast_sub (hd J hJ)]

namespace Env
variable (E : Env δ C P)
include E

theorem win_d {m : ℕ} (h : |(m:ℝ) - P.w| ≤ 2 * P.et * P.w) : P.Win m P.d :=
  ⟨h, le_rfl, by have := mul_nonneg E.N.et0.le P.t0.le; linarith⟩

theorem win_le {m : ℕ} {D : ℝ} (hw : P.Win m D) : m ≤ P.n := by
  have := (E.room hw).1
  have : (m:ℝ) ≤ P.n := by linarith
  exact_mod_cast this

/-- `x_m` is large against `t` -/
theorem tx {m : ℕ} {D z : ℝ} (hw : P.Win m D) (hz : P.Rk m z) : (P.t : ℝ) + P.et * P.t ≤ z := by
  have N := E.N
  obtain ⟨h1, -, -⟩ := hw
  obtain ⟨h4, h5⟩ := abs_le.mp h1
  obtain ⟨h6, h7⟩ := abs_le.mp hz
  have hr0 := P.r0
  have w0 := N.w0
  have t0 := P.t0
  have hh := N.h0
  have e1 := N.et1
  have d1 : δ ≤ 1 / 3000 := by
    have : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 N.d0.le
    linarith [E.Cd]
  have rd : r * δ ≤ 1 / 1000 := by
    have h1 : r * (1 * δ) ≤ r * (C * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right E.K.C1 N.d0.le) hr0.le
    linarith [E.rCd]
  have htr : P.t / r ≤ 1.01 * (P.w * P.h) := N.t3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hrh : r * P.h ≤ 0.001 := by
    have : r * P.h ≤ r * δ := by gcongr; exact N.hle
    linarith
  have ht : (P.t:ℝ) = r * (P.t / r) := by field_simp
  -- `t ≤ 0.00101 w`, and `r t ≤ 0.00101 r w`; need `4 t ≤ m / r`
  have hw2 : (P.t:ℝ) ≤ 1.01 * (r * P.h * P.w) := by
    have := mul_le_mul_of_nonneg_left htr hr0.le
    rw [← ht] at this; linarith
  have hrr : r * (r * P.h) ≤ 0.01 := by
    have k1 : r * (r * P.h) = r * r * P.h := by ring
    -- `h ≤ σ ≤ δ η ≤ δ²`
    have k2 : P.h ≤ δ * δ := N.hs.trans (N.se.trans (mul_le_mul_of_nonneg_left e1 N.d0.le))
    have k3 : (r * δ) * (r * δ) ≤ 1 / 1000 * (1 / 1000) := by have := N.d0; gcongr
    calc r * (r * P.h) ≤ r * (r * (δ * δ)) := by gcongr
      _ = (r * δ) * (r * δ) := by ring
      _ ≤ _ := by linarith
  have h8 : r * (P.t:ℝ) ≤ 0.0101 * P.w := by
    have := mul_le_mul_of_nonneg_left hw2 hr0.le
    have k : r * (1.01 * (r * P.h * P.w)) = 1.01 * (r * (r * P.h) * P.w) := by ring
    rw [k] at this
    have := mul_le_mul_of_nonneg_right hrr w0.le
    linarith
  have hx : P.x m = (m - P.t) / r := rfl
  have h9 : P.et * P.t ≤ 1 * P.t := mul_le_mul_of_nonneg_right (by linarith) t0.le
  have h10 : 5 * (P.t:ℝ) ≤ P.x m := by
    rw [hx, le_div_iff₀ hr0]
    have : P.et * P.w ≤ 1 / 3000 * P.w := mul_le_mul_of_nonneg_right (by linarith) w0.le
    have h11 : 3 * (P.t:ℝ) ≤ r * P.t := mul_le_mul_of_nonneg_right P.r3' t0.le
    linarith
  linarith

/-- `F` at an integer counts the sets of the ranks `K - t, …, K` -/
theorem F_ball {m K : ℕ} (hw : P.Win m P.d) (hK : P.Rk m K) : P.F m P.d K ≤ (ball P.n P.d m K).card := by
  have hm := E.win_le hw
  have htK : P.t ≤ K := by
    have := E.tx hw hK
    have : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
    have : (P.t:ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKd : K ≤ P.d := by
    have h1 := (E.x_le hw).1
    have h2 := (abs_le.mp hK).2
    have h3 := (E.room hw).2.1
    have : (K:ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  classical
  have h1 : ∀ l ∈ range (P.t + 1), P.W m P.d ((K:ℝ) - l) = (layer P.n P.d m (K - l)).card := fun l hl => by
    have hl := mem_range.mp hl
    rw [card_layer hm (by omega), ← Nat.cast_sub (by omega)]
    unfold Dat.W
    rw [← Nat.cast_sub (by omega), gb_nat, gb_nat]; push_cast; rfl
  unfold Dat.F
  rw [sum_congr rfl h1, ← Nat.cast_sum, ← card_biUnion]
  · refine Nat.cast_le.mpr (card_le_card fun A hA => ?_)
    obtain ⟨l, -, h2⟩ := mem_biUnion.mp hA
    exact mem_ball.mpr ⟨(mem_layer.mp h2).1, by have := (mem_layer.mp h2).2; omega⟩
  · intro l hl l' hl' hne
    have hl := mem_range.mp hl; have hl' := mem_range.mp hl'
    refine disjoint_left.mpr fun A h2 h3 => hne ?_
    have := (mem_layer.mp h2).2; have := (mem_layer.mp h3).2; omega

/-- a family of sets of size at most `y` has mass at most `2 F (y)` -/
theorem mass_up {m : ℕ} {D y : ℝ} (hw : P.Win m D) (hy : P.Rk m y) (hy' : P.Rk m (y - 1)) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset)
    (hs : ∀ I ∈ T, (I.card : ℝ) ≤ y) : 0 ≤ P.mass m D T ∧ P.mass m D T ≤ 2 * P.F m D y := by
  have hy0 : 0 ≤ y := by
    have := E.tx hw hy; have : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le; linarith [P.t0]
  have hyx := (abs_le.mp hy).2
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊y⌋₊ := ⟨_, rfl⟩
  have k1 : (k:ℝ) ≤ y := by rw [hk]; exact Nat.floor_le hy0
  have k2 : y < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one y
  have hkR : P.Rk m k := by
    have h1 := abs_le.mp hy; have h2 := abs_le.mp hy'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have W0 : ∀ j : ℕ, j ≤ k → 0 < P.W m D j := fun j hj => by
    have : (j:ℝ) ≤ k := by exact_mod_cast hj
    exact E.Wlow hw (Nat.cast_nonneg _) (by linarith)
  have p0 : ∀ j : ℕ, ¬ j ≤ k → prop m T j = 0 := fun j hj => prop_zero fun I hI he => hj (by
    rw [hk, ← he]; exact Nat.le_floor (hs I hI))
  have hkt : (P.t:ℝ) + P.et * P.t ≤ k := E.tx hw hkR
  have ett : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
  have htk : P.t ≤ k := by
    have : (P.t:ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkm : k ≤ m := by
    have h1 := (E.x_le hw).2.2
    have : (k:ℝ) ≤ m := by linarith
    exact_mod_cast this
  rw [mass_eq P m D hT]
  constructor
  · refine sum_nonneg fun j _ => ?_
    by_cases h : j ≤ k
    · exact mul_nonneg (W0 j h).le (prop_nonneg _ _ _)
    · rw [p0 j h, mul_zero]
  have h1 : ∑ j ∈ range (m + 1), P.W m D j * prop m T j ≤ ∑ j ∈ range (k + 1), P.W m D j := by
    have h2 : range (k + 1) ⊆ range (m + 1) := range_subset_range.mpr (by omega)
    rw [← sum_subset h2 (fun j _ hj => by rw [p0 j (by simpa using hj), mul_zero])]
    exact sum_le_sum fun j hj => mul_le_of_le_one_right (W0 j (by have := mem_range.mp hj; omega)).le (prop_le_one hT j)
  refine h1.trans ?_
  have h3 : ∑ j ∈ range (k + 1), P.W m D j ≤ P.F m D k + P.chi * P.W m D k := by
    have e : range (k + 1) = range (k - P.t) ∪ Ico (k - P.t) (k + 1) := range_split (by omega)
    rw [e, sum_union (range_disj _ _), add_comm]
    refine add_le_add (le_of_eq ?_) (le_trans ?_ (E.K.low hw hkR))
    · unfold Dat.F
      refine sum_bij' (fun j _ => k - j) (fun l _ => k - l) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := mem_Ico.mp hj; exact mem_range.mpr (by omega)
      · intro l hl; have := mem_range.mp hl; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj; have := mem_Ico.mp hj; change k - (k - j) = j; omega
      · intro l hl; have := mem_range.mp hl; change k - (k - l) = l; omega
      · intro j hj
        have := mem_Ico.mp hj
        rw [Nat.cast_sub (by omega)]; congr 1; ring
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_
      · have hj := mem_range.mp hj
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        have h4 : (j:ℝ) + P.t < k := by
          have : j + P.t < k := by omega
          exact_mod_cast this
        have : P.et * P.t ≤ 1 * P.t := mul_le_mul_of_nonneg_right (by linarith [E.N.et1, E.N.d1]) P.t0.le
        linarith
      · refine (W0 j ?_).le
        have := (mem_filter.mp hj).2
        have : (j:ℝ) ≤ k := by linarith
        exact_mod_cast this
  have h4 := E.F_le hw hkR hy k1
  have h5 := (E.W_LF hw hkR).1
  have F0 := E.Fpos hw hkR
  have h6 : P.chi * P.W m D k ≤ P.F m D k := by
    have L1 : P.L ≤ 1 / 2 := by
      have h1 := E.N.L_le
      have h3 : r * P.h ≤ r * (C * δ) := by
        have : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 E.N.d0.le
        have := P.r0
        gcongr; linarith [E.N.hle]
      linarith [E.rCd]
    have h7 := mul_le_mul_of_nonneg_right (show P.chi ≤ 1 by linarith [E.N.chi1]) (E.K.Wpos hw hkR).le
    have h8 := mul_le_mul_of_nonneg_right L1 F0.le
    linarith
  linarith

end Env
end Corner
