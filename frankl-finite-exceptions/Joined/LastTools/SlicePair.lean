module

public import Joined.LastTools.Moments
public import Joined.LastTools.SteinPair

@[expose] public section

/-!
# The exchange pair on the `k`-subsets of `M`

Choose `X`, `x ∈ X`, `y ∈ M \ X` uniformly, `X' = X - x + y`. For a centred `c` the pair `(c(X), c(X'))` satisfies
the hypotheses of Stein's method with `lam = |M| / (k (|M| - k))`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type*} [DecidableEq α]

/-- The triples `(X, x, y)`, `x ∈ X`, `y ∈ M \ X`. -/
def trip (M : Finset α) (k : ℕ) : Finset (Finset α × α × α) :=
  (M.powersetCard k ×ˢ M ×ˢ M).filter fun T => T.2.1 ∈ T.1 ∧ T.2.2 ∉ T.1

/-- The uniform weight of the triples. -/
noncomputable def tripW (M : Finset α) (k : ℕ) : ℝ := (M.card.choose k * (k * ((M.card : ℝ) - k)))⁻¹

/-- The regression constant. -/
noncomputable def slam (M : Finset α) (k : ℕ) : ℝ := M.card / (k * ((M.card : ℝ) - k))

/-- Half the conditional quadratic variation divided by `slam`. -/
noncomputable def sV (M : Finset α) (k : ℕ) (c : α → ℝ) (X : Finset α) : ℝ :=
  (((M.card : ℝ) - 2 * k) * ∑ x ∈ X, c x ^ 2 + k * ∑ x ∈ M, c x ^ 2 + 2 * (∑ x ∈ X, c x) ^ 2) /
    (2 * M.card)

variable {M : Finset α} {k : ℕ}

lemma mem_trip {T : Finset α × α × α} : T ∈ trip M k ↔
    (T.1 ⊆ M ∧ T.1.card = k) ∧ T.2.1 ∈ T.1 ∧ T.2.2 ∈ M ∧ T.2.2 ∉ T.1 := by
  simp only [trip, mem_filter, mem_product, mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, _, h3⟩, h4, h5⟩; exact ⟨h1, h4, h3, h5⟩
  · rintro ⟨h1, h4, h3, h5⟩; exact ⟨⟨h1, h1.1 h4, h3⟩, h4, h5⟩

lemma sum_trip (F : Finset α → α → α → ℝ) :
    ∑ T ∈ trip M k, F T.1 T.2.1 T.2.2 = ∑ X ∈ M.powersetCard k, ∑ x ∈ X, ∑ y ∈ M \ X, F X x y := by
  rw [trip, sum_filter, sum_product]
  refine sum_congr rfl fun X hX => ?_
  have hX := (mem_powersetCard.1 hX).1
  rw [sum_product, ← sum_subset hX]
  · refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset (sdiff_subset (s := M) (t := X))]
    · refine sum_congr rfl fun y hy => ?_
      rw [ite_eq_left ⟨hx, (mem_sdiff.1 hy).2⟩]
    · intro y hy hy'
      rw [ite_eq_right fun h => hy' (mem_sdiff.2 ⟨hy, h.2⟩)]
  · intro x _ hx
    exact sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1

/-- Exchanging `x` and `y`. -/
lemma sum_exch {X : Finset α} {x y : α} (hx : x ∈ X) (hy : y ∉ X) (c : α → ℝ) :
    ∑ z ∈ insert y (X.erase x), c z = ∑ z ∈ X, c z - (c x - c y) := by
  rw [sum_insert fun h => hy (mem_of_mem_erase h), ← add_sum_erase X c hx]; ring

lemma sum_trip_symm (F : Finset α → Finset α → ℝ) :
    ∑ T ∈ trip M k, F T.1 (insert T.2.2 (T.1.erase T.2.1)) =
      ∑ T ∈ trip M k, F (insert T.2.2 (T.1.erase T.2.1)) T.1 := by
  have key : ∀ T ∈ trip M k, ((insert T.2.2 (T.1.erase T.2.1), T.2.2, T.2.1) :
      Finset α × α × α) ∈ trip M k := by
    rintro ⟨X, x, y⟩ hT
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem_trip.1 hT
    simp only at h1 h2 h3 h4 h5
    have hxy : x ≠ y := by rintro rfl; exact h5 h3
    refine mem_trip.2 ⟨⟨insert_subset h4 ((erase_subset _ _).trans h1), ?_⟩, mem_insert_self _ _,
      h1 h3, ?_⟩
    · rw [card_insert_of_notMem fun h => h5 (mem_of_mem_erase h), card_erase_of_mem h3, h2]
      have := card_pos.2 ⟨x, h3⟩; omega
    · simp [hxy]
  have back : ∀ T ∈ trip M k, insert T.2.1 ((insert T.2.2 (T.1.erase T.2.1)).erase T.2.2) = T.1 := by
    rintro ⟨X, x, y⟩ hT
    obtain ⟨_, h3, _, h5⟩ := mem_trip.1 hT
    simp only at h3 h5 ⊢
    rw [erase_insert fun h => h5 (mem_of_mem_erase h), insert_erase h3]
  refine sum_nbij' (fun T => (insert T.2.2 (T.1.erase T.2.1), T.2.2, T.2.1))
    (fun T => (insert T.2.2 (T.1.erase T.2.1), T.2.2, T.2.1)) key key ?_ ?_ ?_
  · intro T hT; exact Prod.ext (back T hT) rfl
  · intro T hT; exact Prod.ext (back T hT) rfl
  · intro T hT; simp only; rw [back T hT]

/-- Means over triples of functions of `X`. -/
lemma sum_trip_fst (hk0 : 0 < k) (hk : k < M.card) (F : Finset α → ℝ) :
    ∑ T ∈ trip M k, tripW M k * F T.1 = smean M k F := by
  rw [sum_trip (fun X _ _ => tripW M k * F X), smean_eq, sum_div]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
  have h3 : ((M \ X).card : ℝ) = (M.card : ℝ) - k := by
    rw [card_sdiff_of_subset h1, h2, Nat.cast_sub hk.le]
  have h4 : (0 : ℝ) < k := by exact_mod_cast hk0
  have h5 : (0 : ℝ) < (M.card : ℝ) - k := by rw [sub_pos]; exact_mod_cast hk
  have h6 : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  simp only [sum_const, nsmul_eq_mul]
  rw [h3, h2, tripW]
  field_simp

/-- The exchange pair, for `W = c(X) / s`. -/
theorem exPair (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) (s : ℝ) :
    ExPair (trip M k) (fun _ => tripW M k) (fun T => (∑ x ∈ T.1, c x) / s)
      (fun T => (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) / s) (fun T => sV M k c T.1 / s ^ 2)
      (slam M k) := by
  have h4 : (0 : ℝ) < k := by exact_mod_cast hk0
  have h5 : (0 : ℝ) < (M.card : ℝ) - k := by rw [sub_pos]; exact_mod_cast hk
  have h6 : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have h7 : (0 : ℝ) < M.card := by linarith
  have hco : ∀ X ∈ M.powersetCard k, ((M \ X).card : ℝ) = (M.card : ℝ) - k := fun X hX => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
    rw [card_sdiff_of_subset h1, h2, Nat.cast_sub hk.le]
  have hD : ∀ T ∈ trip M k, (∑ x ∈ T.1, c x) / s - (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) / s =
      (c T.2.1 - c T.2.2) / s := fun T hT => by
    obtain ⟨_, h1, _, h2⟩ := mem_trip.1 hT
    rw [sum_exch h1 h2]; ring
  refine ⟨fun _ _ => by unfold tripW; positivity, ?_, by unfold slam; positivity, fun F => ?_,
    fun h => ?_, fun h => ?_⟩
  · have := sum_trip_fst hk0 hk (fun _ => 1)
    simpa [smean_const hk.le] using this
  · exact sum_trip_symm fun X Y => tripW M k * F ((∑ x ∈ X, c x) / s) ((∑ x ∈ Y, c x) / s)
  · rw [sum_congr rfl fun T hT => by rw [hD T hT]]
    rw [sum_trip (fun X x y => tripW M k * ((c x - c y) / s * h ((∑ x ∈ X, c x) / s))),
      sum_trip_fst hk0 hk (fun X => (∑ x ∈ X, c x) / s * h ((∑ x ∈ X, c x) / s)), smean_eq,
      sum_div, mul_sum]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
    have h8 : ∑ y ∈ M \ X, c y = -∑ x ∈ X, c x := by
      have := sum_sdiff (f := c) h1; rw [hc] at this; linarith
    have h9 : ∑ x ∈ X, ∑ y ∈ M \ X, tripW M k * ((c x - c y) / s * h ((∑ x ∈ X, c x) / s)) =
        tripW M k / s * h ((∑ x ∈ X, c x) / s) * (M.card * ∑ x ∈ X, c x) := by
      have : ∑ x ∈ X, ∑ y ∈ M \ X, (c x - c y) = M.card * ∑ x ∈ X, c x := by
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, h8, hco X hX, h2, ← mul_sum]
        ring
      rw [← this, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [h9, tripW, slam]
    field_simp
  · rw [sum_congr rfl fun T hT => by rw [hD T hT]]
    rw [sum_trip (fun X x y => tripW M k * (((c x - c y) / s) ^ 2 * h ((∑ x ∈ X, c x) / s))),
      sum_trip_fst hk0 hk (fun X => sV M k c X / s ^ 2 * h ((∑ x ∈ X, c x) / s)), smean_eq,
      sum_div, mul_sum]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
    have h8 : ∑ y ∈ M \ X, c y = -∑ x ∈ X, c x := by
      have := sum_sdiff (f := c) h1; rw [hc] at this; linarith
    have h8' : ∑ y ∈ M \ X, c y ^ 2 = ∑ x ∈ M, c x ^ 2 - ∑ x ∈ X, c x ^ 2 := by
      have := sum_sdiff (f := fun x => c x ^ 2) h1; linarith
    have h9 : ∑ x ∈ X, ∑ y ∈ M \ X, tripW M k * (((c x - c y) / s) ^ 2 * h ((∑ x ∈ X, c x) / s)) =
        tripW M k / s ^ 2 * h ((∑ x ∈ X, c x) / s) * (2 * M.card * sV M k c X) := by
      have : ∑ x ∈ X, ∑ y ∈ M \ X, (c x - c y) ^ 2 = 2 * M.card * sV M k c X := by
        have e : ∀ x y, (c x - c y) ^ 2 = c x ^ 2 - 2 * c x * c y + c y ^ 2 := fun x y => by ring
        simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, h8, h8',
          hco X hX, h2, ← sum_mul]
        rw [sV]
        field_simp
        ring
      rw [← this, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [div_pow]; ring
    rw [h9, tripW, slam]
    field_simp

/-- The variance factor `k (|M| - k) / (|M| (|M| - 1))`. -/
noncomputable def vfac (M : Finset α) (k : ℕ) : ℝ :=
  (k : ℝ) * (M.card - k) / (M.card * (M.card - 1))

lemma vfac_pos (hk0 : 0 < k) (hk : k < M.card) : 0 < vfac M k := by
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  unfold vfac
  have : (0 : ℝ) < (M.card : ℝ) - k := by linarith
  have : (0 : ℝ) < (M.card : ℝ) - 1 := by linarith
  have : (0 : ℝ) < M.card := by linarith
  positivity

lemma vfac_le (hk0 : 0 < k) (hk : k < M.card) : vfac M k ≤ 1 / 2 := by
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (M.card : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < M.card := by linarith
  unfold vfac
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ((M.card : ℝ) - 2 * k), mul_nonneg h2.le (by linarith : (0:ℝ) ≤ M.card - 2)]

lemma smean_sq' (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => (∑ x ∈ X, c x) ^ 2) = vfac M k * ∑ x ∈ M, c x ^ 2 := by simpa only [sq, vfac] using smean_mul hk hc c

/-- Fourth moment, from the exchange pair. -/
theorem smean_pow_four (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => (∑ x ∈ X, c x) ^ 4) ≤ 6 * vfac M k * (∑ x ∈ M, c x ^ 2) ^ 2 := by
  set N2 : ℝ := ∑ x ∈ M, c x ^ 2 with hN2
  have hN0 : 0 ≤ N2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  have hvar := smean_sq' hk.le hc
  rw [← hN2] at hvar
  have hA : ∀ X ⊆ M, ∑ x ∈ X, c x ^ 2 ≤ N2 := fun X hX =>
    sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => sq_nonneg _
  have hA0 : ∀ X : Finset α, 0 ≤ ∑ x ∈ X, c x ^ 2 := fun X => sum_nonneg fun _ _ => sq_nonneg _
  by_cases hM : M.card ≤ 6
  · -- few labels: `c(X)² ≤ k ‖c‖²`
    have hM' : (M.card : ℝ) ≤ 6 := by exact_mod_cast hM
    calc _ ≤ smean M k (fun X => (6 * N2) * (∑ x ∈ X, c x) ^ 2) := by
          refine smean_mono fun X hX hXk => ?_
          have h1 := sq_sum_le_card_mul_sum_sq (s := X) (f := c)
          rw [hXk] at h1
          have h2 := hA X hX
          have h3 := hA0 X
          have : (∑ x ∈ X, c x) ^ 2 ≤ 6 * N2 := by nlinarith
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (∑ x ∈ X, c x))
          linarith [this, (by ring : (∑ x ∈ X, c x) ^ 2 * (∑ x ∈ X, c x) ^ 2 = (∑ x ∈ X, c x) ^ 4)]
      _ = _ := by rw [smean_mul_left, hvar]; ring
  · push Not at hM
    have hM' : (7 : ℝ) ≤ M.card := by exact_mod_cast hM
    have hp := exPair hk0 hk hc 1
    have h1 := hp.stein_id fun w => w ^ 3
    have h2 := hp.quad fun w => w ^ 2
    have h3 := hp.symm fun a b => (a - b) ^ 2 * b ^ 2
    have hl := hp.lam_pos
    have hw := hp.nonneg
    simp only [div_one, one_pow] at h1 h2 h3
    -- `(a-b)(a³-b³) ≤ (3/2) (a-b)² (a²+b²)`
    have key : ∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x -
          ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) * ((∑ x ∈ T.1, c x) ^ 3 -
          (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 3)) ≤
        3 / 2 * (∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x -
          ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2 * (∑ x ∈ T.1, c x) ^ 2) +
        ∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x -
          ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2 *
            (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2)) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun T hT => ?_
      set a := ∑ x ∈ T.1, c x
      set b := ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x
      have : (a - b) * (a ^ 3 - b ^ 3) ≤ 3 / 2 * ((a - b) ^ 2 * a ^ 2 + (a - b) ^ 2 * b ^ 2) := by
        have : 3 / 2 * ((a - b) ^ 2 * a ^ 2 + (a - b) ^ 2 * b ^ 2) - (a - b) * (a ^ 3 - b ^ 3) =
            1 / 2 * ((a - b) * (a - b)) ^ 2 := by ring
        nlinarith [sq_nonneg ((a - b) * (a - b))]
      have := mul_le_mul_of_nonneg_left this (hw T hT)
      linarith
    have h3' : ∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x -
          ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2 *
            (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2) =
        ∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x -
          ∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) ^ 2 * (∑ x ∈ T.1, c x) ^ 2) := by
      rw [h3]; exact sum_congr rfl fun T _ => by ring
    rw [h3', h1, h2] at key
    rw [sum_trip_fst hk0 hk (fun X => (∑ x ∈ X, c x) * (∑ x ∈ X, c x) ^ 3),
      sum_trip_fst hk0 hk (fun X => sV M k c X * (∑ x ∈ X, c x) ^ 2)] at key
    have e4 : smean M k (fun X => (∑ x ∈ X, c x) * (∑ x ∈ X, c x) ^ 3) =
        smean M k (fun X => (∑ x ∈ X, c x) ^ 4) := smean_congr fun X _ _ => by ring
    rw [e4] at key
    have key2 : smean M k (fun X => (∑ x ∈ X, c x) ^ 4) ≤
        3 * smean M k (fun X => sV M k c X * (∑ x ∈ X, c x) ^ 2) := by nlinarith
    have h6 : smean M k (fun X => sV M k c X * (∑ x ∈ X, c x) ^ 2) ≤
        N2 * (vfac M k * N2) + 1 / M.card * smean M k (fun X => (∑ x ∈ X, c x) ^ 4) := by
      rw [← hvar, ← smean_mul_left, ← smean_mul_left, ← smean_add]
      refine smean_mono fun X hX _ => ?_
      have hM0 : (0 : ℝ) < M.card := by linarith
      have h7 : sV M k c X ≤ N2 + 1 / M.card * (∑ x ∈ X, c x) ^ 2 := by
        rw [sV, div_le_iff₀ (by positivity)]
        have h8 := hA X hX
        have h9 := hA0 X
        have : (N2 + 1 / M.card * (∑ x ∈ X, c x) ^ 2) * (2 * M.card) =
            2 * M.card * N2 + 2 * (∑ x ∈ X, c x) ^ 2 := by field_simp
        rw [this, ← hN2]
        nlinarith [mul_nonneg h9 (by linarith : (0 : ℝ) ≤ k),
          mul_le_mul_of_nonneg_left h8 hM0.le, mul_nonneg hN0 (by linarith : (0:ℝ) ≤ M.card - k)]
      have := mul_le_mul_of_nonneg_right h7 (sq_nonneg (∑ x ∈ X, c x))
      linarith [this, (by ring : (N2 + 1 / M.card * (∑ x ∈ X, c x) ^ 2) * (∑ x ∈ X, c x) ^ 2 =
        N2 * (∑ x ∈ X, c x) ^ 2 + 1 / M.card * (∑ x ∈ X, c x) ^ 4)]
    have h7 : 0 ≤ smean M k (fun X => (∑ x ∈ X, c x) ^ 4) :=
      smean_nonneg fun X _ _ => by positivity
    have h8 : (1 : ℝ) / M.card ≤ 1 / 6 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have := mul_le_mul_of_nonneg_right h8 h7
    nlinarith

end LastTools
