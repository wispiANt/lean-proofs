module

public import Joined.Long.MovedScore

@[expose] public section

/-! §33.6. From rounded coefficients to a new pure width.

The cross inequality of 20.1 leaves only one slab: a coefficient above one half
inside and one below minus one half outside would differ by more than one. -/

open Finset Window

namespace WindowLong

/-- The signed coefficient of §33.4: c inside the prefix and -c outside. -/
noncomputable def signedCoeff {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x.val < m then c x else -c x

/-- The squared distance to the indicator of the coefficients above one half. -/
noncomputable def roundingError {n : ℕ} (m : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ x, (signedCoeff m c x - if 1 / 2 < signedCoeff m c x then 1 else 0)^2

theorem card_fin_Ico {n p q : ℕ} (hq : q ≤ n) :
    ((univ : Finset (Fin n)).filter fun x => p ≤ x.val ∧ x.val < q).card = q - p := by
  rw [← Nat.card_Ico p q, ← card_map Fin.valEmbedding]
  congr 1
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨x, h, rfl⟩; exact h
  · intro h; exact ⟨⟨v, by omega⟩, h, rfl⟩

private theorem large_card_le {n : ℕ} (c : Fin n → ℝ) (A : Finset (Fin n))
    (hA : ∀ x ∈ A, 1 / 4 ≤ (c x)^2) : (A.card : ℝ) ≤ 4 * ∑ x, (c x)^2 := by
  have h : (A.card : ℝ) * (1/4) ≤ ∑ x ∈ A, (c x)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hA
  have h' : ∑ x ∈ A, (c x)^2 ≤ ∑ x, (c x)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  linarith only [h, h']

private theorem combine {n : ℕ} (f g : Fin n → ℝ) (B : Finset (Fin n))
    (hg : ∀ x, (g x)^2 ≤ if x ∈ B then 1 else 0) :
    ∑ x, (f x + g x)^2 ≤ 2 * (∑ x, (f x)^2) + 2 * B.card := by
  have hB : (B.card : ℝ) = ∑ x, if x ∈ B then (1 : ℝ) else 0 := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [hB, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have := hg x
  nlinarith only [this, sq_nonneg (f x - g x)]

theorem slab_width_of_rounding (a : Parameters) (K : ℕ) (c : Fin a.n → ℝ)
    (hr : 0 < a.r) (hm : width a K < a.n)
    (hmono : ∀ x y : Fin a.n, x ≤ y → (x.val < width a K ↔ y.val < width a K) → c x ≤ c y)
    (hcross : ∀ x y : Fin a.n, x.val < width a K → width a K ≤ y.val → c x - c y ≤ 1)
    (hOut : ∑ x ∈ univ \ initialSegment a.n (width a K), c x = 0)
    (hSize : 4 * ∑ x, (c x)^2 ≤ a.r * K) :
    ∃ K' : ℕ, width a K' < a.n ∧
      |(K' : ℝ) - K| * a.r ≤ 4 * ∑ x, (c x)^2 ∧
      ∑ x, (c x - slabSign (width a K) (width a K') x)^2 ≤
        2 * roundingError (width a K) c + 2 * a.r := by
  classical
  set m := width a K with hmdef
  let A := (univ : Finset (Fin a.n)).filter fun x => x.val < m ∧ 1/2 < c x
  let B := (univ : Finset (Fin a.n)).filter fun x => m ≤ x.val ∧ 1/2 < -c x
  have hrr : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hAcard : (A.card : ℝ) ≤ 4 * ∑ x, (c x)^2 := large_card_le c A fun x hx => by
    have := (mem_filter.mp hx).2.2
    nlinarith only [this]
  have hBcard : (B.card : ℝ) ≤ 4 * ∑ x, (c x)^2 := large_card_le c B fun x hx => by
    have := (mem_filter.mp hx).2.2
    nlinarith only [this]
  have hAiff (x : Fin a.n) (hx : x.val < m) : 1/2 < c x ↔ m - A.card ≤ x.val := by
    constructor
    · intro h
      have hs : ((univ : Finset (Fin a.n)).filter fun y => x.val ≤ y.val ∧ y.val < m) ⊆ A := by
        intro y hy
        obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_univ _, h₂, h.trans_le (hmono x y h₁ (by simp [hx, h₂]))⟩
      have := card_le_card hs
      rw [card_fin_Ico hm.le] at this
      omega
    · intro h
      by_contra hn
      have hs : A ⊆ (univ : Finset (Fin a.n)).filter fun y => x.val + 1 ≤ y.val ∧ y.val < m := by
        intro y hy
        obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_univ _, ?_, h₁⟩
        by_contra hyx
        exact hn (h₂.trans_le (hmono y x (Fin.le_def.mpr (by omega)) (by simp [hx, h₁])))
      have := card_le_card hs
      rw [card_fin_Ico hm.le] at this
      omega
  have hBiff (x : Fin a.n) (hx : m ≤ x.val) : 1/2 < -c x ↔ x.val < m + B.card := by
    constructor
    · intro h
      have hs : ((univ : Finset (Fin a.n)).filter fun y => m ≤ y.val ∧ y.val < x.val + 1) ⊆ B := by
        intro y hy
        obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hy
        have := hmono y x (Fin.le_def.mpr (by omega)) (by constructor <;> intro <;> omega)
        exact mem_filter.mpr ⟨mem_univ _, h₁, by linarith only [h, this]⟩
      have := card_le_card hs
      rw [card_fin_Ico (by omega)] at this
      omega
    · intro h
      by_contra hn
      have hs : B ⊆ (univ : Finset (Fin a.n)).filter fun y => m ≤ y.val ∧ y.val < x.val := by
        intro y hy
        obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_univ _, h₁, ?_⟩
        by_contra hyx
        have := hmono x y (Fin.le_def.mpr (by omega)) (by constructor <;> intro <;> omega)
        exact hn (by linarith only [h₂, this])
      have := card_le_card hs
      rw [card_fin_Ico (by omega)] at this
      omega
  -- the rounding error in unsigned form
  let f (x : Fin a.n) : ℝ := c x - (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0)
  have hf : ∑ x, (f x)^2 = roundingError m c := by
    unfold roundingError signedCoeff
    apply sum_congr rfl
    intro x _
    by_cases hx : x.val < m
    · have hb : x ∉ B := fun h => absurd (mem_filter.mp h).2.1 (by omega)
      by_cases h : 1/2 < c x
      · have ha : x ∈ A := mem_filter.mpr ⟨mem_univ _, hx, h⟩
        simp only [f, ite_eq_left ha, ite_eq_right hb, ite_eq_left hx, ite_eq_left h]; ring
      · have ha : x ∉ A := fun h' => h (mem_filter.mp h').2.2
        simp only [f, ite_eq_right ha, ite_eq_right hb, ite_eq_left hx, ite_eq_right h]; ring
    · have ha : x ∉ A := fun h => hx (mem_filter.mp h).2.1
      by_cases h : 1/2 < -c x
      · have hb : x ∈ B := mem_filter.mpr ⟨mem_univ _, by omega, h⟩
        simp only [f, ite_eq_right ha, ite_eq_left hb, ite_eq_right hx, ite_eq_left h]; ring
      · have hb : x ∉ B := fun h' => h (mem_filter.mp h').2.2
        simp only [f, ite_eq_right ha, ite_eq_right hb, ite_eq_right hx, ite_eq_right h]; ring
  have hWidth (J : ℕ) : width a J = a.t + a.r * J := rfl
  by_cases hB : B = ∅
  · -- the slab is inside
    let k := A.card / a.r
    have hk : a.r * k ≤ A.card := Nat.mul_div_le _ _
    have hk' : A.card < a.r * k + a.r := by
      have := Nat.lt_mul_div_succ A.card hr
      rw [Nat.mul_add, mul_one] at this
      exact this
    have hkr : (a.r : ℝ) * k ≤ A.card := by exact_mod_cast hk
    have hkK : k ≤ K := by
      have : (a.r : ℝ) * k ≤ a.r * K := hkr.trans (hAcard.trans hSize)
      exact_mod_cast le_of_mul_le_mul_left this hrr
    have hAm : A.card ≤ m := by
      have hs : A ⊆ (univ : Finset (Fin a.n)).filter fun y => 0 ≤ y.val ∧ y.val < m := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, (mem_filter.mp hy).2.1⟩
      have := card_le_card hs
      rwa [card_fin_Ico hm.le, Nat.sub_zero] at this
    have hm' : width a (K - k) = m - a.r * k := by
      rw [hmdef, hWidth, hWidth, Nat.mul_sub]
      have := Nat.mul_le_mul_left a.r hkK
      omega
    refine ⟨K - k, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hkK, show (K : ℝ) - k - K = -k by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
      exact hkr.trans hAcard
    · let g (x : Fin a.n) : ℝ := (if x ∈ A then 1 else 0) - slabSign m (width a (K - k)) x
      have hc := combine f g ((univ : Finset (Fin a.n)).filter
        fun x => m - A.card ≤ x.val ∧ x.val < m - a.r * k) (by
          intro x
          have hs : slabSign m (width a (K - k)) x =
              if m - a.r * k ≤ x.val ∧ x.val < m then 1 else 0 := by
            unfold slabSign
            rw [hm']
            split_ifs <;> first | (exfalso; omega) | norm_num
          have hxA : x ∈ A ↔ m - A.card ≤ x.val ∧ x.val < m := by
            constructor
            · intro h
              obtain ⟨-, h₁, h₂⟩ := mem_filter.mp h
              exact ⟨(hAiff x h₁).mp h₂, h₁⟩
            · rintro ⟨h₁, h₂⟩
              exact mem_filter.mpr ⟨mem_univ _, h₂, (hAiff x h₂).mpr h₁⟩
          simp only [g, hs, hxA, mem_filter, mem_univ, true_and]
          split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [hf, card_fin_Ico (by omega)] at hc
      have hx (x : Fin a.n) : c x - slabSign m (width a (K - k)) x = f x + g x := by
        simp only [f, g, hB, notMem_empty, ite_false]; ring
      simp only [hx]
      refine hc.trans ?_
      have : ((m - a.r * k - (m - A.card) : ℕ) : ℝ) ≤ a.r := by exact_mod_cast (by omega)
      linarith only [this]
  · -- the slab is outside
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hB
    have hA : A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx
      obtain ⟨-, h₃, h₄⟩ := mem_filter.mp hy
      linarith only [hcross x y h₁ h₃, h₂, h₄]
    let k := B.card / a.r
    have hk : a.r * k ≤ B.card := Nat.mul_div_le _ _
    have hk' : B.card < a.r * k + a.r := by
      have := Nat.lt_mul_div_succ B.card hr
      rw [Nat.mul_add, mul_one] at this
      exact this
    have hkr : (a.r : ℝ) * k ≤ B.card := by exact_mod_cast hk
    have hBm : m + B.card < a.n := by
      by_contra hn
      have hneg : ∑ x ∈ univ \ initialSegment a.n m, c x < 0 := by
        have hx (x : Fin a.n) (hx : x ∈ univ \ initialSegment a.n m) : c x < 0 := by
          have hx' : m ≤ x.val := by
            have := (mem_sdiff.mp hx).2
            rw [mem_initialSegment] at this
            omega
          have := (hBiff x hx').mpr (by have := x.isLt; omega)
          linarith only [this]
        exact sum_neg hx ⟨⟨m, hm⟩, mem_sdiff.mpr ⟨mem_univ _, by simp [mem_initialSegment]⟩⟩
      linarith only [hneg, hOut]
    have hm' : width a (K + k) = m + a.r * k := by
      rw [hmdef, hWidth, hWidth, Nat.mul_add]
      omega
    refine ⟨K + k, by omega, ?_, ?_⟩
    · rw [Nat.cast_add, show (K : ℝ) + k - K = k by ring,
        abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
      exact hkr.trans hBcard
    · let g (x : Fin a.n) : ℝ := -(if x ∈ B then 1 else 0) - slabSign m (width a (K + k)) x
      have hc := combine f g ((univ : Finset (Fin a.n)).filter
        fun x => m + a.r * k ≤ x.val ∧ x.val < m + B.card) (by
          intro x
          have hs : slabSign m (width a (K + k)) x =
              if m ≤ x.val ∧ x.val < m + a.r * k then -1 else 0 := by
            unfold slabSign
            rw [hm']
            split_ifs <;> first | (exfalso; omega) | norm_num
          have hxB : x ∈ B ↔ m ≤ x.val ∧ x.val < m + B.card := by
            constructor
            · intro h
              obtain ⟨-, h₁, h₂⟩ := mem_filter.mp h
              exact ⟨h₁, (hBiff x h₁).mp h₂⟩
            · rintro ⟨h₁, h₂⟩
              exact mem_filter.mpr ⟨mem_univ _, h₁, (hBiff x h₁).mpr h₂⟩
          simp only [g, hs, hxB, mem_filter, mem_univ, true_and]
          split_ifs <;> first | (exfalso; omega) | norm_num)
      rw [hf, card_fin_Ico (by omega)] at hc
      have hx (x : Fin a.n) : c x - slabSign m (width a (K + k)) x = f x + g x := by
        simp only [f, g, hA, notMem_empty, ite_false]; ring
      simp only [hx]
      refine hc.trans ?_
      have : ((m + B.card - (m + a.r * k) : ℕ) : ℝ) ≤ a.r := by exact_mod_cast (by omega)
      linarith only [this]

end WindowLong
