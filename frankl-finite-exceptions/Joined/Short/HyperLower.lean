module

public import Joined.Window.WidthSlab

@[expose] public section

/-! A point lower bound for the number of selected labels in a slab, §28.2. -/

open Finset Window
open scoped BigOperators

namespace WindowShort

/-- Number of `k`-subsets of an `M`-set meeting a `u`-subset in `x` labels. -/
def hyperCount (M u k x : ℕ) : ℕ := u.choose x * (M - u).choose (k - x)

theorem card_powerset_inter {α : Type*} [DecidableEq α] {P I : Finset α} (hI : I ⊆ P)
    {k x : ℕ} (hx : x ≤ k) :
    ((P.powersetCard k).filter fun X => (X ∩ I).card = x).card =
      hyperCount P.card I.card k x := by
  unfold hyperCount
  rw [← card_powersetCard, ← card_sdiff_of_subset hI, ← card_powersetCard, ← card_product]
  symm
  refine card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    obtain ⟨hA, hB⟩ := mem_product.mp h
    obtain ⟨hA, hAc⟩ := mem_powersetCard.mp hA
    obtain ⟨hB, hBc⟩ := mem_powersetCard.mp hB
    have hd : Disjoint A B := disjoint_sdiff.mono hA hB
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hA.trans hI) (hB.trans sdiff_subset), ?_⟩, ?_⟩
    · dsimp only; rw [card_union_of_disjoint hd]
      dsimp only at hAc hBc; omega
    · have e : (A ∪ B) ∩ I = A := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hA,
          disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_left.mono_left hB), union_empty]
      dsimp only; rw [e]; exact hAc
  · rintro ⟨A, B⟩ h ⟨A', B'⟩ h' he
    obtain ⟨hA, hB⟩ := mem_product.mp h
    obtain ⟨hA', hB'⟩ := mem_product.mp h'
    have hA := (mem_powersetCard.mp hA).1
    have hB := (mem_powersetCard.mp hB).1
    have hA' := (mem_powersetCard.mp hA').1
    have hB' := (mem_powersetCard.mp hB').1
    dsimp only at he hA hB hA' hB'
    have key {U V : Finset α} (hU : U ⊆ I) (hV : V ⊆ P \ I) :
        (U ∪ V) ∩ I = U ∧ (U ∪ V) \ I = V := by
      have hd : Disjoint V I := disjoint_sdiff_self_left.mono_left hV
      constructor
      · rw [union_inter_distrib_right, inter_eq_left.mpr hU,
          disjoint_iff_inter_eq_empty.mp hd, union_empty]
      · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hU, empty_union,
          sdiff_eq_self_of_disjoint hd]
    exact Prod.ext ((key hA hB).1.symm.trans (he ▸ (key hA' hB').1))
      ((key hA hB).2.symm.trans (he ▸ (key hA' hB').2))
  · intro X hX
    obtain ⟨hX, hx'⟩ := mem_filter.mp hX
    obtain ⟨hXP, hXk⟩ := mem_powersetCard.mp hX
    refine ⟨(X ∩ I, X \ I), mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hx'⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff hXP subset_rfl, ?_⟩⟩, ?_⟩
    · have := card_sdiff_add_card_inter X I
      dsimp only; omega
    · dsimp only; rw [union_comm, sdiff_union_inter]

/-- The adjacent-count identity. -/
theorem hyperCount_step {M u k x : ℕ} (hx : x < k) (hxu : x < u) (hku : k ≤ M - u) :
    (hyperCount M u k (x + 1) : ℝ) * ((x + 1) * ((M : ℝ) - u - k + x + 1)) =
      hyperCount M u k x * (((u : ℝ) - x) * (k - x)) := by
  have huM : u ≤ M := by omega
  have h₁ : (u.choose (x + 1) : ℝ) * (x + 1) = u.choose x * (u - x) := by
    have := Nat.choose_succ_right_eq u x
    have h : ((u - x : ℕ) : ℝ) = u - x := Nat.cast_sub hxu.le
    rw [← h]; exact_mod_cast this
  obtain ⟨l, rfl⟩ : ∃ l, k = x + 1 + l := ⟨k - x - 1, by omega⟩
  have h₂ : ((M - u).choose (l + 1) : ℝ) * (l + 1) = (M - u).choose l * ((M : ℝ) - u - l) := by
    have := Nat.choose_succ_right_eq (M - u) l
    have h : ((M - u - l : ℕ) : ℝ) = (M : ℝ) - u - l := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub huM]
    rw [← h]; exact_mod_cast this
  unfold hyperCount
  have e₁ : x + 1 + l - (x + 1) = l := by omega
  have e₂ : x + 1 + l - x = l + 1 := by omega
  rw [e₁, e₂]
  push_cast
  have e₃ : (M : ℝ) - u - (x + 1 + l) + x + 1 = (M : ℝ) - u - l := by ring
  have e₄ : (x : ℝ) + 1 + l - x = l + 1 := by ring
  rw [e₃, e₄]
  calc
    _ = ((u.choose (x + 1) : ℝ) * (x + 1)) * ((M - u).choose l * ((M : ℝ) - u - l)) := by ring
    _ = _ := by rw [h₁, ← h₂]; ring

/-- At most the mean, the counts increase; above it they decrease. -/
theorem hyperCount_step_le {M u k x : ℕ} (hx : x < k) (hxu : x < u) (hku : k ≤ M - u)
    (hμ : (u : ℝ) * k ≤ x * M) :
    hyperCount M u k (x + 1) ≤ hyperCount M u k x := by
  have h := hyperCount_step hx hxu hku
  have hx' : (x : ℝ) + 1 ≤ k := by exact_mod_cast hx
  have hkM : (k : ℝ) + u ≤ M := by exact_mod_cast (show k + u ≤ M by omega)
  have hpos : 0 < ((x : ℝ) + 1) * ((M : ℝ) - u - k + x + 1) :=
    mul_pos (by positivity) (by have : (0 : ℝ) ≤ x := Nat.cast_nonneg x; linarith)
  have hle : ((u : ℝ) - x) * (k - x) ≤ (x + 1) * ((M : ℝ) - u - k + x + 1) := by
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    nlinarith
  have h₂ : (hyperCount M u k (x + 1) : ℝ) ≤ hyperCount M u k x := by
    refine le_of_mul_le_mul_right ?_ hpos
    rw [h]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  exact_mod_cast h₂

/-- Up to `y ≤ μ + T` the counts lose at most a factor `exp (-c)` per step. -/
theorem hyperCount_step_ge {M u k x : ℕ} {μ T c : ℝ} (hx : x < k) (hxu : x < u) (hku : k ≤ M - u)
    (hμ : (u : ℝ) * k = μ * M) (hμ₀ : 0 < μ) (hT : 0 ≤ T) (hxT : (x : ℝ) + 1 ≤ μ + T)
    (hu : 2 * T ≤ u - μ) (hk : 2 * T ≤ k - μ) (hD : μ ≤ (M : ℝ) - u - k + μ)
    (huμ : μ ≤ u - μ) (hkμ : μ ≤ k - μ) (hc : 6 * T ≤ c * μ) :
    (hyperCount M u k x : ℝ) * Real.exp (-c) ≤ hyperCount M u k (x + 1) := by
  have h := hyperCount_step hx hxu hku
  have hx₀ : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hkM : (k : ℝ) + u ≤ M := by exact_mod_cast (show k + u ≤ M by omega)
  let D := (M : ℝ) - u - k + μ
  have hD₀ : 0 < D := hμ₀.trans_le hD
  have hpos : 0 < ((x : ℝ) + 1) * ((M : ℝ) - u - k + x + 1) :=
    mul_pos (by positivity) (by linarith)
  -- the balance at the mean
  have hM : (M : ℝ) = u + k - μ + (M - u - k + μ) := by ring
  have hbal : ((u : ℝ) - μ) * (k - μ) = μ * D := by
    dsimp only [D]; nlinarith [hμ]
  have ht : 0 ≤ T / μ := by positivity
  have hte : (1 + T / μ)^2 ≤ Real.exp (2 * (T / μ)) := by
    have := Real.add_one_le_exp (T / μ)
    calc
      _ ≤ (Real.exp (T / μ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hden : ((x : ℝ) + 1) * ((M : ℝ) - u - k + x + 1) ≤ μ * D * Real.exp (2 * (T / μ)) := by
    have h₁ : (x : ℝ) + 1 ≤ μ * (1 + T / μ) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hμ₀.ne']; exact hxT
    have h₂ : (M : ℝ) - u - k + x + 1 ≤ D * (1 + T / μ) := by
      have : T ≤ D * (T / μ) := by
        calc T = μ * (T / μ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hD ht
      dsimp only [D] at this ⊢; linarith
    calc
      _ ≤ (μ * (1 + T / μ)) * (D * (1 + T / μ)) :=
        mul_le_mul h₁ h₂ (by linarith) (by positivity)
      _ = μ * D * (1 + T / μ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hte (by positivity)
  have low {v : ℝ} (hv : 2 * T ≤ v - μ) (hvμ : μ ≤ v - μ) :
      (v - μ) * Real.exp (-(2 * (T / μ))) ≤ v - x := by
    have hv₀ : 0 < v - μ := hμ₀.trans_le hvμ
    have hs : T / (v - μ) ≤ 1/2 := by rw [div_le_iff₀ hv₀]; linarith
    have hs₀ : 0 ≤ T / (v - μ) := by positivity
    -- exp (-2 s) ≤ 1 - s on [0, 1/2]
    have he : Real.exp (-(2 * (T / (v - μ)))) ≤ 1 - T / (v - μ) := by
      set s := T / (v - μ)
      have h₁ := Real.add_one_le_exp (2 * s)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ h₁
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have hmono : Real.exp (-(2 * (T / μ))) ≤ Real.exp (-(2 * (T / (v - μ)))) := by
      refine Real.exp_le_exp.mpr ?_
      have := div_le_div_of_nonneg_left hT hμ₀ hvμ
      linarith
    calc
      _ ≤ (v - μ) * (1 - T / (v - μ)) := mul_le_mul_of_nonneg_left (hmono.trans he) hv₀.le
      _ = v - μ - T := by field_simp
      _ ≤ _ := by linarith
  have hnum : μ * D * Real.exp (-(4 * (T / μ))) ≤ ((u : ℝ) - x) * (k - x) := by
    have h₁ := low hu huμ
    have h₂ := low hk hkμ
    calc
      _ = ((u - μ) * Real.exp (-(2 * (T / μ)))) * ((k - μ) * Real.exp (-(2 * (T / μ)))) := by
        rw [← hbal]
        have : Real.exp (-(4 * (T / μ))) = Real.exp (-(2 * (T / μ))) * Real.exp (-(2 * (T / μ))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      _ ≤ _ := mul_le_mul h₁ h₂ (mul_nonneg (hμ₀.le.trans hkμ) (Real.exp_pos _).le)
        ((mul_nonneg (hμ₀.le.trans huμ) (Real.exp_pos _).le).trans h₁)
  have hcμ : 6 * (T / μ) ≤ c := by rw [← mul_div_assoc, div_le_iff₀ hμ₀]; exact hc
  have hstep : Real.exp (-c) * (((x : ℝ) + 1) * ((M : ℝ) - u - k + x + 1)) ≤
      ((u : ℝ) - x) * (k - x) := by
    calc
      _ ≤ Real.exp (-(6 * (T / μ))) * (μ * D * Real.exp (2 * (T / μ))) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hden hpos.le (Real.exp_pos _).le
      _ = μ * D * Real.exp (-(4 * (T / μ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := hnum
  refine le_of_mul_le_mul_right ?_ hpos
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)

end WindowShort
