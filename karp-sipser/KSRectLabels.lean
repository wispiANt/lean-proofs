module

public import KSRectMass

@[expose] public section

/-! Summation over labels of candidate Hall witnesses and their orders.
The prefactor is retained down to order 1/n. -/
namespace KSRect
open Finset KSAttachment
noncomputable section

private theorem central (k : ℕ) :
    ((2*k).factorial : ℝ) ≤ 2^(2*k) * k.factorial * k.factorial := by
  have h := Nat.mul_le_mul_right k.factorial
    (Nat.mul_le_mul_right k.factorial (Nat.choose_le_two_pow (k+k) k))
  rw [Nat.add_choose_mul_factorial_mul_factorial, ← two_mul] at h
  exact_mod_cast h

theorem label_front {c : ℝ} {n k a : ℕ} (hn : 0 < n)
    (size : a + 1 = k) :
    (n.choose k : ℝ) * n.choose a * front (c/n) k a ≤
      2 / n * (k^3 * (c^2)^k) := by
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have pk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have pa : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have pc : 0 ≤ (c/n)^(2*k) := by rw [pow_mul]; positivity
  have cp : 0 ≤ (c : ℝ)^(2*k) := by rw [pow_mul]; positivity
  have hk : (n.choose k : ℝ) ≤ (n : ℝ)^k / k.factorial := Nat.choose_le_pow_div _ _
  have ha : (n.choose a : ℝ) ≤ (n : ℝ)^a / a.factorial := Nat.choose_le_pow_div _ _
  have hh : 2*k = k+a+1 := by omega
  have powid : (n : ℝ)^(2*k) = n^k * (n:ℝ)^a * n := by
    rw [hh,pow_succ,pow_add]
  have tw : (2:ℝ)^(2*k) = 2^(k+a)*2 := by rw [hh,pow_succ]
  have f : (k.factorial : ℝ) = k * (a.factorial : ℝ) := by
    rw [← size,Nat.factorial_succ,Nat.cast_mul]
  unfold front
  refine (mul_le_mul (mul_le_mul hk ha (by positivity) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (central k) (show (0:ℝ) ≤ k^2 by positivity)) pc)
        (by positivity)) (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  rw [div_pow, powid, tw, ← pow_mul]
  field_simp
  rw [f]
  ring

def moment (ρ : ℝ) := ∑' k : ℕ, (k : ℝ)^3 * ρ^k

theorem moment_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (s : Finset ℕ) :
    ∑ k ∈ s, (k : ℝ)^3 * ρ^k ≤ moment ρ :=
  (summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg h0])).sum_le_tsum s
      (fun _ _ => by positivity)

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {c C d : ℝ} {n M : ℕ}

/-- A fixed multiplicative slack in the exponent combines with the label
count via the single geometric ratio c² exp(d). -/
theorem label_cost {k a : ℕ} (hn : 0 < n) (size : a + 1 = k) (c C d : ℝ) :
    (n.choose k : ℝ) * n.choose a *
      (front (c/n) k a * Real.exp (C + k*d)) ≤
    (2 / n * Real.exp C) * (k^3 * (c^2 * Real.exp d)^k) := by
  have z := mul_le_mul_of_nonneg_right (label_front (c := c) hn size)
    (Real.exp_pos (C + k*d)).le
  rw [← mul_assoc]
  refine z.trans (le_of_eq ?_)
  rw [Real.exp_add,Real.exp_natCast_mul,mul_pow (c^2)]
  ring

/-- Uniform union bound over all labels and all orders k ≤ M. The fixed
estimate is allowed to hold for the event after intersecting with good
global conditions, as long as the upper bound is unconditional. -/
theorem label_union
    (hn : 0 < n) (hl : Fintype.card L = n) (hr : Fintype.card R = n)
    (hc : 0 ≤ c) (hcn : c ≤ n) (rate : c^2 * Real.exp d < 1)
    (bad : Finset (L × R) → Prop)
    (P : Finset L → Finset R → Finset (L × R) → Prop)
    (occurs : ∀ z, bad z → ∃ S A, A.card + 1 = S.card ∧ S.card ≤ M ∧ P S A z)
    (fixed : ∀ S A, A.card + 1 = S.card → S.card ≤ M →
        mass (c/n) (P S A) ≤ front (c/n) S.card A.card * Real.exp (C + S.card*d)) :
    mass (c/n) bad ≤ (2 / n * Real.exp C) * moment (c^2 * Real.exp d) := by
  classical
  let Q := fun (k : ℕ) (z : Finset (L × R)) =>
    ∃ S A, (#S = k ∧ #A + 1 = k) ∧ P S A z
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_nonneg hc pn.le
  have hq := (div_le_one pn).mpr hcn
  refine (union_bound hp hq (Icc 1 M) Q ?_).trans ?_
  · intro z hz
    obtain ⟨S,A,size,small,h⟩ := occurs z hz
    exact ⟨#S,mem_Icc.mpr ⟨by omega,small⟩,S,A,⟨rfl,size⟩,h⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (moment_bound (by positivity) rate (Icc 1 M)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨kpos,kmax⟩ := mem_Icc.mp hk
  let a := k-1
  have size : a+1 = k := by unfold a; omega
  let B := (univ : Finset L).powersetCard k ×ˢ (univ : Finset R).powersetCard a
  refine (union_bound hp hq B (fun x => P x.1 x.2) ?_).trans ?_
  · rintro z ⟨S,A,⟨hs,ha⟩,h⟩
    exact ⟨(S,A),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S,hs⟩,
      mem_powersetCard.mpr ⟨subset_univ A,by change #A = a; omega⟩⟩,h⟩
  refine le_trans ?_ (label_cost hn size c C d)
  have count : B.card = n.choose k * n.choose a := by
    unfold B
    rw [card_product,card_powersetCard,card_powersetCard,card_univ,card_univ,hl,hr]
  rw [← Nat.cast_mul,← count,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨S,A⟩ hx
  obtain ⟨hs,ha⟩ := mem_product.mp hx
  have es : #S = k := (mem_powersetCard.mp hs).2
  have ea : #A = a := (mem_powersetCard.mp ha).2
  simpa only [es,ea] using fixed S A (by omega) (by omega)

#print axioms label_union
end
end KSRect
