module

public import FixedProof.Locate.Place
public import FixedProof.Locate.Words

@[expose] public section

/-!
# Weighted designs and pools

Weights `f` on the labels of the holes `H`, `g` on the labels of the repeats `P`. For a function which does not depend on the order inside two pools
`S`, `O` of positions the weight can be averaged over the orders.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n : ℕ}

/-- the weight of a placement -/
def tw (H P : Finset (Fin n)) (f g : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := (∏ x ∈ H, f (σ x)) * ∏ x ∈ P, g (σ x)

lemma tw_nonneg {H P : Finset (Fin n)} {f g : Fin n → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (σ : Equiv.Perm (Fin n)) : 0 ≤ tw H P f g σ :=
  mul_nonneg (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hg _)

/-- no dependence on the order inside `S` and inside `O` -/
def Inv (S O : Finset (Fin n)) (Ψ : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ σ π : Equiv.Perm (Fin n), (∀ x, π x ∈ S ↔ x ∈ S) → (∀ x, π x ∈ O ↔ x ∈ O) → (∀ x, x ∉ S → x ∉ O → π x = x) → Ψ (σ * π) = Ψ σ

lemma ex_prod_mul {A B : Type*} [Fintype A] [Fintype B] (u : A → ℝ) (v : B → ℝ) : 𝔼 p : A × B, u p.1 * v p.2 = (𝔼 a, u a) * 𝔼 b, v b := by
  rw [← univ_product_univ, expect_product, expect_mul_expect]

private lemma prod_sub (S : Finset (Fin n)) (K : Finset (Fin n)) (hK : K ⊆ S) (φ : Fin n → ℝ) (π : Equiv.Perm {x // x ∈ S}) :
    ∏ x ∈ K, φ (Equiv.Perm.ofSubtype π x) = ∏ x ∈ K.subtype (· ∈ S), φ (π x) := by
  rw [← prod_subtype_of_mem (p := (· ∈ S)) (fun x => φ (Equiv.Perm.ofSubtype π x)) fun x hx => hK hx]
  exact prod_congr rfl fun x _ => by rw [Equiv.Perm.ofSubtype_apply_coe]

theorem pool_le {S O H P₁ P₂ : Finset (Fin n)} (hSO : Disjoint S O) (hH : H ⊆ O) (h1 : P₁ ⊆ S) (h2 : P₂ ⊆ O) (hd : Disjoint H P₂)
    (hS : 0 < S.card) (hO : H.card < O.card) {f g : Fin n → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {Ψ : Equiv.Perm (Fin n) → ℝ} (h0 : ∀ σ, 0 ≤ Ψ σ) (hΨ : Inv S O Ψ) :
    𝔼 σ, tw H (P₁ ∪ P₂) f g σ * Ψ σ ≤ 𝔼 σ, Ψ σ * (((∑ x ∈ S, g (σ x)) / S.card) ^ P₁.card *
      (((∑ x ∈ O, f (σ x)) / O.card) ^ H.card * ((∑ x ∈ O, g (σ x)) / (O.card - H.card)) ^ P₂.card)) := by
  let A := {x // x ∈ S}
  let B := {x // x ∈ O}
  let ex : Equiv.Perm A × Equiv.Perm B → Equiv.Perm (Fin n) := fun p => Equiv.Perm.ofSubtype p.1 * Equiv.Perm.ofSubtype p.2
  have dP : Disjoint P₁ P₂ := disjoint_of_subset_left h1 (disjoint_of_subset_right h2 hSO)
  have eS : ∀ p, ∀ x ∈ S, ex p x = Equiv.Perm.ofSubtype p.1 x := fun p x hx => by
    simp only [ex, Equiv.Perm.mul_apply]; rw [Equiv.Perm.ofSubtype_apply_of_not_mem p.2 (disjoint_left.1 hSO hx)]
  have eO : ∀ p, ∀ x ∈ O, ex p x = Equiv.Perm.ofSubtype p.2 x := fun p x hx => by
    simp only [ex, Equiv.Perm.mul_apply]
    have : Equiv.Perm.ofSubtype p.2 x ∈ O := (Equiv.Perm.ofSubtype_apply_mem_iff_mem p.2 x).2 hx
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem p.1 (disjoint_right.1 hSO this)]
  have mS : ∀ p x, ex p x ∈ S ↔ x ∈ S := fun p x => by
    by_cases hx : x ∈ S
    · rw [eS p x hx]; exact Equiv.Perm.ofSubtype_apply_mem_iff_mem p.1 x
    · refine iff_of_false (fun h => ?_) hx
      by_cases hO' : x ∈ O
      · rw [eO p x hO'] at h
        exact disjoint_left.1 hSO h ((Equiv.Perm.ofSubtype_apply_mem_iff_mem p.2 x).2 hO')
      · simp only [ex, Equiv.Perm.mul_apply] at h
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem p.2 hO', Equiv.Perm.ofSubtype_apply_of_not_mem p.1 hx] at h; exact hx h
  have mO : ∀ p x, ex p x ∈ O ↔ x ∈ O := fun p x => by
    by_cases hx : x ∈ O
    · rw [eO p x hx]; exact Equiv.Perm.ofSubtype_apply_mem_iff_mem p.2 x
    · refine iff_of_false (fun h => ?_) hx
      by_cases hS' : x ∈ S
      · exact disjoint_left.1 hSO ((mS p x).2 hS') h
      · simp only [ex, Equiv.Perm.mul_apply] at h
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem p.2 hx, Equiv.Perm.ofSubtype_apply_of_not_mem p.1 hS'] at h; exact hx h
  have mR : ∀ p x, x ∉ S → x ∉ O → ex p x = x := fun p x h h' => by
    simp only [ex, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem p.2 h', Equiv.Perm.ofSubtype_apply_of_not_mem p.1 h]
  have av : 𝔼 σ, tw H (P₁ ∪ P₂) f g σ * Ψ σ = 𝔼 σ, Ψ σ * 𝔼 p, tw H (P₁ ∪ P₂) f g (σ * ex p) := by
    have e1 : ∀ p, 𝔼 σ, tw H (P₁ ∪ P₂) f g σ * Ψ σ = 𝔼 σ, tw H (P₁ ∪ P₂) f g (σ * ex p) * Ψ σ := fun p => by
      refine (Fintype.expect_equiv (Equiv.mulRight (ex p)) _ _ fun σ => ?_).symm
      rw [Equiv.coe_mulRight, hΨ σ (ex p) (mS p) (mO p) (mR p)]
    rw [← Fintype.expect_const (ι := Equiv.Perm A × Equiv.Perm B) (𝔼 σ, tw H (P₁ ∪ P₂) f g σ * Ψ σ), expect_congr rfl fun p _ => e1 p, expect_comm]
    exact expect_congr rfl fun σ _ => by rw [← ex_mul]; exact expect_congr rfl fun _ _ => mul_comm _ _
  rw [av]
  refine ex_mono fun σ => mul_le_mul_of_nonneg_left ?_ (h0 σ)
  have sp : ∀ p, tw H (P₁ ∪ P₂) f g (σ * ex p) = (∏ x ∈ P₁.subtype (· ∈ S), g (σ (p.1 x))) *
      ((∏ x ∈ H.subtype (· ∈ O), f (σ (p.2 x))) * ∏ x ∈ P₂.subtype (· ∈ O), g (σ (p.2 x))) := fun p => by
    unfold tw
    rw [prod_union dP, ← prod_sub S P₁ h1 (fun y => g (σ y)), ← prod_sub O H hH (fun y => f (σ y)), ← prod_sub O P₂ h2 (fun y => g (σ y))]
    rw [prod_congr rfl fun x hx => by rw [Equiv.Perm.mul_apply, eO p x (hH hx)],
      prod_congr (s₁ := P₁) rfl fun x hx => by rw [Equiv.Perm.mul_apply, eS p x (h1 hx)],
      prod_congr (s₁ := P₂) rfl fun x hx => by rw [Equiv.Perm.mul_apply, eO p x (h2 hx)]]
    ring
  simp only [sp]
  rw [ex_prod_mul (fun a : Equiv.Perm A => ∏ x ∈ P₁.subtype (· ∈ S), g (σ (a x)))
    (fun b : Equiv.Perm B => (∏ x ∈ H.subtype (· ∈ O), f (σ (b x))) * ∏ x ∈ P₂.subtype (· ∈ O), g (σ (b x)))]
  have cS : ∀ (T K : Finset (Fin n)), K ⊆ T → (K.subtype (· ∈ T)).card = K.card := fun T K h => by
    rw [card_subtype, filter_true_of_mem fun x hx => h hx]
  have sS : ∀ (T : Finset (Fin n)) (φ : Fin n → ℝ), ∑ x : {x // x ∈ T}, φ x = ∑ x ∈ T, φ x := fun T φ => sum_coe_sort T φ
  have cT : ∀ T : Finset (Fin n), Fintype.card {x // x ∈ T} = T.card := fun T => Fintype.card_coe T
  have b1 := place_le (A := A) (K₁ := ∅) (K₂ := P₁.subtype (· ∈ S)) (disjoint_empty_left _) (by rw [card_empty, cT]; exact hS) (f := fun _ => 0)
    (g := fun x => g (σ x)) (fun _ => le_rfl) (fun _ => hg _)
  have b2 := place_le (A := B) (K₁ := H.subtype (· ∈ O)) (K₂ := P₂.subtype (· ∈ O))
    (by rw [disjoint_left]; intro x hx hx'; exact disjoint_left.1 hd (mem_subtype.1 hx) (mem_subtype.1 hx'))
    (by rw [cS O H hH, cT]; exact hO) (f := fun x => f (σ x)) (g := fun x => g (σ x)) (fun _ => hf _) (fun _ => hg _)
  rw [cS O H hH, cS O P₂ h2, cT, sS O fun x => f (σ x), sS O fun x => g (σ x)] at b2
  rw [cS S P₁ h1, cT, card_empty, sS S fun x => g (σ x)] at b1
  simp only [prod_empty, one_mul, pow_zero, Nat.cast_zero, sub_zero] at b1
  exact mul_le_mul b1 b2 (ex_nonneg fun _ => mul_nonneg (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hg _))
    (pow_nonneg (div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)) _)

/-- the averaged weight is at most an exponential -/
lemma pool_exp {S O : Finset (Fin n)} {h j j₂ : ℕ} (hS : 0 < S.card) (hO : 2 * h ≤ O.card) (hO' : 0 < O.card) {f g : Fin n → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (σ : Equiv.Perm (Fin n)) :
    ((∑ x ∈ S, g (σ x)) / S.card) ^ j * (((∑ x ∈ O, f (σ x)) / O.card) ^ h * ((∑ x ∈ O, g (σ x)) / (O.card - h)) ^ j₂) ≤
      Real.exp (2 * h * j₂ / O.card) * Real.exp (Last.lin (fun y => j / S.card * (g y - 1)) (S.image σ) +
        Last.lin (fun y => h / O.card * (f y - 1) + j₂ / O.card * (g y - 1)) (O.image σ)) := by
  have s0 : (0 : ℝ) < S.card := by exact_mod_cast hS
  have o0 : (0 : ℝ) < O.card := by exact_mod_cast hO'
  have ho : 2 * (h : ℝ) ≤ O.card := by exact_mod_cast hO
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have key : ∀ (T : Finset (Fin n)) (φ : Fin n → ℝ) (m : ℕ), 0 < T.card → (∀ x, 0 ≤ φ x) →
      ((∑ x ∈ T, φ (σ x)) / T.card) ^ m ≤ Real.exp (m / T.card * ∑ x ∈ T, (φ (σ x) - 1)) := fun T φ m hT hφ => by
    have t0 : (0 : ℝ) < T.card := by exact_mod_cast hT
    have : (∑ x ∈ T, φ (σ x)) / T.card ≤ Real.exp ((∑ x ∈ T, (φ (σ x) - 1)) / T.card) := by
      refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp; ring
    refine (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => hφ _) t0.le) this m).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have k1 := key S g j hS hg
  have k2 := key O f h hO' hf
  have k3 := key O g j₂ hO' hg
  have k4 : ((∑ x ∈ O, g (σ x)) / (O.card - h)) ^ j₂ ≤ Real.exp (2 * h * j₂ / O.card) * ((∑ x ∈ O, g (σ x)) / O.card) ^ j₂ := by
    have oh : (0 : ℝ) < O.card - h := by linarith
    have : (∑ x ∈ O, g (σ x)) / (O.card - h) ≤ Real.exp (2 * h / O.card) * ((∑ x ∈ O, g (σ x)) / O.card) := by
      have h1 : (O.card : ℝ) / (O.card - h) ≤ Real.exp (2 * h / O.card) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ oh]; field_simp; nlinarith
      have h2 : (0 : ℝ) ≤ (∑ x ∈ O, g (σ x)) / O.card := div_nonneg (sum_nonneg fun _ _ => hg _) o0.le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 h2)
      field_simp
    refine (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => hg _) oh.le) this j₂).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have l1 : Last.lin (fun y => j / S.card * (g y - 1)) (S.image σ) = j / S.card * ∑ x ∈ S, (g (σ x) - 1) := by
    unfold Last.lin; rw [sum_image σ.injective.injOn, mul_sum]
  have l2 : Last.lin (fun y => h / O.card * (f y - 1) + j₂ / O.card * (g y - 1)) (O.image σ) =
      h / O.card * ∑ x ∈ O, (f (σ x) - 1) + j₂ / O.card * ∑ x ∈ O, (g (σ x) - 1) := by
    unfold Last.lin; rw [sum_image σ.injective.injOn, sum_add_distrib, mul_sum, mul_sum]
  rw [l1, l2, Real.exp_add, Real.exp_add]
  have z : ∀ (T : Finset (Fin n)) (φ : Fin n → ℝ) (m : ℕ), (∀ x, 0 ≤ φ x) → 0 ≤ ((∑ x ∈ T, φ (σ x)) / T.card) ^ m := fun T φ m hφ =>
    pow_nonneg (div_nonneg (sum_nonneg fun _ _ => hφ _) (Nat.cast_nonneg _)) _
  calc _ ≤ Real.exp (j / S.card * ∑ x ∈ S, (g (σ x) - 1)) * (Real.exp (h / O.card * ∑ x ∈ O, (f (σ x) - 1)) *
        (Real.exp (2 * h * j₂ / O.card) * Real.exp (j₂ / O.card * ∑ x ∈ O, (g (σ x) - 1)))) := by
        have k5 := k4.trans (mul_le_mul_of_nonneg_left k3 (Real.exp_nonneg _))
        have oh : (0 : ℝ) < O.card - h := by linarith
        refine mul_le_mul k1 (mul_le_mul k2 k5 (pow_nonneg (div_nonneg (sum_nonneg fun _ _ => hg _) oh.le) _) (Real.exp_nonneg _))
          (mul_nonneg (z O f h hf) (pow_nonneg (div_nonneg (sum_nonneg fun _ _ => hg _) oh.le) _)) (Real.exp_nonneg _)
    _ = _ := by ring

end Locate
