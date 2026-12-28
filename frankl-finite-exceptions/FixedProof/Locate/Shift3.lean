module

public import FixedProof.Locate.Shift2
public import FixedProof.Locate.Uniform

@[expose] public section

/-!
# Second moments of the shifts and of the labels outside the packets in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ} [NeZero r]

lemma hol_np (L : Layout r n d h g) : L.hol ⊆ np L := fun x hx => (mem_np L x).2 fun z e => L.pk_hol z (e ▸ hx)
lemma rep_np (L : Layout r n d h g) : L.rep ⊆ np L := fun x hx => (mem_np L x).2 fun z e => L.pk_rep z (e ▸ hx)

/-- the few other positions outside the packets -/
def rest (L : Layout r n d h g) : Finset (Fin n) := np L \ (L.hol ∪ L.rep)

lemma rest_card (L : Layout r n d h g) : (rest L).card < r := by
  have h1 := (card_np L).2
  have h2 : (L.hol ∪ L.rep).card = h + g := by rw [card_union_of_disjoint L.hol_rep, L.hol_card, L.rep_card]
  have h3 := card_sdiff_add_card_eq_card (union_subset (hol_np L) (rep_np L))
  unfold rest; omega

lemma np_split (L : Layout r n d h g) (φ : Fin n → ℝ) : ∑ x ∈ np L, φ x = ∑ x ∈ L.hol, φ x + ∑ x ∈ L.rep, φ x + ∑ x ∈ rest L, φ x := by
  rw [← sum_union L.hol_rep, rest, add_comm, sum_sdiff (union_subset (hol_np L) (rep_np L))]

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

lemma tw_mean_le (W : Wt n h g f w A z) {b γ : ℝ} (B : Sm A z b γ) {H P : Finset (Fin n)} (hHP : Disjoint H P) (cH : H.card = h) (cP : P.card = g) :
    𝔼 σ, tw H P f w σ ≤ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have h2 : 2 * h ≤ n := by
    have := W.hh; rw [← B.bb, div_le_iff₀ n0] at this
    have : 2 * (h : ℝ) ≤ n := by nlinarith [B.b1]
    exact_mod_cast this
  have := W.tw_exp hHP cH cP h2 (φ := fun _ => 1) (ψ := fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
  simp only [prod_const_one, mul_one, sub_self, mul_zero, sum_const_zero, zero_add] at this
  refine this.trans ?_
  have : 2 * (h : ℝ) * g / n ≤ 1 / 2 := by
    have := W.hg; rw [← B.bb] at this
    have : 2 * (h : ℝ) * g / n = 2 * ((h : ℝ) * g / n) := by ring
    nlinarith [B.b1]
  calc Real.exp (2 * h * g / n) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 this
    _ ≤ 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]

theorem shift_moments (W : Wt n h g f w A z) (L : Layout r n d h g) {c : Fin n → ℝ} {γ b : ℝ} (hc : Dir c γ) (B : Sm A z b γ) (i : Fin r) :
    𝔼 σ, tw L.hol L.rep f w σ * shiftR L c i σ ^ 2 ≤ (1092 + 8 * r ^ 2) * b ^ 2 ∧
    𝔼 σ, tw L.hol L.rep f w σ * npSq L c σ ≤ (42 + 4 * r) * b ^ 2 := by
  have M := W.tw_moments L.hol_rep L.hol_card L.rep_card hc.sum hc.norm.le hc.le B
  have tm := W.tw_mean_le B L.hol_rep L.hol_card L.rep_card
  have tw0 := tw_nonneg (H := L.hol) (P := L.rep) W.f0 W.w0
  have γ0 : 0 ≤ γ := (abs_nonneg _).trans (hc.le ⟨0, by have := W.n0; omega⟩)
  have γb : γ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ γ0 B.γb 2
  have rc := rest_card L
  have rc' : ((rest L).card : ℝ) ≤ r := by exact_mod_cast rc.le
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have csq : ∀ x, c x ^ 2 ≤ γ ^ 2 := fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc.le x) 2
  constructor
  · have P := W.tw_part L.hol_rep L.rep_card (K := L.rep ∩ L.S i) inter_subset_left c
    have dec : ∀ σ, shiftR L c i σ = -(1 / r) * ∑ x ∈ L.hol, c (σ x) - (1 / r) * ∑ x ∈ L.rep, c (σ x) + ∑ x ∈ L.rep ∩ L.S i, c (σ x) +
        ∑ x ∈ rest L, coef L i x * c (σ x) := fun σ => by
      rw [shiftR_coef L hc.sum, np_split]
      have e1 : ∑ x ∈ L.hol, coef L i x * c (σ x) = -(1 / r) * ∑ x ∈ L.hol, c (σ x) := by
        rw [mul_sum]; exact sum_congr rfl fun x hx => by unfold coef; rw [if_neg (L.hol_S i x hx)]; ring
      have e2 : ∑ x ∈ L.rep, coef L i x * c (σ x) = ∑ x ∈ L.rep ∩ L.S i, c (σ x) - (1 / r) * ∑ x ∈ L.rep, c (σ x) := by
        unfold coef
        simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
        rw [sum_ite_mem, ← mul_sum]
      rw [e1, e2]; ring
    have r1 : (1 / (r : ℝ)) ^ 2 ≤ 1 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
      rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
    have pt : ∀ σ, tw L.hol L.rep f w σ * shiftR L c i σ ^ 2 ≤ 4 * (tw L.hol L.rep f w σ * (∑ x ∈ L.hol, c (σ x)) ^ 2) +
        4 * (tw L.hol L.rep f w σ * (∑ x ∈ L.rep, c (σ x)) ^ 2) + 4 * (tw L.hol L.rep f w σ * (∑ x ∈ L.rep ∩ L.S i, c (σ x)) ^ 2) +
        4 * (r ^ 2 * b ^ 2) * tw L.hol L.rep f w σ := fun σ => by
      rw [dec]
      obtain ⟨a₁, ha₁⟩ : ∃ a, a = ∑ x ∈ L.hol, c (σ x) := ⟨_, rfl⟩
      obtain ⟨a₂, ha₂⟩ : ∃ a, a = ∑ x ∈ L.rep, c (σ x) := ⟨_, rfl⟩
      obtain ⟨a₃, ha₃⟩ : ∃ a, a = ∑ x ∈ L.rep ∩ L.S i, c (σ x) := ⟨_, rfl⟩
      obtain ⟨a₄, ha₄⟩ : ∃ a, a = ∑ x ∈ rest L, coef L i x * c (σ x) := ⟨_, rfl⟩
      rw [← ha₁, ← ha₂, ← ha₃, ← ha₄]
      have q4 : a₄ ^ 2 ≤ r ^ 2 * b ^ 2 := by
        rw [ha₄]
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        have : ∑ x ∈ rest L, (coef L i x * c (σ x)) ^ 2 ≤ (rest L).card * b ^ 2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun x _ => by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) (coef_sq L i x)).trans ((csq _).trans γb)
        calc ((rest L).card : ℝ) * ∑ x ∈ rest L, (coef L i x * c (σ x)) ^ 2 ≤ (rest L).card * ((rest L).card * b ^ 2) := by gcongr
          _ ≤ r * (r * b ^ 2) := by gcongr
          _ = _ := by ring
      obtain ⟨k, hk⟩ : ∃ k, k = 1 / (r : ℝ) := ⟨_, rfl⟩
      rw [← hk] at r1 ⊢
      have q : (-k * a₁ - k * a₂ + a₃ + a₄) ^ 2 ≤ 4 * a₁ ^ 2 + 4 * a₂ ^ 2 + 4 * a₃ ^ 2 + 4 * a₄ ^ 2 := by
        have s1 : (-k * a₁ - k * a₂ + a₃ + a₄) ^ 2 ≤ 4 * ((k * a₁) ^ 2 + (k * a₂) ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
          nlinarith [sq_nonneg (k * a₁ - k * a₂), sq_nonneg (k * a₁ + a₃), sq_nonneg (k * a₁ + a₄), sq_nonneg (k * a₂ + a₃), sq_nonneg (k * a₂ + a₄), sq_nonneg (a₃ - a₄)]
        have s2 : (k * a₁) ^ 2 ≤ a₁ ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by rwa [sq] at r1 ⊢)
        have s3 : (k * a₂) ^ 2 ≤ a₂ ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by rwa [sq] at r1 ⊢)
        linarith
      have := mul_le_mul_of_nonneg_left q (tw0 σ)
      have := mul_le_mul_of_nonneg_left q4 (tw0 σ)
      nlinarith
    refine (ex_mono pt).trans ?_
    rw [ex_add, ex_add, ex_add, ex_mul, ex_mul, ex_mul, ex_mul]
    have h3 : 𝔼 σ, tw L.hol L.rep f w σ * (∑ x ∈ L.rep ∩ L.S i, c (σ x)) ^ 2 ≤ 105 * b ^ 2 := by
      refine P.trans ?_
      have : ∀ σ, tw L.hol L.rep f w σ * ((∑ x ∈ L.rep, c (σ x)) ^ 2 + ∑ x ∈ L.rep, c (σ x) ^ 2) =
          tw L.hol L.rep f w σ * (∑ x ∈ L.rep, c (σ x)) ^ 2 + tw L.hol L.rep f w σ * ∑ x ∈ L.rep, c (σ x) ^ 2 := fun σ => by ring
      simp only [this, ex_add]; linarith [M.2.1, M.2.2.2]
    have b0 : 0 ≤ b ^ 2 := sq_nonneg b
    have h4 : 4 * (r ^ 2 * b ^ 2) * 𝔼 σ, tw L.hol L.rep f w σ ≤ 4 * (r ^ 2 * b ^ 2) * 2 := mul_le_mul_of_nonneg_left tm (by positivity)
    linarith [M.1, M.2.1, mul_nonneg (sq_nonneg (r : ℝ)) b0]
  · have pt : ∀ σ, tw L.hol L.rep f w σ * npSq L c σ ≤ tw L.hol L.rep f w σ * ∑ x ∈ L.hol, c (σ x) ^ 2 + tw L.hol L.rep f w σ * ∑ x ∈ L.rep, c (σ x) ^ 2 +
        (r * b ^ 2) * tw L.hol L.rep f w σ := fun σ => by
      unfold npSq
      rw [np_split L fun x => c (σ x) ^ 2, mul_add, mul_add]
      have : ∑ x ∈ rest L, c (σ x) ^ 2 ≤ r * b ^ 2 := by
        calc _ ≤ ∑ x ∈ rest L, b ^ 2 := sum_le_sum fun x _ => (csq _).trans γb
          _ = (rest L).card * b ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by gcongr
      have := mul_le_mul_of_nonneg_left this (tw0 σ)
      linarith
    refine (ex_mono pt).trans ?_
    rw [ex_add, ex_add, ex_mul]
    have : r * b ^ 2 * 𝔼 σ, tw L.hol L.rep f w σ ≤ r * b ^ 2 * 2 := mul_le_mul_of_nonneg_left tm (by positivity)
    linarith [M.2.2.1, M.2.2.2, mul_nonneg r0 (sq_nonneg b)]

end Wt

end Locate
