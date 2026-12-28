module

public import FixedProof.Scores.L41B
public import FixedProof.Scores.L39E
public import FixedProof.Last.PredictB

@[expose] public section

/-! # Lemma 41 for shifted feasible families: the numbers -/

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem NumO.siz {M N : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} (hn : NumO r M N B L κ e p₁ R) (hM : 0 < M) (hMN : M ≤ 2 * N) : Siz M N B κ e (2 / (p₁ * M)) := by
  have hN : 0 < N := by omega
  have c := hn.cmp hM hN
  have hp := c.hp
  have Mr : (0 : ℝ) < M := by exact_mod_cast hM
  have MN : (M : ℝ) ≤ 2 * N := by exact_mod_cast hMN
  have pM : 0 < p₁ * M := by positivity
  have pN : p₁ * M ≤ 2 * (p₁ * N) := by nlinarith
  have key : ∀ x : ℝ, p₁ * M / 2 ≤ x → 1 ≤ 2 / (p₁ * M) * x := by
    intro x hx
    rw [div_mul_eq_mul_div, le_div_iff₀ pM]; linarith
  have jb : ∀ j : ℤ, |j| ≤ B → -(B : ℝ) ≤ j ∧ (j : ℝ) ≤ B := fun j hj => by
    have := abs_le.1 hj
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have k1 := c.a1; have k2 := c.a2; have k3 := c.b1; have k4 := c.b2
  refine ⟨by positivity, fun j hj => key _ ?_, fun j hj => key _ ?_, fun j hj => key _ ?_, fun j hj => key _ ?_⟩ <;>
    · obtain ⟨j1, j2⟩ := jb j hj; linarith

set_option maxHeartbeats 1000000 in
/-- the shares of a row, for the contraction and for the linear part -/
theorem Cut.row_shares (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ (r - 1) * ρ ^ 2 ≤ 11 / 20 ∧
    (∀ j, Lev.cf m K K j ≤ ρ ^ j) ∧ (∀ j, Lev.cf (n - m) (d - K) (d - K) j ≤ ρ ^ j) ∧
    |((r : ℝ) - 1) * (K / (m - K : ℝ)) - 1| ≤ 4 * r * h ∧ |((r : ℝ) - 1) * ((d - K : ℝ) / ((n - m : ℕ) - (d - K : ℝ))) - 1| ≤ 4 * r * h := by
  have hr := c.hr
  have hmn : m ≤ n := by have := c.hdm; omega
  have hKd := c.hKd
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 := c.hh
  have e1 : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
  have e2 : (u : ℝ) + n = r * d := by exact_mod_cast c.hu
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast c.ht
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have m0 : (0 : ℝ) < m := by nlinarith
  have rη := c.hη
  have η0 : 0 < η := h0.trans_le c.hhη
  have η1 : η ≤ 1 / 100 := by nlinarith
  have hN := c.hN
  have Nc : ((n - m : ℕ) : ℝ) = n - m := Nat.cast_sub hmn
  set N : ℝ := (n : ℝ) - m with hNdef
  have N0 : 0 < N := by nlinarith
  have rh0 : 0 < r * h := by positivity
  have rh : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη (by linarith)).trans rη
  have tm : (t : ℝ) ≤ 2 * (r * h) * m := by
    have := (abs_le.1 c.tm).2
    have : (t : ℝ) / m ≤ 2 * (r * h) := by nlinarith
    rwa [div_le_iff₀ m0] at this
  have tN : (t : ℝ) + u ≤ 2 * (r * h) * N := by
    have := (abs_le.1 c.tN).2
    have : ((t : ℝ) + u) / N ≤ 2 * (r * h) := by nlinarith
    rwa [div_le_iff₀ N0] at this
  set E : ℝ := (d : ℝ) - K with hE
  have re : r * E = N + (u + t) := by rw [hNdef, hE]; linear_combination (-1 : ℝ) * e2 + e1
  have E0 : 0 ≤ E := by rw [hE]; have : (K : ℝ) ≤ d := by exact_mod_cast hKd
                        linarith
  have K2 : (K : ℝ) ≤ m / 2 := by nlinarith
  have E2 : E ≤ N / 2 := by nlinarith
  have mK : 0 < (m : ℝ) - K := by linarith
  have NE : 0 < N - E := by linarith
  set ρ : ℝ := (51 / 50) / (r - 1 - 1 / 50) with hρ
  have b0 : (0 : ℝ) < r - 1 - 1 / 50 := by linarith
  have ρ0 : 0 ≤ ρ := by positivity
  have rK : ((r : ℝ) - 1) * K ≤ m - K := by linarith
  have q1 : (K : ℝ) / (m - K) ≤ ρ := by
    rw [hρ, div_le_div_iff₀ mK b0]; nlinarith only [rK, K0]
  have ut : (u : ℝ) + t ≤ 1 / 50 * N := by
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * (r * h) ≤ 1 / 50) N0.le
    linarith
  have q2 : E / (N - E) ≤ ρ := by
    rw [hρ, div_le_div_iff₀ NE b0]
    nlinarith only [re, ut, E2, E0, N0]
  have cd : ((d - K : ℕ) : ℝ) = E := by rw [Nat.cast_sub hKd]
  refine ⟨ρ, ρ0, by rw [hρ, div_le_one b0]; linarith, ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rw [hρ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  · have hK : K + K ≤ m := by exact_mod_cast (by linarith : (K : ℝ) + K ≤ m)
    have hK' : K < m := by exact_mod_cast (by linarith : (K : ℝ) < m)
    refine (Lev.cf_le hK hK').trans ?_
    rw [Nat.cast_sub hK'.le]
    exact pow_le_pow_left₀ (by positivity) q1 j
  · have hK : (d - K) + (d - K) ≤ n - m := by exact_mod_cast (by rw [cd, Nc]; linarith : ((d - K : ℕ) : ℝ) + (d - K : ℕ) ≤ (n - m : ℕ))
    have hK' : d - K < n - m := by exact_mod_cast (by rw [cd, Nc]; linarith : ((d - K : ℕ) : ℝ) < (n - m : ℕ))
    refine (Lev.cf_le hK hK').trans ?_
    rw [Nat.cast_sub hK'.le, cd, Nc]
    exact pow_le_pow_left₀ (by positivity) q2 j
  · have e : ((r : ℝ) - 1) * (K / (m - K : ℝ)) - 1 = -(t / (m - K)) := by
      field_simp; linear_combination (-1 : ℝ) * e1
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ mK]; nlinarith
  · rw [Nc]
    have e : ((r : ℝ) - 1) * (E / (N - E)) - 1 = (u + t) / (N - E) := by
      field_simp; linear_combination re
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ NE]; nlinarith

/-- the projection vector gives a remainder orthogonal to every affine function of the row -/
theorem proj_orth (hm : 1 < m) (hN : 1 < n - m) (hK : K ≤ d) {T : Equiv.Perm (Fin n) → ℝ} (h1 : vfac m (start n m d K ∩ inside n m).card ≠ 0)
    (h2 : vfac (n - m) (start n m d K \ inside n m).card ≠ 0) (a : ℝ) (c c' : Fin n → ℝ) :
    avg n m (fun σ => (T σ - avg n m T - lin (proj m T (start n m d K)) (chain m d σ K)) * aff a c c' (chain m d σ K ∩ IU n m) (chain m d σ K ∩ OV n m)) = 0 := by
  set p := proj m T (start n m d K) with hp
  have hmn : m ≤ n := by omega
  have pc : Centred m p := proj_centred (by omega) (by omega)
  -- the centred version of the coefficients
  let μ₁ := (∑ x ∈ inside n m, c x) / m
  let μ₂ := (∑ x ∈ (inside n m)ᶜ, c' x) / (n - m : ℕ)
  let g : Fin n → ℝ := fun x => if x ∈ inside n m then c x - μ₁ else c' x - μ₂
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have N0 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - m ≠ 0)
  have gi : ∀ X ⊆ inside n m, ∑ x ∈ X, g x = ∑ x ∈ X, c x - X.card * μ₁ := by
    intro X hX
    rw [sum_congr rfl fun x hx => if_pos (hX hx), sum_sub_distrib, sum_const, nsmul_eq_mul]
  have go : ∀ X ⊆ (inside n m)ᶜ, ∑ x ∈ X, g x = ∑ x ∈ X, c' x - X.card * μ₂ := by
    intro X hX
    rw [sum_congr rfl fun x hx => if_neg (mem_compl.1 (hX hx)), sum_sub_distrib, sum_const, nsmul_eq_mul]
  have gc : Centred m g := by
    constructor
    · unfold lin; rw [gi _ subset_rfl, card_inside hmn, mul_div_cancel₀ _ m0, sub_self]
    · unfold lin; rw [go _ subset_rfl, card_outside hmn, mul_div_cancel₀ _ N0, sub_self]
  let b : ℝ := a + (start n m d K ∩ inside n m).card * μ₁ + (start n m d K ∩ (inside n m)ᶜ).card * μ₂
  have af : ∀ σ ∈ sides n m, aff a c c' (chain m d σ K ∩ IU n m) (chain m d σ K ∩ OV n m) = b + lin g (chain m d σ K) := by
    intro σ hσ
    have s1 : chain m d σ K ∩ IU n m = σ • (start n m d K ∩ inside n m) := by
      rw [chain_eq, smul_finset_inter, smul_side (.inl rfl) hσ]
    have s2 : chain m d σ K ∩ OV n m = σ • (start n m d K ∩ (inside n m)ᶜ) := by
      rw [chain_eq, smul_finset_inter, smul_side (.inr rfl) hσ]
    have k1 := gi _ (inter_subset_right : chain m d σ K ∩ IU n m ⊆ inside n m)
    have k2 := go _ (inter_subset_right : chain m d σ K ∩ OV n m ⊆ (inside n m)ᶜ)
    have c1 : (chain m d σ K ∩ IU n m).card = (start n m d K ∩ inside n m).card := by rw [s1, card_smul_finset]
    have c2 : (chain m d σ K ∩ OV n m).card = (start n m d K ∩ (inside n m)ᶜ).card := by rw [s2, card_smul_finset]
    rw [c1] at k1; rw [c2] at k2
    have sp : lin g (chain m d σ K) = ∑ x ∈ chain m d σ K ∩ IU n m, g x + ∑ x ∈ chain m d σ K ∩ OV n m, g x := by
      unfold lin
      rw [← sum_union (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right disjoint_compl_right)), ← inter_union_distrib_left, union_compl, inter_univ]
    unfold aff; rw [sp, k1, k2]; ring
  have z1 : avg n m (fun σ => lin p (chain m d σ K)) = 0 := by
    have q := cov_all hm hN (start n m d K) (fun _ => (1 : ℝ)) pc
    have e : ∀ σ ∈ sides n m, lin (fun _ => (1 : ℝ)) (σ • start n m d K) * lin p (σ • start n m d K) = (start n m d K).card * lin p (chain m d σ K) := by
      intro σ _
      rw [chain_eq]; unfold lin; rw [sum_const, card_smul_finset, nsmul_eq_mul, mul_one]
    rw [avg_congr e, avg_mul] at q
    have o1 : ∑ z ∈ inside n m, (1 : ℝ) * p z = 0 := by simpa [lin] using pc.1
    have o2 : ∑ z ∈ (inside n m)ᶜ, (1 : ℝ) * p z = 0 := by simpa [lin] using pc.2
    rw [o1, o2, mul_zero, mul_zero, add_zero] at q
    rcases mul_eq_zero.1 q with h | h
    · exfalso
      have : start n m d K = ∅ := card_eq_zero.1 (by exact_mod_cast h)
      rw [this] at h1; apply h1; simp [vfac]
    · exact h
  have z2 : avg n m (fun σ => lin g (chain m d σ K)) = 0 := by
    have q := cov_all hm hN (start n m d K) (fun _ => (1 : ℝ)) gc
    have e : ∀ σ ∈ sides n m, lin (fun _ => (1 : ℝ)) (σ • start n m d K) * lin g (σ • start n m d K) = (start n m d K).card * lin g (chain m d σ K) := by
      intro σ _
      rw [chain_eq]; unfold lin; rw [sum_const, card_smul_finset, nsmul_eq_mul, mul_one]
    rw [avg_congr e, avg_mul] at q
    have o1 : ∑ z ∈ inside n m, (1 : ℝ) * g z = 0 := by simpa [lin] using gc.1
    have o2 : ∑ z ∈ (inside n m)ᶜ, (1 : ℝ) * g z = 0 := by simpa [lin] using gc.2
    rw [o1, o2, mul_zero, mul_zero, add_zero] at q
    rcases mul_eq_zero.1 q with h | h
    · exfalso
      have : start n m d K = ∅ := card_eq_zero.1 (by exact_mod_cast h)
      rw [this] at h1; apply h1; simp [vfac]
    · exact h
  have z3 := proj_inner (T := T) hm hN h1 h2 gc
  simp only [← chain_eq] at z3
  rw [← hp] at z3
  have ex : ∀ σ ∈ sides n m, (T σ - avg n m T - lin p (chain m d σ K)) * aff a c c' (chain m d σ K ∩ IU n m) (chain m d σ K ∩ OV n m) =
      (b * T σ - b * lin p (chain m d σ K)) + ((T σ * lin g (chain m d σ K) - lin p (chain m d σ K) * lin g (chain m d σ K)) - (avg n m T * lin g (chain m d σ K) + b * avg n m T)) := by
    intro σ hσ; rw [af σ hσ]; ring
  rw [avg_congr ex, avg_add, avg_sub, avg_sub, avg_sub, avg_add, avg_mul, avg_mul, avg_mul, z1, z2, z3, avg_const]
  ring

end Last
