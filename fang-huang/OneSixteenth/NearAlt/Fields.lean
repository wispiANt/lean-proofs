module
public import OneSixteenth.NearAlt.Basic

@[expose] public section


/-! Near alternative: the perturbation `H = 16·1_{F∖C} - 16·1_{C∖F}` of a family `F` near the
subcube `C = cube Q c`, its outside fractions `η_k` and levels `V_j`, and the exact identities. -/
namespace FangHuang
open Finset NA
variable {n : ℕ}

/-- `H = P - M`, `P = 16·1_{F∖C}`, `M = 16·1_{C∖F}`. -/
noncomputable def nearH (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool) :
    Vertex n → ℝ := fun x => ind 16 (F \ cube Q c) x - ind 16 (cube Q c \ F) x

/-- `η_k`: the part of `η = 𝔼P` from points of `F∖C` with exactly `k` wrong signs on `Q`. -/
noncomputable def nearEta (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool) (k : ℕ) : ℝ :=
  16 * (((F \ cube Q c).filter fun x => nd Q c x = k).card : ℝ) / 2^n

/-- `V_j = Σ_{|S|=j} Ĥ(S)²`. -/
noncomputable def nearV (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool) (j : ℕ) : ℝ :=
  LC.levF (nearH F Q c) j

namespace NA

variable (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool)

/-- `𝔼M`. -/
noncomputable def etaM : ℝ := 16 * ((cube Q c \ F).card : ℝ) / 2^n

theorem nd_le (x : Vertex n) : nd Q c x ≤ Q.card := card_filter_le _ _

theorem mem_cube {x : Vertex n} : x ∈ cube Q c ↔ ∀ i ∈ Q, x i = c i := by simp [cube]

theorem nd_eq_zero {x : Vertex n} : nd Q c x = 0 ↔ x ∈ cube Q c := by
  rw [mem_cube, nd, card_eq_zero, filter_eq_empty_iff]; simp

theorem sum_fiber (hQ : Q.card = 4) (g : ℕ → ℝ) :
    ∑ x ∈ F \ cube Q c, g (nd Q c x) =
      ∑ k ∈ range 5, (((F \ cube Q c).filter fun x => nd Q c x = k).card : ℝ) * g k := by
  rw [← sum_fiberwise_of_maps_to (g := nd Q c) (t := range 5)]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  · intro x _; rw [mem_range]; have := nd_le Q c x; omega

theorem eta_zero : nearEta F Q c 0 = 0 := by
  rw [nearEta]
  have : ((F \ cube Q c).filter fun x => nd Q c x = 0) = ∅ := by
    rw [filter_eq_empty_iff]; intro x hx h
    exact (mem_sdiff.mp hx).2 ((nd_eq_zero Q c).mp h)
  simp [this]

theorem decomp (x : Vertex n) : ind 16 F x = ind 16 (cube Q c) x + nearH F Q c x := by
  unfold nearH ind
  by_cases h1 : x ∈ F <;> by_cases h2 : x ∈ cube Q c <;> simp [h1, h2]

theorem ex_H (hQ : Q.card = 4) (hF : (2:ℝ)^n = 16 * F.card) : ex (nearH F Q c) = 0 := by
  have h := ex_congr (decomp F Q c)
  rw [ex_add, ex_cube Q hQ c, ex_ind16 F hF] at h
  linarith

/-- The generating identity. -/
theorem ex_H_gen (hQ : Q.card = 4) (z : ℝ) :
    ex (fun x => nearH F Q c x * ((1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x))) =
      ∑ k ∈ range 5, nearEta F Q c k * ((1+z)^(4-k) * (1-z)^k) - etaM F Q c * (1+z)^4 := by
  have e : (fun x => nearH F Q c x * ((1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x))) =
      fun x => ind 16 (F \ cube Q c) x * ((1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x)) -
        ind 16 (cube Q c \ F) x * ((1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x)) := by
    funext x; unfold nearH; ring
  rw [e, ex_sub, ex_ind_mul, ex_ind_mul]
  rw [sum_fiber F Q c hQ (fun k => (1+z)^(4-k) * (1-z)^k)]
  have h2 : ∑ x ∈ cube Q c \ F, (1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x) =
      ((cube Q c \ F).card : ℝ) * (1+z)^4 := by
    rw [sum_congr rfl (g := fun _ => (1+z)^4), sum_const, nsmul_eq_mul]
    intro x hx
    rw [(nd_eq_zero Q c).mpr (mem_sdiff.mp hx).1]; simp
  rw [h2, etaM, mul_sum, sum_div]
  unfold nearEta
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · ring

/-- Cross terms `T_j = Σ_{S ⊆ Q, |S| = j} χ_S(c) Ĥ(S)`. -/
noncomputable def cross (j : ℕ) : ℝ := ∑ S ∈ Q.powersetCard j, chi S c * ft (nearH F Q c) S

theorem cross_gen (hQ : Q.card = 4) (z : ℝ) :
    ∑ j ∈ range 5, z^j * cross F Q c j =
      ∑ k ∈ range 5, nearEta F Q c k * ((1+z)^(4-k) * (1-z)^k) - etaM F Q c * (1+z)^4 := by
  rw [← ex_H_gen F Q c hQ z]
  have e1 : ∑ j ∈ range 5, z^j * cross F Q c j =
      ∑ S ∈ Q.powerset, z^S.card * (chi S c * ft (nearH F Q c) S) := by
    rw [sum_powerset, hQ]
    refine sum_congr rfl fun j _ => ?_
    rw [cross, mul_sum]
    exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
  rw [e1]
  have e2 (x : Vertex n) : nearH F Q c x * ((1+z)^(4 - nd Q c x) * (1-z)^(nd Q c x)) =
      ∑ S ∈ Q.powerset, z^S.card * chi S c * (nearH F Q c x * chi S x) := by
    rw [← hQ, ← gen_sum, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  simp_rw [e2]
  rw [ex_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [ex_mul, ft]; ring

theorem cross_vals (hQ : Q.card = 4) (hF : (2:ℝ)^n = 16 * F.card) :
    etaM F Q c = nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4 ∧
    cross F Q c 1 = -(2*nearEta F Q c 1 + 4*nearEta F Q c 2 + 6*nearEta F Q c 3 + 8*nearEta F Q c 4) ∧
    cross F Q c 2 = -(6*nearEta F Q c 1 + 8*nearEta F Q c 2 + 6*nearEta F Q c 3) ∧
    cross F Q c 3 = -(6*nearEta F Q c 1 + 4*nearEta F Q c 2 + 2*nearEta F Q c 3 + 8*nearEta F Q c 4) ∧
    cross F Q c 4 = -(2*nearEta F Q c 1 + 2*nearEta F Q c 3) := by
  have c0 : cross F Q c 0 = 0 := by
    have : Q.powersetCard 0 = {∅} := powersetCard_zero Q
    rw [cross, this, sum_singleton, ft_empty, ex_H F Q c hQ hF, mul_zero]
  have z0 := cross_gen F Q c hQ 0
  have z1 := cross_gen F Q c hQ 1
  have z2 := cross_gen F Q c hQ (-1)
  have z3 := cross_gen F Q c hQ 2
  have z4 := cross_gen F Q c hQ (-2)
  have e0 := eta_zero F Q c
  simp only [sum_range_succ, sum_range_zero] at z0 z1 z2 z3 z4
  norm_num at z0 z1 z2 z3 z4
  rw [c0, e0] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem cross_high (hQ : Q.card = 4) (j : ℕ) (hj : 5 ≤ j) : cross F Q c j = 0 := by
  rw [cross, powersetCard_eq_empty.mpr (by omega), sum_empty]

/-- `lev F j = C(4,j) + 2 T_j + V_j`. -/
theorem lev_eq (hQ : Q.card = 4) (hF : (2:ℝ)^n = 16 * F.card) (j : ℕ) :
    lev F j = (Nat.choose 4 j : ℝ) + 2 * cross F Q c j + nearV F Q c j := by
  rw [LC.lev_eq_levF F hF, nearV, LC.levF, LC.levF]
  have e (S : Finset (Fin n)) : ft (ind 16 F) S ^ 2 =
      (if S ⊆ Q then (1:ℝ) else 0) + 2 * (if S ⊆ Q then chi S c * ft (nearH F Q c) S else 0) +
        ft (nearH F Q c) S ^ 2 := by
    have : ft (ind 16 F) S = ft (ind 16 (cube Q c)) S + ft (nearH F Q c) S := by
      rw [← ft_add]; exact congrArg (ft · S) (funext (decomp F Q c))
    rw [this, ft_cube Q hQ c]
    split
    · have := chi_sq S c; ring_nf; rw [this]; ring
    · ring
  simp_rw [e, sum_add_distrib, ← mul_sum]
  have hs : (univ.filter fun S : Finset (Fin n) => S.card = j).filter (· ⊆ Q) = Q.powersetCard j := by
    ext S; simp [mem_powersetCard, and_comm]
  rw [← sum_filter, ← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, hQ, cross]

end NA
end FangHuang
