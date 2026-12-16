module

public import EK.FourierRoots
public import EK.FourierAM

@[expose] public section


open Finset
open scoped ComplexConjugate
noncomputable section
namespace EK.Fourier
variable {α : Type*} [DecidableEq α] [Fintype α] {n k N : ℕ} {ζ : ℂ} {r R2 : ℝ}

/-- Multiplying by the conjugate character and averaging extracts the
    coefficient of degree k, with no aliasing since N exceeds the degree. -/
lemma extract (hn : Fintype.card α = n) (hk : k ≤ n)
    (h : IsPrimitiveRoot ζ N) (hm : n < N) (x : α → ℂ) (r : ℝ) :
    (∑ t ∈ range N, (∏ i, factor r (ζ^t) (x i)) * (conj (ζ^t))^k) =
    N * (r:ℂ)^k * ↑((1-r)^(n-k)) * ∑ S ∈ powersetCard k univ, ∏ i ∈ S, x i := by
  simp only [factor, ← mul_assoc, Finset.prod_add (fun i => _ * x i) (fun _ => ↑(1-r : ℝ)),
    prod_mul_distrib, prod_const, sum_mul]
  rw [sum_comm,powersetCard_eq_filter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro S hs
  have hs' := mem_powerset.mp hs
  have hc : S.card ≤ n := by simpa [hn] using card_le_card hs'
  have eq := ortho h (show S.card < N by omega) (show k < N by omega)
  calc
    _ = (∑ t ∈ range N, (ζ^t)^S.card * (conj (ζ^t))^k) *
        ((r:ℂ)^S.card * (↑(1-r : ℝ))^(n-S.card) * ∏ i ∈ S, x i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      rw [card_sdiff_of_subset hs',card_univ,hn]
      ring
    _ = _ := by
      rw [eq]
      by_cases e : S.card = k <;> simp [e]
      ring

/-- The finite Fourier bound for the normalized elementary symmetric sum.
    The grid contains n+1 roots of unity and integrates every required mode exactly. -/
theorem upper (hn : Fintype.card α = n) (hk : k ≤ n) (hn0 : 0 < n)
    (hr : 0 < r) (hr1 : r < 1) (x : α → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (hw : ‖(∑ i, x i) / (n:ℂ)‖^2 ≤ R2) :
    ‖(∑ S ∈ powersetCard k univ, ∏ i ∈ S, x i) / (n.choose k : ℂ)‖ ≤
      EK.Structure.fourierUpper n k r R2 := by
  let a := 2*r*(1-r)
  let w := (a:ℂ) * ((∑ i, x i) / (n:ℂ))
  let N := n+1
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have h : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (by unfold N; omega)
  have hm : n < N := Nat.lt_succ_self _
  have hp : 0 < 1-r := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ 1-a := by unfold a; nlinarith [sq_nonneg (r-1/2)]
  have hw' : ‖w‖^2 ≤ a^2 * R2 := by
    rw [show w = (a:ℂ) * ((∑ i, x i) / (n:ℂ)) by rfl,
      norm_mul,Complex.norm_of_nonneg ha,mul_pow]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  let f (t : ℕ) := (∏ i, factor r (ζ^t) (x i)) * (conj (ζ^t))^k
  have estimate : ‖∑ t ∈ range N, f t‖ ≤ N * poly (n/2) (1-a) (a^2*R2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ t ∈ range N, ((ζ^t*w).re + (1-a))^(n/2) := by
        apply sum_le_sum
        intro t _
        have hz : ‖ζ^t‖ = 1 := by rw [norm_pow,h.norm'_eq_one (by omega),one_pow]
        unfold f
        rw [norm_mul,norm_pow,Complex.norm_conj,hz,one_pow,mul_one]
        exact product_point hn hn0 hr hr1 x hx hz
      _ = _ := mean_poly h (show n/2 < N by omega) w (1-a)
      _ ≤ _ := mul_le_mul_of_nonneg_left (poly_mono _ hb (sq_nonneg _) hw') (by positivity)
  unfold f at estimate
  rw [extract hn hk h hm x r] at estimate
  simp only [norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (pow_nonneg hp.le _)] at estimate
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ch : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [norm_div,Complex.norm_natCast]
  change _ ≤ poly (n/2) (1-a) (a^2*R2) / (n.choose k * r^k * (1-r)^(n-k))
  rw [div_le_div_iff₀ ch (by positivity)]
  apply le_of_mul_le_mul_left _ hn'
  convert mul_le_mul_of_nonneg_right estimate ch.le using 1 <;> ring

end EK.Fourier
