module
public import Threewise.Basic

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators
variable {n : ℕ}

lemma two_cancel (x : Cube n) : x + x = 0 := by
  ext i
  change x i + x i = 0
  generalize x i = a
  revert a
  decide

lemma exp_translate (f : Cube n → ℝ) (x : Cube n) :
    (𝔼 y, f (x + y)) = 𝔼 y, f y :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl

lemma exp_mu_eq_one (X : Family n) (h : 0 < dens X) : (𝔼 x, mu X x) = 1 := by
  unfold mu
  rw [← Finset.expect_div]
  exact div_self h.ne'

lemma conv_centered (X : Family n) (h : 0 < dens X) :
    conv (fun x => mu X x - 1) (fun x => mu X x - 1) = fun x => conv (mu X) (mu X) x - 1 := by
  have hmu := exp_mu_eq_one X h
  funext x
  unfold conv
  simp only [sub_mul, mul_sub, mul_one, one_mul, Finset.expect_sub_distrib,
    exp_translate, hmu, Fintype.expect_const]
  ring

def shifts {p : ℕ} (u : Cube n → ℝ) (z : Fin p → Cube n) (y : Cube n) : ℝ :=
  ∏ i, u (y + z i)

lemma shifts_pair (p : ℕ) (u v : Cube n → ℝ) (y w : Cube n) :
    (𝔼 z : Fin p → Cube n, shifts u z y * shifts v z w) = conv u v (y+w) ^ p := by
  have h : conv u v (y+w) = 𝔼 t, u (y+t) * v (w+t) := by
    unfold conv
    rw [← exp_translate (fun t => u t * v (y+w+t)) y]
    simp only [show ∀ t, y+w+(y+t) = w+t from fun t => by
      rw [add_add_add_comm, two_cancel, zero_add]]
  rw [h, Finset.expect_pow]
  simp [shifts, Finset.prod_mul_distrib]

lemma double_exp_add (f : Cube n → ℝ) : (𝔼 y, 𝔼 w, f (y+w)) = 𝔼 x, f x := by
  simp only [exp_translate, Fintype.expect_const]

lemma moment_identity (p : ℕ) (u v : Cube n → ℝ) :
    moment p (conv u v) =
    𝔼 z : Fin p → Cube n, (𝔼 y, shifts u z y) * (𝔼 w, shifts v z w) := by
  simp_rw [Fintype.expect_mul_expect]
  rw [Finset.expect_comm]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Fin p → Cube n))
    (Finset.univ : Finset (Cube n)), shifts_pair]
  exact (double_exp_add (fun x => conv u v x ^ p)).symm

lemma moment_conv_sq_le (p : ℕ) (u v : Cube n → ℝ) :
    moment p (conv u v) ^ 2 ≤ moment p (conv u u) * moment p (conv v v) := by
  simp only [moment_identity, ← sq]
  exact Finset.expect_mul_sq_le_sq_mul_sq _ _ _

lemma moment_nonneg_self (p : ℕ) (u : Cube n → ℝ) : 0 ≤ moment p (conv u u) := by
  rw [moment_identity]
  exact Finset.expect_nonneg fun _ _ => mul_self_nonneg _

end Threewise
