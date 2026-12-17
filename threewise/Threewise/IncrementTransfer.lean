module
public import Threewise.IncrementSelection
public import PaperLib.Combinatorics.Additive.BohrConvolution

@[expose] public noncomputable section
namespace Threewise.Increment
open scoped BigOperators
open AddChar
variable {n : ℕ}

lemma ind_eq (X : Family n) : indicatorFun X = ind X := by
  funext x
  by_cases hx : x ∈ X
  · simp [ind, hx]
  · simp [ind, hx]

lemma dens_eq (X : Family n) : dens X = (X.card : ℝ) / Fintype.card (Cube n) := by
  rw [← expect_indicatorFun, ind_eq, dens]

lemma mu_eq (X : Family n) : normalizedIndicator X = mu X := by
  funext x
  rw [normalizedIndicator_apply, ind_eq, mu, dens_eq]

lemma conv_eq (f g : Cube n → ℝ) : expectConv f g = conv f g := by
  funext x
  simp only [expectConv_apply, conv, sub_eq_add_neg,
    show ∀ y : Cube n, -y = y from fun y => neg_eq_of_add_eq_zero_left (two_cancel y)]

lemma coset_eq (V : Submodule (ZMod 2) (Cube n)) [Fintype V] (X : Family n) (x : Cube n) :
    conv (mu (Set.toFinite (V : Set (Cube n))).toFinset) (mu X) x =
      (𝔼 v : V, ind X (x + v.val)) / dens X := by
  classical
  let W := (Set.toFinite (V : Set (Cube n))).toFinset
  have hc : W.card = Fintype.card V := Set.Finite.card_toFinset _
  have hs : (∑ v, ind W v * ind X (x+v)) = ∑ v : V, ind X (x + v.val) := by
    simp only [show ∀ v, ind W v = if v ∈ W then 1 else 0 from fun _ => rfl, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_subtype (p := fun v => v ∈ V) W (by simp [W]) (fun v => ind X (x+v))
  change conv (mu W) (mu X) x = _
  unfold conv mu
  simp_rw [div_mul_div_comm, ← Finset.expect_div]
  rw [Fintype.expect_eq_sum_div_card, hs, dens_eq, hc, Fintype.expect_eq_sum_div_card]
  have h : (Fintype.card (Cube n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ h, div_mul_eq_div_div]

lemma adjoint (f g h : Cube n → ℝ) :
    (𝔼 x, conv f g x * h x) = 𝔼 x, g x * conv f h x := by
  rw [pair_exp, Finset.expect_comm]
  unfold conv
  simp_rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [add_comm y x]
  ring

lemma upper (u v f : Cube n → ℝ) (hv : ∀ x, 0 ≤ v x) (hf : ∀ x, 0 ≤ f x)
    (ev : (𝔼 x, v x) = 1) (ef : (𝔼 x, f x) = 1) (c : ℝ)
    (hc : ∀ x, conv u f x ≤ c) :
    (𝔼 x, conv u v x * conv f f x) ≤ c := by
  rw [adjoint]
  have h (x) : conv u (conv f f) x ≤ c := by
    have he : conv u (conv f f) x = 𝔼 y, f y * conv u f (x+y) := by
      unfold conv
      simp_rw [Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun z _ => ?_
      rw [add_right_comm x z, mul_left_comm]
    rw [he]
    calc
      _ ≤ 𝔼 y, f y * c := Finset.expect_le_expect fun y _ =>
        mul_le_mul_of_nonneg_left (hc _) (hf y)
      _ = c := by rw [← Finset.expect_mul, ef, one_mul]
  calc
    _ ≤ 𝔼 y, v y * c := Finset.expect_le_expect fun y _ =>
      mul_le_mul_of_nonneg_left (h _) (hv y)
    _ = c := by rw [← Finset.expect_mul, ev, one_mul]

lemma transfer (X M S : Family n) (V : Submodule (ZMod 2) (Cube n)) [Fintype V]
    (ha : 0 < dens X) (hm : 0 < dens M)
    (hs : ∀ x ∈ S, 1+1/32768 ≤ conv (mu X) (mu X) x)
    (hl : 1-1/262144 ≤ 𝔼 x,
      conv (mu (Set.toFinite (V : Set (Cube n))).toFinset) (conv (mu M) (mu M)) x * ind S x) :
    ∃ x : Cube n, (1+1/65536:ℝ)*dens X ≤ 𝔼 v : V, ind X (x + v.val) := by
  let W := (Set.toFinite (V : Set (Cube n))).toFinset
  let P := conv (mu W) (conv (mu M) (mu M))
  have lb : (1-1/262144:ℝ) * (1+1/32768) ≤ 𝔼 x, P x * conv (mu X) (mu X) x := by
    apply le_trans (mul_le_mul_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 1+1/32768))
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (conv_nn (nonneg_mu W)
      (conv_nn (nonneg_mu M) (nonneg_mu M)) _)
    unfold ind
    split
    · rename_i hx
      simpa using hs x hx
    · rw [zero_mul]
      exact conv_nn (nonneg_mu X) (nonneg_mu X) _
  by_contra! bad
  have hc (x) : conv (mu W) (mu X) x ≤ 1+1/65536 := by
    rw [coset_eq, div_le_iff₀ ha]
    exact (bad x).le
  have hu := upper (mu W) (conv (mu M) (mu M)) (mu X)
    (conv_nn (nonneg_mu M) (nonneg_mu M)) (nonneg_mu X)
    (by rw [exp_conv, exp_mu_eq_one M hm, one_mul]) (exp_mu_eq_one X ha) _ hc
  exact (by norm_num : ¬ (1-1/262144:ℝ) * (1+1/32768) ≤ 1+1/65536) (lb.trans hu)
end Threewise.Increment
