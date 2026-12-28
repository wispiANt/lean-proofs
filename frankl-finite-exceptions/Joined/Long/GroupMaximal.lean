module

public import Joined.FiniteHistoryLinearity
public import Joined.HiddenProductHistory
public import Joined.HiddenProductUniformDrift
public import Joined.Long.FactorFields
public import Joined.RoundingActualUniformControls
public import Joined.RoundingFieldBoxGeometry
public import Joined.RoundingPartGeometry
public import Joined.UniformSignedRectangleConditional

@[expose] public section

/-! The largest value of a group of centred fields over the rectangle, in mean square. The
bound uses the norms of the fields and not their number. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem expect_add_sq_le {Ω : Type*} (s : Finset Ω) (f g : Ω → ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : 𝔼 x ∈ s, (f x)^2 ≤ p^2) (hg : 𝔼 x ∈ s, (g x)^2 ≤ q^2) :
    𝔼 x ∈ s, (f x + g x)^2 ≤ (p + q)^2 := by
  have h1 : (𝔼 x ∈ s, f x * g x)^2 ≤ (p * q)^2 := by
    refine le_trans ?_ ((mul_le_mul hf hg (expect_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)).trans_eq (mul_pow p q 2).symm)
    simp only [expect_eq_sum_div_card, div_pow, div_mul_div_comm]
    rw [← sq (s.card : ℝ)]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq s f g) (sq_nonneg _)
  have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hp hq)).2
  have h3 (x : Ω) : (f x + g x)^2 = (f x)^2 + 2 * (f x * g x) + (g x)^2 := by ring
  simp only [h3, expect_add_distrib, ← mul_expect]
  nlinarith only [hf, hg, h2]

theorem expect_sum_sq_le {Ω ι : Type*} (s : Finset Ω) (t : Finset ι) (f : ι → Ω → ℝ) (d : ι → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : ∀ j ∈ t, 0 ≤ d j)
    (hf : ∀ j ∈ t, 𝔼 x ∈ s, (f j x)^2 ≤ (ρ * d j)^2) :
    𝔼 x ∈ s, (∑ j ∈ t, f j x)^2 ≤ (ρ * ∑ j ∈ t, d j)^2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    simp only [sum_insert hj, mul_add]
    exact expect_add_sq_le s _ _ (mul_nonneg hρ (hd j (mem_insert_self _ _)))
      (mul_nonneg hρ (sum_nonneg fun i hi => hd i (mem_insert_of_mem hi)))
      (hf j (mem_insert_self _ _))
      (ih (fun i hi => hd i (mem_insert_of_mem hi)) fun i hi => hf i (mem_insert_of_mem hi))

theorem terminal_value_norm {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (F : HiddenField a)
    (h0 : F.center = 0) {k l : ℕ} (hk : k ≤ b.m) (hl : l ≤ b.N)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ F.insideSize)
      (k + F.insideSize ≤ b.m) F.mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ F.outsideSize)
      (l + F.outsideSize ≤ b.N) F.mode) :
    𝔼 o : ChainOrders b, (F.value b (rankPairRow b hm (orderedPrefix o.1 k, orderedPrefix o.2 l)))^2
      ≤ (F.deviation b)^2 := by
  rw [← univ_product_univ, expect_product]
  have e1 (p : Equiv.Perm (Fin b.m)) := uniform_order_prefix hl (fun V =>
    (F.value b (rankPairRow b hm (orderedPrefix p k, V)))^2)
  simp only [e1]
  rw [uniform_order_prefix hk (fun U => 𝔼 V ∈ slice b.N l, (F.value b (rankPairRow b hm (U, V)))^2),
    hidden_field_deviation_coordinates b hm F, h0]
  simp only [sub_zero, hidden_field_value_coordinates]
  rw [← hidden_part_uniform_marginal F.mode hI]
  refine expect_le_expect fun U _ => ?_
  have e2 (Y : Row b.m) := hidden_part_uniform_marginal F.mode hO
    (fun Z => (F.test (rankPairRow b hm (Y, Z)))^2)
  simp only [← e2]
  rw [expect_comm]
  refine expect_le_expect fun V _ => ?_
  refine (hidden_part_expect_square_le F.mode U _).trans (expect_le_expect fun Y _ => ?_)
  exact hidden_part_expect_square_le F.mode V _

/-- Doob's inequality on the rectangle for a sum of centred fields. -/
theorem group_maximal {a : Parameters} {b : Split a} {W : ℕ} {R κ c₁ : ℝ}
    (hb : BoxRoom b W R κ c₁) (hκ : 0 < κ) {J : Type*} [Fintype J] (G : J → HiddenField a)
    (hroom : ∀ j, FieldRoom b (G j) κ R) (h0 : ∀ j, (G j).center = 0) :
    ∃ M : ChainOrders b → ℝ, (∀ o, 0 ≤ M o) ∧
      𝔼 o : ChainOrders b, (M o)^2 ≤ (4 * ∑ j, (G j).deviation b)^2 ∧
      ∀ i : ℤ, |i| ≤ (W : ℤ) → ∀ o : ChainOrders b,
        |∑ j, (G j).value b ((chainOfOrders o).row i)| ≤ M o := by
  classical
  have hm := hb.m_le
  have hin := hb.inner
  have hI := hb.inside
  have hO := hb.outside
  have hK : (0:ℝ) < b.K := by exact_mod_cast hb.K_pos
  have hg : (0:ℝ) < b.g := by exact_mod_cast hb.g_pos
  have hgeo (j : J) := (rounding_field_box_geometry b hm (G j) W R κ hb.W_le ⟨by omega, by omega⟩
    (by omega) (by omega) (hroom j)).2 (b.K+W) (b.g+W) (by omega) le_rfl (by omega) le_rfl
  have hgeo' (j : J) := (rounding_field_box_geometry b hm (G j) W R κ hb.W_le ⟨by omega, by omega⟩
    (by omega) (by omega) (hroom j)).1
  have hfit (j : J) : HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.K+W ≤ (G j).insideSize ∧ b.g+W ≤ (G j).outsideSize)
      (b.K+W+(G j).insideSize ≤ b.m ∧ b.g+W+(G j).outsideSize ≤ b.N) (G j).mode := by
    have H := (hgeo j).2
    generalize (G j).mode = mode at H ⊢
    have h1 : 0 < κ * (b.K : ℝ) := by positivity
    have h2 : 0 < κ * (b.g : ℝ) := by positivity
    cases mode <;> dsimp only at H ⊢
    · constructor
      · have : ((b.K+W : ℕ) : ℝ) ≤ (G j).insideSize := by linarith [H.1]
        exact_mod_cast this
      · have : ((b.g+W : ℕ) : ℝ) ≤ (G j).outsideSize := by linarith [H.2]
        exact_mod_cast this
    · constructor
      · have : ((b.K+W : ℕ) : ℝ) + (G j).insideSize ≤ b.m := by linarith [H.1]
        exact_mod_cast this
      · have : ((b.g+W : ℕ) : ℝ) + (G j).outsideSize ≤ b.N := by linarith [H.2]
        exact_mod_cast this
  let k := b.K - W
  let l := b.g - W
  let N := 2 * W
  have hkN : k + N = b.K + W := by omega
  have hlN : l + N = b.g + W := by omega
  let A (i j : ℕ) (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) : ℝ :=
    ∑ f, (G f).value b (rankPairRow b hm (orderedPrefix p (k+i), orderedPrefix q (l+j)))
  let M (o : ChainOrders b) : ℝ := (range (N+1)).sup' nonempty_range_add_one fun i =>
    (range (N+1)).sup' nonempty_range_add_one fun j => |A i j o.1 o.2|
  have hdom (o : ChainOrders b) (i j : ℕ) (hi : i ∈ range (N+1)) (hj : j ∈ range (N+1)) :
      |A i j o.1 o.2| ≤ M o :=
    (le_sup' (fun j => |A i j o.1 o.2|) hj).trans
      (le_sup' (fun i => (range (N+1)).sup' nonempty_range_add_one fun j => |A i j o.1 o.2|) hi)
  refine ⟨M, fun o => (abs_nonneg _).trans (hdom o 0 0 (by simp) (by simp)), ?_, ?_⟩
  · have H := uniform_signed_rectangle_conditional N N
      (fun i => finiteOrderHistory (n := b.m) (k+i)) (fun j => finiteOrderHistory (n := b.N) (l+j))
      (A N N) A (fun i hi j hj p q => by
        simp only [A, finite_history_average_sum]
        refine sum_congr rfl fun f _ => ?_
        exact (hidden_field_order_history_mean b hm (G f) (Nat.add_le_add_left hi _)
          (Nat.add_le_add_left hj _) (by omega) (by omega)
          (by rw [hkN, hlN]; exact hfit f) p q).symm)
      (fun i j hij _ _ he => finite_order_history_nested (Nat.add_le_add_left hij _) he)
      (fun i j hij _ _ he => finite_order_history_nested (Nat.add_le_add_left hij _) he)
    have h1 : 𝔼 o : ChainOrders b, (A N N o.1 o.2)^2 ≤ (1 * ∑ j, (G j).deviation b)^2 := by
      refine expect_sum_sq_le univ univ (fun f (o : ChainOrders b) => (G f).value b
        (rankPairRow b hm (orderedPrefix o.1 (k+N), orderedPrefix o.2 (l+N)))) _ zero_le_one
        (fun _ _ => Real.sqrt_nonneg _) fun f _ => ?_
      rw [one_mul, hkN, hlN]
      refine terminal_value_norm b hm (G f) (h0 f) (by omega) (by omega) ?_ ?_
      · have := hfit f
        generalize (G f).mode = mode at this ⊢
        cases mode <;> exact this.1
      · have := hfit f
        generalize (G f).mode = mode at this ⊢
        cases mode <;> exact this.2
    rw [← univ_product_univ, expect_product] at h1 ⊢
    refine H.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring))
  · intro i hi o
    have hi' := abs_le.mp hi
    rw [chain_row_as_rank_pair hm]
    have := hdom o (((W:ℤ)+i).toNat) (((W:ℤ)-i).toNat) (by rw [mem_range]; omega)
      (by rw [mem_range]; omega)
    have e1 : k + ((W:ℤ)+i).toNat = ((b.K : ℤ)+i).toNat := by omega
    have e2 : l + ((W:ℤ)-i).toNat = ((b.g : ℤ)-i).toNat := by omega
    simpa only [A, e1, e2] using this

end WindowLong
