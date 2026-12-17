module

public import Threewise.Basic

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators
variable {n : ℕ}

theorem expect_swapBits (I : Finset (Fin n)) (f : Cube n → Cube n → ℝ) :
    (𝔼 s, 𝔼 x, f (fixBits I x s) (fixBits I s x)) = 𝔼 s, 𝔼 x, f s x := by
  let swap : Cube n × Cube n → Cube n × Cube n :=
    fun p => (fixBits I p.2 p.1, fixBits I p.1 p.2)
  have hi : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ I <;> simp [swap, fixBits, h]
  rw [← Finset.expect_product', ← Finset.expect_product', Finset.univ_product_univ]
  exact Fintype.expect_equiv (hi.toPerm swap) _ _ (fun _ => rfl)

theorem expect_fixBits (I : Finset (Fin n)) (f : Cube n → ℝ) :
    (𝔼 s, 𝔼 x, f (fixBits I s x)) = 𝔼 x, f x := by
  simpa only [Fintype.expect_const] using expect_swapBits I (fun _ x => f x)

theorem mu_mono_bit {X : Family n} (hX : Up X) (x y : Cube n)
    (h : ∀ j, x j = 1 → y j = 1) : mu X x ≤ mu X y := by
  have hd : 0 ≤ dens X := Finset.expect_nonneg fun _ _ => by
    unfold ind
    split <;> norm_num
  apply div_le_div_of_nonneg_right _ hd
  by_cases hx : x ∈ X
  · simp [ind, hx, hX _ hx _ h]
  · simp [ind, hx]
    split <;> norm_num

theorem err_singleton_eq_bias {X : Family n} (hX : Up X) (i : Fin n) (s : Cube n) :
    err (mu X) {i} s = bias X i := by
  let g := fun x : Cube n => mu X (fixBits {i} s x) * (if x i = 1 then (1 : ℝ) else -1)
  have hz : (𝔼 x, g x) = 0 := by
    let flip : Cube n → Cube n := fun x j => if j = i then 1 - x j else x j
    have hf : Function.Involutive flip := by
      intro x
      funext j
      by_cases h : j = i <;> simp [flip, h]
    have he : (𝔼 x, -g x) = 𝔼 x, g x := by
      apply Fintype.expect_equiv (hf.toPerm flip)
      intro x
      change -g x = g (flip x)
      have hh : fixBits {i} s (flip x) = fixBits {i} s x := by
        funext j
        by_cases h : j = i <;> simp [fixBits, flip, h]
      have hb : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      unfold g
      rw [hh]
      rcases hb (x i) with h | h <;> simp [flip, h]
    rw [Finset.expect_neg_distrib] at he
    linarith
  unfold err bias
  rw [← sub_zero (𝔼 x, mu X x * _), ← hz, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro x _
  unfold g
  by_cases h : x i = 1
  · have hm : mu X (fixBits {i} s x) ≤ mu X x := by
      apply mu_mono_bit hX
      intro j
      by_cases hj : j = i <;> simp [fixBits, hj, h]
    simp [h, abs_of_nonpos (sub_nonpos.mpr hm)]
  · have hm : mu X x ≤ mu X (fixBits {i} s x) := by
      apply mu_mono_bit hX
      intro j
      by_cases hj : j = i <;> simp [fixBits, hj, h]
    simp [h, abs_of_nonneg (sub_nonneg.mpr hm)]
    ring

theorem expect_err_le {X : Family n} (hX : Up X) (I : Finset (Fin n)) :
    (𝔼 s, err (mu X) I s) ≤ ∑ i ∈ I, bias X i := by
  induction I using Finset.induction_on with
  | empty =>
    have he (s x : Cube n) : fixBits ∅ s x = x := by ext; simp [fixBits]
    simp [err, he]
  | @insert i I hi ih =>
    let f := fun s x : Cube n => |mu X (fixBits {i} s x) - mu X x|
    have he (s x : Cube n) :
        fixBits {i} (fixBits I x s) (fixBits I s x) = fixBits (insert i I) s x := by
      funext j
      by_cases hj : j = i <;> simp [fixBits, hj, hi]
    rw [Finset.sum_insert hi]
    calc
      _ ≤ (𝔼 s, 𝔼 x, f (fixBits I x s) (fixBits I s x)) + (𝔼 s, err (mu X) I s) := by
        rw [← Finset.expect_add_distrib]
        apply Finset.expect_le_expect
        intro s _
        unfold err
        rw [← Finset.expect_add_distrib]
        apply Finset.expect_le_expect
        intro x _
        unfold f
        rw [he]
        exact abs_sub_le _ _ _
      _ ≤ _ := by
        rw [expect_swapBits]
        have h (s : Cube n) : (𝔼 x, f s x) = bias X i := err_singleton_eq_bias hX i s
        simp_rw [h, Fintype.expect_const]
        exact add_le_add le_rfl ih

end Threewise
