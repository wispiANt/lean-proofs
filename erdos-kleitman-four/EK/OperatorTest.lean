module

public import EK.Operator

@[expose] public section


open Finset EMC EMC.Spec
noncomputable section
namespace EK.Operator

variable {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}

theorem dot_sq {β : Type*} (A : Finset β) (f g : β → ℝ) :
    dot A f g ^ 2 ≤ dot A f f * dot A g g := by
  unfold dot avg
  rw [div_pow, div_mul_div_comm, sq (A.card : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq A f g

theorem const_dot {β : Type*} (A : Finset β) (c : ℝ) (g : β → ℝ) :
    dot A (fun _ => c) g = c * avg A g := avg_mul_left A c g

theorem ind_dot (A F : Finset (Finset α)) :
    dot A (ind F) (ind F) = avg A (ind F) := by
  apply avg_congr
  intro X _
  simp [ind]

theorem centered_ind (A F : Finset (Finset α)) (hA : A.Nonempty) {h : ℝ}
    (hh : avg A (ind F) = h) :
    dot A (fun x => ind F x - h) (fun x => ind F x - h) ≤ h := by
  rw [sub, comm, sub, comm A (fun _ => h) (fun x => ind F x - h), sub, ind_dot, hh]
  simp only [dot, avg_mul_left, avg_mul_right, avg_const hA, hh]
  nlinarith [sq_nonneg h]

theorem mix_mean {l : ℕ} (hl : l ≤ k) (hs : 2*k < s.card) (g : Finset α → ℝ) :
    avg (layer l s) (mix k k s g) =
      (1 + MixedScalar.shift s.card k) * avg (layer k s) g := by
  unfold mix K
  rw [avg_add, avg_mul_left, avg_disj_marginal s l k (by omega),
    avg_disj_marginal s l (s.card-k) (by omega),
    avg_disj_marginal s (s.card-k) k (by omega)]
  ring

set_option maxHeartbeats 600000 in
/-- A partition lower bound on the missing sets disjoint from each
present small set implies the density test. The inclusion term is
nonnegative, so the test remains valid without assuming upward closure. -/
theorem gap_three_test (hk : 4 ≤ k) (hs : s.card = 4*k+1)
    (F G : Finset (Finset α)) {h b : ℝ}
    (hh : avg (layer (k-2) s) (ind F) = h)
    (hb : avg (layer (k+1) s) (ind G) = b)
    (hp : ∀ X ∈ layer (k-2) s, X ∈ F → 1/3 ≤ avg (layer (k+1) (s \ X)) (ind G)) :
    h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : 0 ≤ h := by rw [← hh, ← ind_dot]; apply nonneg
  have b₀ : 0 ≤ b := by rw [← hb, ← ind_dot]; apply nonneg
  have hs' : 2*(k+1) < s.card := by omega
  have hl : k-2 ≤ k+1 := by omega
  have ha : (layer (k-2) s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hn : (s.card : ℝ) = 4*(k:ℝ)+1 := by rw [hs]; push_cast; rfl
  have hx : 0 ≤ (s.card : ℝ) - (k+1 : ℕ) - 1 := by push_cast; linarith
  have hy : 0 < (s.card : ℝ) - (k+1 : ℕ) := by linarith
  have hz : 0 ≤ ((k+1 : ℕ):ℝ) - 1 := by push_cast; linarith
  have hq : 0 ≤ MixedScalar.q s.card (k+1 : ℕ) :=
    div_nonneg (by positivity) hy.le
  have hA : 0 ≤ MixedScalar.shift s.card (k+1 : ℕ) := by
    unfold MixedScalar.shift MixedScalar.q₂
    apply div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hq _)) (by norm_num)
    apply (div_le_one (by push_cast; linarith)).mpr
    push_cast
    linarith
  have hB : 0 ≤ MixedScalar.bound s.card (k-2 : ℕ) (k+1 : ℕ) := by
    unfold MixedScalar.bound MixedScalar.radius MixedScalar.q₂
    exact mul_nonneg (div_nonneg (add_nonneg hq (mul_nonneg hq (div_nonneg hz hx)))
      (by norm_num)) (Real.sqrt_nonneg _)
  have hp' : h * (1/3) ≤ dot (layer (k-2) s) (mix (k+1) (k+1) s (ind G)) (ind F) := by
    rw [← hh, ← avg_mul_right]
    apply avg_mono
    intro X hX
    by_cases hu : X ∈ F
    · rw [show ind F X = 1 by simp [ind, hu], one_mul, mul_one]
      refine (hp X hX hu).trans (le_add_of_nonneg_right (mul_nonneg hA ?_))
      unfold K avg
      refine div_nonneg (sum_nonneg fun Y _ => div_nonneg (sum_nonneg fun Z _ => ?_) (by positivity)) (by positivity)
      unfold ind
      split <;> norm_num
    rw [show ind F X = 0 by simp [ind, hu], zero_mul, mul_zero]
  let f := fun X => ind F X - h
  have hf : avg (layer (k-2) s) f = 0 := by
    unfold f
    rw [avg_sub, hh, avg_const ha, sub_self]
  have ht := mix_psd hl hs' f hf
  let v := mix (k+1) (k-2) s f
  have hv : dot (layer (k+1) s) v v ≤ MixedScalar.bound s.card (k-2 : ℕ) (k+1 : ℕ)^2 * h :=
    ht.trans (mul_le_mul_of_nonneg_left (centered_ind _ _ ha hh) (sq_nonneg _))
  have hu := dot_sq (layer (k+1) s) v (ind G)
  rw [ind_dot, hb] at hu
  have hu' : dot (layer (k+1) s) v (ind G) ≤
      MixedScalar.bound s.card (k-2 : ℕ) (k+1 : ℕ) * Real.sqrt (h*b) := by
    apply le_of_sq_le_sq _ (mul_nonneg hB (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg h₀ b₀), ← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_right hv b₀)
  unfold v f at hu'
  rw [← adj_mix, comm, sub, comm _ (ind F), const_dot,
    mix_mean hl hs', hb] at hu'
  rw [hn, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hu'
  apply MixedScalar.gap_test hk' h₀ b₀
  linarith only [hu', hp']

end EK.Operator
