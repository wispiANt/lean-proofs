module

public import Averaging
public import Cut

@[expose] public section

namespace YK3.Averaging
open Finset
noncomputable section

variable {m k q : ℕ}

/-- Parameter value at index i, including the zero-label copy at i = 0. -/
def grid (m i : ℕ) : ℝ := -1 + 2 * (i : ℝ) / m

def label (k m i : ℕ) : ℝ := (1 + grid m i) / k

/-- Weight of the positive copy with index i+1. -/
def weight (k m i : ℕ) : ℝ := price k test (grid m i) - price k test (grid m (i+1))

lemma grid_strict (hm : 0 < m) : StrictMono (grid m) := by
  intro i j hij
  unfold grid
  gcongr

lemma grid_zero (m : ℕ) : grid m 0 = -1 := by simp [grid]

lemma grid_last (hm : 0 < m) : grid m m = 1 := by
  unfold grid
  have h : (m:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ h]
  norm_num

lemma weight_pos (hk : 0 < k) (hm : 0 < m) (i : ℕ) : 0 < weight k m i :=
  sub_pos.mpr (price_strict hk (grid_strict hm (Nat.lt_succ_self i)))

lemma weight_sum (k : ℕ) (hm : 0 < m) : ∑ i ∈ range m, weight k m i = 1 := by
  unfold weight
  rw [sum_range_sub' (fun i => price k test (grid m i)), grid_zero, grid_last hm,
    price_left, price_right, sub_zero]

lemma grid_deleted (hk : 0 < k) (hm : 0 < m) {a : ℕ} (ha : a ≤ m)
    (D : Finset ℕ) (hD : ∀ i, a ≤ i → i < m → i ∈ D) :
    price k test (grid m a) ≤ ∑ i ∈ D, weight k m i :=
  price_tail hk _ (grid_strict hm) ha (grid_last hm) D hD

/-- Summation by parts for the exact fractional charge. -/
lemma charge_reduce (k : ℕ) (hm : 0 < m) :
    (∑ i ∈ range m, weight k m i * label k m (i+1)) =
      2 / ((k:ℝ) * m) * ∑ i ∈ range m, price k test (grid m i) := by
  let f (i : ℕ) := price k test (grid m i) * label k m i
  have hf : (∑ i ∈ range m, (f i - f (i+1))) = 0 := by
    rw [sum_range_sub']
    simp [f,label,grid_zero,grid_last hm,price_right]
  have eq (i : ℕ) : label k m (i+1) = label k m i + 2 / ((k:ℝ) * m) := by
    unfold label grid
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    linarith
  rw [mul_sum, ← sub_zero (∑ i ∈ range m, _), ← hf, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold weight f
  rw [eq]
  linarith

private lemma test_a (x : ℝ) (h : x ≤ -2/3) : test x = -3*x - 3 := by
  unfold test
  rw [abs_of_nonpos (by linarith : 3*x ≤ 0),abs_of_nonpos (by linarith : 2 - -(3*x) ≤ 0)]
  linarith

private lemma test_b (x : ℝ) (h : -2/3 ≤ x) (h' : x ≤ 0) : test x = 1 + 3*x := by
  unfold test
  rw [abs_of_nonpos (by linarith : 3*x ≤ 0),abs_of_nonneg (by linarith : 0 ≤ 2 - -(3*x))]
  linarith

private lemma test_c (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 2/3) : test x = 1 - 3*x := by
  unfold test
  rw [abs_of_nonneg (by linarith : 0 ≤ 3*x),abs_of_nonneg (by linarith : 0 ≤ 2 - 3*x)]
  linarith

private lemma test_d (x : ℝ) (h : 2/3 ≤ x) : test x = 3*x - 3 := by
  unfold test
  rw [abs_of_nonneg (by linarith : 0 ≤ 3*x),abs_of_nonpos (by linarith : 2 - 3*x ≤ 0)]
  linarith

private lemma test_six (x : ℝ) (h : -1 ≤ x) (h' : x ≤ -2/3) :
    test x + (test (x+1/3) + (test (x+1/3+1/3) + (test (x+1/3+1/3+1/3) +
    (test (x+1/3+1/3+1/3+1/3) + test (x+1/3+1/3+1/3+1/3+1/3))))) = -1 := by
  rw [test_a _ h',test_b _ (by linarith) (by linarith),test_b _ (by linarith) (by linarith),
    test_c _ (by linarith) (by linarith),test_c _ (by linarith) (by linarith),test_d _ (by linarith)]
  linarith

lemma grid_test_sum (hq : 0 < q) :
    ∑ i ∈ range (6*q), test (grid (6*q) i) = -(q:ℝ) := by
  have step (i : ℕ) : grid (6*q) (q+i) = grid (6*q) i + 1/3 := by
    unfold grid
    push_cast
    field_simp
    linarith
  have h (i : ℕ) (hi : i ∈ range q) : -1 ≤ grid (6*q) i ∧ grid (6*q) i ≤ -2/3 := by
    have hs := (grid_strict (by omega : 0 < 6*q)).monotone (Nat.zero_le i)
    have ht := grid_strict (by omega : 0 < 6*q) (mem_range.mp hi)
    have hh := step 0
    rw [grid_zero] at hs
    rw [add_zero,grid_zero] at hh
    exact ⟨hs,by linarith⟩
  have eq : range (6*q) = range (q+(q+(q+(q+(q+q))))) := by congr 1; omega
  rw [eq,sum_range_add,sum_range_add,sum_range_add,sum_range_add,sum_range_add]
  simp_rw [← sum_add_distrib,step]
  rw [sum_congr rfl (fun i hi => test_six _ (h i hi).1 (h i hi).2)]
  simp

private lemma indices (n : ℕ) :
    2 * ∑ i ∈ range n, (i:ℝ) = n * ((n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith

lemma grid_sum (hm : 0 < m) :
    ∑ i ∈ range m, grid m i = -1 := by
  unfold grid
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div,← mul_sum,indices,
    mul_div_cancel_left₀ _ (by positivity)]
  linarith

lemma grid_price_sum (k : ℕ) (hm : 0 < m) (hd : 6 ∣ m) :
    ∑ i ∈ range m, price k test (grid m i) =
      ((m:ℝ)+1)/2 - eps k * m/6 := by
  obtain ⟨q,rfl⟩ := hd
  unfold price
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    grid_sum hm,← mul_sum,grid_test_sum (by omega)]
  push_cast
  linarith

/-- The label charge per ordered pair, for every positive
multiple of six. The zero-label copy contributes nothing. -/
theorem grid_charge (hk : 0 < k) (hm : 0 < m) (hd : 6 ∣ m) :
    ∑ i ∈ range m, weight k m i * label k m (i+1) =
      (1/(k:ℝ)) * (1 - eps k/3 + 1/(m:ℝ)) := by
  rw [charge_reduce _ hm,grid_price_sum k hm hd]
  field_simp
  linarith

/-- The positive slack before either finite-size correction. -/
def margin (k : ℕ) (C : ℝ) := 1/2 - C * (1/(k:ℝ)) * (1 - eps k/3)

lemma margin_pos (hk : 0 < k) {C : ℝ} (hC : C < threshold k) : 0 < margin k C := by
  have hp : (0:ℝ) < k := by positivity
  have he : eps k / 3 = 1 / (18 * (2 * (k:ℝ)+1)) := by
    unfold eps
    field_simp
    norm_num
  have hd : 0 < 1 - 1 / (18 * (2 * (k:ℝ)+1)) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold threshold at hC
  rw [lt_div_iff₀ hd] at hC
  unfold margin
  rw [he, sub_pos]
  field_simp at hC ⊢
  linarith

/-- Take at least m+1 vertices. One size condition on the mesh then absorbs
both errors, using the positive margin given by the threshold. -/
theorem grid_gap {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hm : 0 < m) (hd : 6 ∣ m) (hnm : m < Fintype.card V)
    (C : ℝ) (large : C * (1/(k:ℝ)) + (12 * eps k * k * k.choose 2 + eps k) <
      m * margin k C)
    (s d : V → V → ℝ) (diag : ∀ i, s i i = 0)
    (bound : ∀ i j, -1 ≤ s i j ∧ s i j ≤ 1)
    (cycle : ∀ x : Fin k → V, Function.Injective x → total s x ≤ 0)
    (cost : ∀ i j, i ≠ j → price k test (s i j) ≤ d i j) :
    C * (∑ i ∈ range m, weight k m i * label k m (i+1)) <
      (∑ i, ∑ j ∈ univ.erase i, d i j) / ((Fintype.card V : ℝ) * (Fintype.card V - (1:ℝ))) := by
  apply lt_of_lt_of_le _ (test_deleted_cost s hk hn diag bound cycle d cost)
  rw [grid_charge (by omega) hm hd]
  have hmn : (m:ℝ) ≤ Fintype.card V - (1:ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hnm
  have he : 0 < eps k := by unfold eps; positivity
  let A := 12 * eps k * k * k.choose 2 + eps k
  have ha : A / (Fintype.card V - (1:ℝ)) ≤ A / (m:ℝ) :=
    div_le_div_of_nonneg_left (by unfold A; positivity) (by positivity) hmn
  apply lt_of_lt_of_le _ (sub_le_sub_left ha (1/2))
  have ht : (C * (1/(k:ℝ)) + A) / m < margin k C := by
    rw [div_lt_iff₀ (by positivity),mul_comm (margin k C)]
    exact large
  unfold margin at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith


lemma choose_mesh (hk : 3 ≤ k) {C : ℝ} (hc : C < threshold k) :
    ∃ m : ℕ, 0 < m ∧ 6 ∣ m ∧ C * (1/(k:ℝ)) + (12 * eps k * k * k.choose 2 + eps k) <
      m * margin k C := by
  let a := C * (1/(k:ℝ)) + (12 * eps k * k * k.choose 2 + eps k)
  have hp := margin_pos (by omega : 0 < k) hc
  obtain ⟨n,hn⟩ := Cut.largeNat (a / margin k C)
  refine ⟨6*(n+1),by omega,dvd_mul_right _ _,?_⟩
  have h : (n:ℝ) ≤ ((6 * (n+1) : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 6*(n+1) by omega)
  exact (div_lt_iff₀ hp).mp (hn.trans_le h)

/-- If zero copies survive, maximizing the surviving index separately on each
ordered pair gives the strict global gap. D stores positive deletions shifted
down by one. Every choice of indices on an injective cycle is tested. -/
theorem surviving_gap {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hm : 0 < m) (hd : 6 ∣ m) (hnm : m < Fintype.card V)
    (C : ℝ) (large : C * (1/(k:ℝ)) + (12 * eps k * k * k.choose 2 + eps k) <
      m * margin k C)
    (D : V → V → Finset ℕ)
    (cover : ∀ z : Fin k → V, Function.Injective z → ∀ a : Fin k → ℕ,
      (∀ i, a i ≤ m ∧ (a i = 0 ∨ a i - 1 ∉ D (z i) (z (finRotate k i)))) →
      (∑ i, label k m (a i)) < 1) :
    C * (∑ i ∈ range m, weight k m i * label k m (i+1)) <
      (∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ D i j, weight k m l) /
      ((Fintype.card V : ℝ) * (Fintype.card V - (1:ℝ))) := by
  let left (u v : V) := (range (m+1)).filter fun a => a = 0 ∨ a-1 ∉ D u v
  have hne (u v) : (left u v).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
  let a (u v) := (left u v).max' (hne u v)
  have ha (u v) : a u v ≤ m ∧ (a u v = 0 ∨ a u v-1 ∉ D u v) := by
    obtain ⟨h,h'⟩ := mem_filter.mp ((left u v).max'_mem (hne u v))
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h),h'⟩
  let s (u v : V) := if u = v then (0:ℝ) else grid m (a u v)
  have bound (u v) : -1 ≤ s u v ∧ s u v ≤ 1 := by
    unfold s
    split
    · norm_num
    rw [← grid_zero m, ← grid_last hm]
    exact ⟨(grid_strict hm).monotone (Nat.zero_le _),(grid_strict hm).monotone (ha u v).1⟩
  refine grid_gap hk hn hm hd hnm C large s (fun i j => ∑ l ∈ D i j, weight k m l)
    (by simp [s]) bound ?_ ?_
  · intro z hz
    have h := cover z hz (fun i => a (z i) (z (finRotate k i))) (fun _ => ha _ _)
    unfold label at h
    rw [← sum_div,div_lt_iff₀ (by positivity),sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
    have ne (i : Fin k) : z i ≠ z (finRotate k i) := hz.ne (rotate_ne hk i)
    simp only [total, s, ne, ↓reduceIte]
    linarith
  · intro u v huv
    simp only [s,huv,↓reduceIte]
    apply grid_deleted (by omega) hm (ha u v).1
    intro i hi him
    by_contra h
    have he : i+1 ∈ left u v :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr (by simpa using h)⟩
    have : i+1 ≤ a u v := le_max' _ _ he
    omega

end
end YK3.Averaging
