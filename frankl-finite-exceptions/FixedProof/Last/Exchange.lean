module

public import FixedProof.Last.CrossAvg

@[expose] public section

/-! Lemma 25 (one exchange), and the variance of linear functions of a uniform set. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

theorem swap_mem {x y : Fin n} (h : x.val < m ↔ y.val < m) : Equiv.swap x y ∈ sides n m := fun z => by
  rcases eq_or_ne z x with rfl | hx
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne z y with rfl | hy
  · rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem side_iff {I : Finset (Fin n)} (hI : IsSide n m I) {x y : Fin n} (hx : x ∈ I) : y ∈ I ↔ (x.val < m ↔ y.val < m) := by
  rcases hI with rfl | rfl <;> simp only [mem_compl, mem_inside] at hx ⊢ <;> tauto

theorem side_apply {I : Finset (Fin n)} (hI : IsSide n m I) {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) {x : Fin n} :
    σ x ∈ I ↔ x ∈ I := by
  rcases hI with rfl | rfl <;> simp only [mem_compl, mem_inside, h x]

/-- sums over a side are invariant -/
theorem sum_side {I : Finset (Fin n)} (hI : IsSide n m I) {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) (g : Fin n → ℝ) :
    ∑ x ∈ I, g (σ x) = ∑ x ∈ I, g x :=
  sum_equiv σ (fun _ => (side_apply hI h).symm) fun _ _ => rfl

theorem lin_smul (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : lin c (σ • A) = ∑ x ∈ A, c (σ x) := by
  unfold lin; rw [smul_eq, sum_image fun _ _ _ _ e => σ.injective e]

/-- one label -/
theorem avg_point {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) (g : Fin n → ℝ) :
    I.card * avg n m (fun σ => g (σ x)) = ∑ y ∈ I, g y := by
  have h : ∀ y ∈ I, avg n m (fun σ => g (σ y)) = avg n m (fun σ => g (σ x)) := fun y hy => by
    rw [← avg_mul_right (swap_mem ((side_iff hI hx).mp hy)) fun σ => g (σ x)]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h, ← avg_sum, ← avg_const (n := n) (m := m) (∑ y ∈ I, g y)]
  exact avg_congr fun σ hσ => sum_side hI hσ g

/-- two labels of the same side, one factor centred -/
theorem avg_two {I : Finset (Fin n)} (hI : IsSide n m I) {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y)
    {c c' : Fin n → ℝ} (hc' : ∑ z ∈ I, c' z = 0) :
    I.card * (I.card - 1) * avg n m (fun σ => c (σ x) * c' (σ y)) = -∑ z ∈ I, c z * c' z := by
  have h : ∀ z ∈ I.erase x, avg n m (fun σ => c (σ x) * c' (σ z)) = avg n m (fun σ => c (σ x) * c' (σ y)) := fun z hz => by
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    rw [← avg_mul_right (swap_mem ((side_iff hI hy).mp hz)) fun σ => c (σ x) * c' (σ y)]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hzx.symm]
  have h1 : ((I.erase x).card : ℝ) = I.card - 1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]; push_cast; ring
  have h2 : (I.card - 1 : ℝ) * avg n m (fun σ => c (σ x) * c' (σ y)) = -avg n m (fun σ => c (σ x) * c' (σ x)) := by
    rw [← h1, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h, eq_neg_iff_add_eq_zero, add_comm,
      add_sum_erase I (fun z => avg n m fun σ => c (σ x) * c' (σ z)) hx, ← avg_sum, ← avg_const (n := n) (m := m) 0]
    refine avg_congr fun σ hσ => ?_
    rw [← mul_sum, sum_side hI hσ, hc', mul_zero]
  rw [mul_assoc, h2, mul_neg, avg_point hI hx fun z => c z * c' z]

/-- labels of different sides are independent -/
theorem avg_cross {J : Finset (Fin n)} (hJ : IsSide n m J) {x y : Fin n} (hy : y ∈ J) (hx : x ∉ J)
    {c c' : Fin n → ℝ} (hc' : ∑ z ∈ J, c' z = 0) : avg n m (fun σ => c (σ x) * c' (σ y)) = 0 := by
  have h : ∀ z ∈ J, avg n m (fun σ => c (σ x) * c' (σ z)) = avg n m (fun σ => c (σ x) * c' (σ y)) := fun z hz => by
    have hzx : x ≠ z := fun e => hx (e ▸ hz)
    have hxy : x ≠ y := fun e => hx (e ▸ hy)
    rw [← avg_mul_right (swap_mem ((side_iff hJ hy).mp hz)) fun σ => c (σ x) * c' (σ y)]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hzx]
  have h2 : (J.card : ℝ) * avg n m (fun σ => c (σ x) * c' (σ y)) = 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h, ← avg_sum, ← avg_const (n := n) (m := m) 0]
    refine avg_congr fun σ hσ => ?_
    rw [← mul_sum, sum_side hJ hσ, hc', mul_zero]
  have : (0 : ℝ) < J.card := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
  exact (mul_eq_zero.mp h2).resolve_left this.ne'

/-- covariance of two centred linear functions of a uniform subset of a side -/
theorem cov_side {I : Finset (Fin n)} (hI : IsSide n m I) {A : Finset (Fin n)} (hA : A ⊆ I) {c c' : Fin n → ℝ}
    (hc' : ∑ z ∈ I, c' z = 0) :
    I.card * (I.card - 1) * avg n m (fun σ => lin c (σ • A) * lin c' (σ • A)) =
      A.card * (I.card - A.card) * ∑ z ∈ I, c z * c' z := by
  simp only [lin_smul, sum_mul_sum, avg_sum]
  rw [mul_sum]
  have h : ∀ x ∈ A, (I.card : ℝ) * (I.card - 1) * ∑ y ∈ A, avg n m (fun σ => c (σ x) * c' (σ y)) =
      (I.card - A.card) * ∑ z ∈ I, c z * c' z := fun x hx => by
    rw [← add_sum_erase _ _ hx, mul_add, mul_sum, sum_congr rfl fun y hy =>
      avg_two hI (hA hx) (hA (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm hc', sum_const, nsmul_eq_mul,
      card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]
    have := avg_point hI (hA hx) fun z => c z * c' z
    rw [mul_comm (I.card : ℝ), mul_assoc, this]; push_cast; ring
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]; ring

/-! ## One exchange -/

/-- `f` does not decrease when a label of the side is replaced by a larger one -/
def Up (I : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ X : Finset (Fin n), ∀ x ∈ I, ∀ y ∈ I, x < y → x ∈ X → y ∉ X → f X ≤ f (Equiv.swap x y • X)

theorem swap_smul {X : Finset (Fin n)} {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) :
    Equiv.swap x y • X = insert y (X.erase x) := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  ext z; rw [mem_smul_iff, Equiv.swap_inv, mem_insert, mem_erase]
  rcases eq_or_ne z x with rfl | hzx
  · rw [Equiv.swap_apply_left]; simp [hy, hxy]
  rcases eq_or_ne z y with rfl | hzy
  · rw [Equiv.swap_apply_right]; simp [hx]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; simp [hzx, hzy]

theorem swap_smul_same {X : Finset (Fin n)} {x y : Fin n} (h : x ∈ X ↔ y ∈ X) : Equiv.swap x y • X = X := by
  ext z; rw [mem_smul_iff, Equiv.swap_inv]
  rcases eq_or_ne z x with rfl | hzx
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne z y with rfl | hzy
  · rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem Shifted.up {F : Finset (Finset (Fin n))} (hF : Shifted F) (I : Finset (Fin n)) : Up I (ind F) := by
  intro X x _ y _ hxy hx hy
  rw [swap_smul hx hy]; unfold ind
  split
  · next h => rw [ite_eq_left (hF X h x y hxy hx hy)]
  · split <;> norm_num

/-- the sign of `v - u` -/
def sg (u v : Fin n) : ℝ := if u < v then 1 else if v < u then -1 else 0

theorem sg_abs (u v : Fin n) : |sg u v| ≤ 1 := by unfold sg; split <;> [skip; split] <;> norm_num
theorem sg_anti (u v : Fin n) : sg v u = -sg u v := by
  unfold sg; rcases lt_trichotomy u v with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- the indicator of a label -/
def on (x : Fin n) (X : Finset (Fin n)) : ℝ := if x ∈ X then 1 else 0

theorem up_abs {I : Finset (Fin n)} {f : Finset (Fin n) → ℝ} (hf : Up I f) (X : Finset (Fin n)) {u v : Fin n} (hu : u ∈ I)
    (hv : v ∈ I) : |f (Equiv.swap u v • X) - f X| = sg u v * (f (Equiv.swap u v • X) - f X) * (on u X - on v X) := by
  by_cases h : u ∈ X ↔ v ∈ X
  · rw [swap_smul_same h]; simp
  have key : ∀ u v : Fin n, u ∈ I → v ∈ I → u ∈ X → v ∉ X →
      |f (Equiv.swap u v • X) - f X| = sg u v * (f (Equiv.swap u v • X) - f X) * (on u X - on v X) := fun u v hu hv h1 h2 => by
    have e1 : on u X = 1 := ite_eq_left h1
    have e2 : on v X = 0 := ite_eq_right h2
    rw [e1, e2]
    rcases lt_trichotomy u v with h | h | h
    · have := hf X u hu v hv h h1 h2
      rw [abs_of_nonneg (by linarith)]; simp [sg, h]
    · exact absurd (h ▸ h1) h2
    · have hs : Equiv.swap v u • (Equiv.swap u v • X) = X := by
        rw [Equiv.swap_comm v u, ← mul_smul, Equiv.swap_mul_self, one_smul]
      have := hf (Equiv.swap u v • X) v hv u hu h (by rw [swap_smul h1 h2]; exact mem_insert_self _ _) (by
        rw [swap_smul h1 h2, mem_insert, mem_erase]; push Not; exact ⟨h.ne', fun h => absurd rfl h⟩)
      rw [hs] at this
      rw [abs_of_nonpos (by linarith)]; simp [sg, h, h.not_gt]
  by_cases h1 : u ∈ X
  · exact key u v hu hv h1 (by tauto)
  · have := key v u hv hu (by tauto) h1
    rw [Equiv.swap_comm v u, sg_anti u v] at this
    rw [this]; ring

/-- a uniform exchange: the sum over all pairs of labels of the side -/
theorem pairs_le {I : Finset (Fin n)} (hI : IsSide n m I) {f : Finset (Fin n) → ℝ} (hf : Up I f)
    (h01 : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (A : Finset (Fin n)) :
    avg n m (fun σ => ∑ u ∈ I, ∑ v ∈ I, |f (Equiv.swap u v • σ • A) - f (σ • A)|) ≤
      4 * avg n m (fun σ => |∑ v ∈ I, (∑ u ∈ I, sg u v) * on v (σ • A)|) := by
  have h1 : ∀ u ∈ I, ∀ v ∈ I, avg n m (fun σ => |f (Equiv.swap u v • σ • A) - f (σ • A)|) =
      avg n m (fun σ => 2 * (f (σ • A) * (sg u v * (on v (σ • A) - on u (σ • A))))) := fun u hu v hv => by
    have hs : Equiv.swap u v ∈ sides n m := swap_mem ((side_iff hI hu).mp hv)
    have e1 : avg n m (fun σ => sg u v * f (Equiv.swap u v • σ • A) * (on u (σ • A) - on v (σ • A))) =
        avg n m (fun σ => sg u v * f (σ • A) * (on v (σ • A) - on u (σ • A))) := by
      rw [← avg_mul_left hs fun σ => sg u v * f (σ • A) * (on v (σ • A) - on u (σ • A))]
      refine avg_congr fun σ _ => ?_
      have o : ∀ a b : Fin n, on a ((Equiv.swap a b * σ) • A) = on b (σ • A) := fun a b => by
        have : a ∈ (Equiv.swap a b * σ) • A ↔ b ∈ σ • A := by
          rw [mul_smul, mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_left]
        simp only [on, this]
      have o2 : on v ((Equiv.swap u v * σ) • A) = on u (σ • A) := by rw [Equiv.swap_comm]; exact o v u
      rw [o u v, o2, mul_smul]
    calc _ = avg n m (fun σ => sg u v * f (Equiv.swap u v • σ • A) * (on u (σ • A) - on v (σ • A)) -
          sg u v * f (σ • A) * (on u (σ • A) - on v (σ • A))) := avg_congr fun σ _ => by rw [up_abs hf _ hu hv]; ring
      _ = _ := by
        rw [avg_sub, e1, ← avg_sub]; exact avg_congr fun σ _ => by ring
  simp only [avg_sum]
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => h1 u hu v hv]
  simp only [← avg_sum]
  rw [← avg_mul]
  refine avg_mono fun σ _ => ?_
  set X := σ • A
  have e : ∑ u ∈ I, ∑ v ∈ I, 2 * (f X * (sg u v * (on v X - on u X))) = 4 * (f X * ∑ v ∈ I, (∑ u ∈ I, sg u v) * on v X) := by
    have a1 : ∑ u ∈ I, ∑ v ∈ I, sg u v * on v X = ∑ v ∈ I, (∑ u ∈ I, sg u v) * on v X := by
      rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [sum_mul]
    have a2 : ∑ u ∈ I, ∑ v ∈ I, sg u v * on u X = -∑ v ∈ I, (∑ u ∈ I, sg u v) * on v X := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun v _ => by rw [sg_anti u v]; ring
    have a3 : ∑ u ∈ I, ∑ v ∈ I, 2 * (f X * (sg u v * (on v X - on u X))) =
        2 * f X * (∑ u ∈ I, ∑ v ∈ I, sg u v * on v X - ∑ u ∈ I, ∑ v ∈ I, sg u v * on u X) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [a3, a1, a2]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc f X * _ ≤ f X * |∑ v ∈ I, (∑ u ∈ I, sg u v) * on v X| := mul_le_mul_of_nonneg_left (le_abs_self _) (h01 X).1
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (h01 X).2

end Last
