module
public import CrossMany.Root
@[expose] public section
noncomputable section
open Finset
namespace CrossMany

private theorem telescope {ι : Type} [LinearOrder ι] (s : Finset ι)
    (q b : ι → ℝ) (h : ℝ) (hb : ∀ i, b i = 1-h*q i) :
    h * (∑ i ∈ s, q i * ∏ j ∈ s with j < i, b j) = 1-∏ i ∈ s, b i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have eq (i) (hi : i ∈ s) :
        (insert a s).filter (· < i) = s.filter (· < i) := by
      rw [filter_insert, ite_eq_right (ha i hi).not_gt]
    rw [sum_insert hn, prod_insert hn, filter_insert, ite_eq_right (lt_irrefl a),
      filter_true_of_mem ha, sum_congr (s₁ := s) rfl
        (show ∀ i ∈ s, q i * (∏ j ∈ insert a s with j < i, b j) =
          q i * ∏ j ∈ s with j < i, b j from fun i hi => by rw [eq i hi]),
      mul_add, ih, hb a]
    ring

private theorem covariance {ι : Type} [LinearOrder ι] [Fintype ι]
    (q U V : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hu : Antitone U) (hv : Monotone V)
    (eu : ∑ i, q i*U i = 1) (ev : ∑ i, q i*V i = 1) :
    (∑ i, q i) * (∑ i, q i*U i*V i) ≤ 1 := by
  let Q := ∑ i, q i
  let D := ∑ i, q i*U i*V i
  have row (i : ι) : Q * (U i * V i) + D ≤ V i + U i := by
    have a : Q * (U i * V i) + D ≤
        (∑ j, q j * U j)*V i + (∑ j, q j * V j)*U i := by
      unfold Q D
      rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rcases le_total i j with h|h
      · linarith [mul_nonneg (hq j) (mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h)))]
      · linarith [mul_nonneg (hq j) (mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h)))]
    simpa [eu,ev] using a
  have a : Q*D + Q*D ≤ (∑ i, q i*V i) + ∑ i, q i*U i := by
    conv_lhs =>
      lhs
      enter [2]
      unfold D
    conv_lhs => lhs; rw [mul_sum]
    conv_lhs =>
      rhs
      lhs
      unfold Q
    rw [sum_mul]
    rw [ ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (row i) (hq i)]
  rw [eu,ev] at a
  change Q*D ≤ 1
  linarith

theorem B_bound {r : ℕ} {p : Fin r → ℝ} {x : ℝ} (hp : Valid p) (hx : Root p x) :
    (1+drift p)*B p x ≤ 1 := by
  let q := fun i => 1-p i
  let b := fun i => p i+q i*x
  let U := fun i => ∏ j : Fin r with j < i, b j
  let V := fun i => ∏ j : Fin r with i < j, b j
  have hq (i) : 0 < q i := sub_pos.mpr (hp i).2
  have hb (i) : b i = 1-(1-x)*q i := by unfold b q; ring
  have b0 (i) : 0 < b i := add_pos (hp i).1 (mul_pos (hq i) hx.1)
  have b1 (i) : b i ≤ 1 := by rw [hb]; exact sub_le_self _ (mul_pos (sub_pos.mpr hx.2.1) (hq i)).le
  have e : ∏ i, b i = x := hx.2.2
  have norm (f : Fin r → ℝ) (h : (1-x)*(∑ i, q i*f i) = 1-∏ i, b i) :
      ∑ i, q i*f i = 1 := by
    rw [e] at h
    exact mul_left_cancel₀ (sub_pos.mpr hx.2.1).ne' (h.trans (mul_one _).symm)
  have hu : Antitone U := fun _ _ h => prod_le_prod_of_subset_of_le_one₀
    (fun _ hm => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hm).2 h⟩)
    (fun i _ => (b0 i).le) (fun i _ _ => b1 i)
  have hv : Monotone V := fun _ _ h => prod_le_prod_of_subset_of_le_one₀
    (fun _ hm => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt h (mem_filter.mp hm).2⟩)
    (fun i _ => (b0 i).le) (fun i _ _ => b1 i)
  have idB : B p x = ∑ i, q i * U i * V i := by
    apply sum_congr rfl
    intro i _
    have h : U i * V i = ∏ j ∈ univ.erase i, b j := by
      rw [← prod_filter_mul_prod_filter_not (univ.erase i) (· < i)]
      have a : (univ.erase i).filter (· < i) = univ.filter (· < i) := by
        ext j; simp; grind
      have c : (univ.erase i).filter (fun j => ¬j < i) = univ.filter (i < ·) := by
        ext j; simp; grind
      rw [a,c]
    change q i*x/b i = _
    rw [mul_assoc,h,div_eq_iff (b0 i).ne',mul_assoc,prod_erase_mul _ _ (mem_univ i),e]
  rw [idB,drift,add_sub_cancel]
  exact covariance q U V (fun i => (hq i).le) hu hv
    (norm U (telescope univ q b _ hb))
    (norm V (telescope (ι := (Fin r)ᵒᵈ) univ q b _ hb))

theorem actual_upper {r : ℕ} {p : Fin r → ℝ} {x : ℝ} (hp : Valid p) (hx : Root p x)
    (hd : 0 < drift p) (t : ℕ) :
    B p x < 1 ∧ (t+r/(1-x))/(1-B p x) ≤
      (1+drift p)/drift p*(t+r*(1+1/(2*drift p))) := by
  have hb := B_bound hp hx
  have hB : B p x < 1 := by nlinarith
  refine ⟨hB, ?_⟩
  have e : 1/(1-B p x) ≤ (1+drift p)/drift p := by
    rw [div_le_div_iff₀ (sub_pos.mpr hB) hd]
    linarith
  have h := sub_pos.mpr hx.2.1
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul e _ (by positivity) (by positivity)
  rw [div_eq_mul_one_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (root_gap hp hx hd) (by positivity)) _
end CrossMany
