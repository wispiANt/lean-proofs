module

public import FixedProof.LargeT.Template

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m v j : ℕ} {ρ a b w : ℝ} {A J : Finset ℕ}

/-- counting with a tilt at `v` -/
theorem count_tilt (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w →
    ∀ v ≤ n, ∀ q : ℝ, (n:ℝ) + 1 ≤ q * (n - v + 1) → ∀ Q ⊆ Cn n d, ∀ y : ℝ, (∀ A ∈ Q, (r:ℝ) * sz v A - v + t ≤ y) →
    (Q.card : ℝ) ≤ unit n t d ρ b * (C * √q * Real.exp (Real.log ρ * y)) := by
  obtain ⟨C, hC, h⟩ := row_bound r hc
  refine ⟨C, hC, fun n t d ρ a b w P v hv q hq Q hQ y hy => ?_⟩
  have h1 := h n t d ρ a b w P v v le_rfl hv 0 0 (by simp) (by simp) q hq
  simp only [zero_mul, add_zero, Real.exp_zero, mul_zero, sub_self] at h1
  norm_num at h1
  have h2 := P.count_one hv Q hQ (fun _ => Real.exp (Real.log ρ * y)) (fun _ => (Real.exp_pos _).le) fun A hA =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hy A hA) P.l0.le)
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ P.unit_pos.le)
  have e : rowE n d a b v (fun _ => Real.exp (Real.log ρ * y)) =
      rowE n d a b v (fun _ => 1) * Real.exp (Real.log ρ * y) := by
    unfold rowE; rw [mul_assoc, sum_mul]; congr 1
    exact sum_congr rfl fun A _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- the sets with trace `J` below `m` -/
def fib (n d m : ℕ) (J : Finset ℕ) : Finset (Finset ℕ) := (Cn n d).filter fun A => A ∩ range m = J

theorem mem_fib : A ∈ fib n d m J ↔ A ∈ Cn n d ∧ A ∩ range m = J := mem_filter

theorem fib_card (hm : m ≤ n) (hJ : J ⊆ range m) (hd : J.card ≤ d) :
    (fib n d m J).card = (n - m).choose (d - J.card) := by
  rw [← Nat.card_Ico m n, ← card_powersetCard]
  have hdis : ∀ B ⊆ Ico m n, Disjoint J B := fun B hB => (range_disj m n).mono hJ hB
  refine card_nbij' (fun A => A ∩ Ico m n) (fun B => J ∪ B) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_fib.mp hA
    refine mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩
    change (A ∩ Ico m n).card = _
    have h3 := sz_add hm A
    rw [sz_top h1] at h3
    unfold sz at h3; rw [h2] at h3; omega
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    refine mem_fib.mpr ⟨mem_Cn.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [range_split hm]; exact union_subset_union hJ h1
    · rw [card_union_of_disjoint (hdis B h1), h2]; omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr hJ,
        disjoint_iff_inter_eq_empty.mp ((range_disj m n).symm.mono_left h1), union_empty]
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_fib.mp hA
    change J ∪ A ∩ Ico m n = A
    rw [← h2, ← inter_union_distrib_left, ← range_split hm, inter_eq_left.mpr (mem_Cn.mp h1).1]
  · intro B hB
    have h1 := (mem_powersetCard.mp hB).1
    change (J ∪ B) ∩ Ico m n = B
    rw [union_inter_distrib_right, inter_eq_left.mpr h1,
      disjoint_iff_inter_eq_empty.mp ((range_disj m n).mono_left hJ), empty_union]

theorem fib_le (hA : A ∈ fib n d m J) : J.card ≤ d := by
  obtain ⟨h1, h2⟩ := mem_fib.mp hA
  rw [← h2]; exact sz_le_card h1

theorem trace_succ (m : ℕ) (A : Finset ℕ) :
    A ∩ range (m+1) = if m ∈ A then insert m (A ∩ range m) else A ∩ range m := by
  split <;> ext x <;> simp only [mem_inter, mem_range, mem_insert] <;> grind

theorem fib_avoid (hJ : J ⊆ range m) : (fib n d m J).filter (fun A => m ∉ A) = fib n d (m+1) J := by
  ext A
  simp only [mem_filter, mem_fib, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [trace_succ]
  constructor
  · rintro ⟨h1, h2⟩; simpa [h2] using h1
  · intro h
    split at h
    · next hm =>
      have : m ∈ J := h ▸ mem_insert_self _ _
      have := mem_range.mp (hJ this); omega
    · next hm => exact ⟨h, hm⟩

/-- the share of the sets with a given trace that contain the next label -/
theorem fib_share (hm : m < n) (hJ : J ⊆ range m) :
    (((fib n d m J).filter fun A => m ∈ A).card : ℝ) * (n - m) = (d - J.card) * (fib n d m J).card := by
  by_cases hd : J.card ≤ d
  swap
  · have : fib n d m J = ∅ := eq_empty_of_forall_notMem fun A hA => hd (fib_le hA)
    simp [this]
  have h1 : (fib n d m J).card = ((fib n d m J).filter fun A => m ∈ A).card + (fib n d (m+1) J).card := by
    rw [← fib_avoid hJ]; exact (card_filter_add_card_filter_not _).symm
  have h2 := fib_card hm.le hJ hd
  have h3 := fib_card (n := n) (d := d) (m := m+1) hm (hJ.trans (range_subset_range.mpr (by omega))) hd
  obtain ⟨N, hN⟩ : ∃ N, n = m + 1 + N := ⟨n - (m+1), by omega⟩
  obtain ⟨e, he⟩ : ∃ e, d = J.card + e := ⟨d - J.card, by omega⟩
  rw [show n - m = N + 1 by omega, show d - J.card = e by omega] at h2
  rw [show n - (m+1) = N by omega, show d - J.card = e by omega] at h3
  have hc : (N.choose e : ℝ) * (N + 1) = (N + 1).choose e * (N + 1 - e) := by
    by_cases hle : e ≤ N + 1
    · have := Nat.choose_mul_succ_eq N e
      have h4 : ((N.choose e * (N + 1) : ℕ) : ℝ) = (((N+1).choose e * (N + 1 - e) : ℕ) : ℝ) := by rw [this]
      push_cast [Nat.cast_sub hle] at h4; exact h4
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < e), Nat.choose_eq_zero_of_lt (by omega : N + 1 < e)]; simp
  have h1' : ((fib n d m J).card : ℝ) = ((fib n d m J).filter fun A => m ∈ A).card + (fib n d (m+1) J).card := by
    exact_mod_cast h1
  rw [h2, h3] at h1'
  generalize ((fib n d m J).filter fun A => m ∈ A).card = X at h1' ⊢
  rw [h2, hN, he]
  push_cast
  linear_combination (-(N:ℝ) - 1) * h1' - hc

/-- a set of `d`-sets that is determined by the trace below `m` -/
theorem sum_fib {W : Finset (Finset ℕ)} (hW : W ⊆ Cn n d) (f : Finset ℕ → ℝ)
    (hd : ∀ A ∈ W, ∀ B ∈ Cn n d, B ∩ range m = A ∩ range m → B ∈ W) :
    ∑ A ∈ W, f A = ∑ J ∈ W.image (· ∩ range m), ∑ A ∈ fib n d m J, f A := by
  rw [← sum_fiberwise_of_maps_to (g := (· ∩ range m)) (t := W.image (· ∩ range m))
    (fun A hA => mem_image_of_mem _ hA)]
  refine sum_congr rfl fun J hJ => sum_congr ?_ fun _ _ => rfl
  obtain ⟨A₀, hA₀, e⟩ := mem_image.mp hJ
  ext A
  simp only [mem_filter, mem_fib]
  exact ⟨fun h => ⟨hW h.1, h.2⟩, fun h => ⟨hd A₀ hA₀ A h.1 (h.2.trans e.symm), h.2⟩⟩

/-- share of the next label, for a trace-determined set with nearly constant trace sizes -/
theorem share_near (hm : m < n) {W : Finset (Finset ℕ)} (hW : W ⊆ Cn n d)
    (hd : ∀ A ∈ W, ∀ B ∈ Cn n d, B ∩ range m = A ∩ range m → B ∈ W) {x y : ℝ}
    (h : ∀ A ∈ W, |((d:ℝ) - sz m A) / (n - m) - x| ≤ y) :
    |((W.filter fun A => m ∈ A).card : ℝ) - x * W.card| ≤ y * W.card := by
  have hnm : (0:ℝ) < n - m := by have : (m:ℝ) < n := by exact_mod_cast hm
                                 linarith
  have e1 : ((W.filter fun A => m ∈ A).card : ℝ) - x * W.card = ∑ A ∈ W, ((if m ∈ A then (1:ℝ) else 0) - x) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_filter]; push_cast; ring
  have e2 : y * W.card = ∑ A ∈ W, y := by rw [sum_const, nsmul_eq_mul]; ring
  rw [e1, e2, sum_fib hW _ hd, sum_fib hW _ hd]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  obtain ⟨A₀, hA₀, e⟩ := mem_image.mp hJ
  have hJm : J ⊆ range m := by rw [← e]; exact inter_subset_right
  have h1 := h A₀ hA₀
  have h2 : (sz m A₀ : ℝ) = J.card := by unfold sz; rw [e]
  have h3 := fib_share (n := n) (d := d) hm hJm
  rw [h2] at h1
  have h4 : ∑ A ∈ fib n d m J, ((if m ∈ A then (1:ℝ) else 0) - x) =
      (((d:ℝ) - J.card) / (n - m) - x) * (fib n d m J).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ∑ A ∈ fib n d m J, (if m ∈ A then (1:ℝ) else 0) = ((fib n d m J).filter fun A => m ∈ A).card := by
      rw [card_filter]; push_cast; rfl
    rw [this, sub_mul, div_mul_eq_mul_div, ← h3]; field_simp
  rw [h4, abs_mul, Nat.abs_cast, sum_const, nsmul_eq_mul, mul_comm _ y]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end LargeT
