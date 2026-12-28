module

public import BoundProof.First45.Rates
public import BoundProof.First45.Errors
public import BoundProof.First45.OneClass

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem avg_mem1 {S : Finset ℕ} {i a : ℕ} (hi : i ∈ S) (ha : a ≤ S.card) : avg S a (fun A => ind (i ∈ A)) ≤ (a:ℝ)/S.card := by
  classical
  have h0 : (0:ℝ) < S.card.choose a := choose_pos' ha
  unfold avg
  rw [div_le_iff₀ h0]
  have h1 : ∑ A ∈ S.powersetCard a, ind (i ∈ A) = (((S.powersetCard a).filter fun A => i ∈ A).card : ℝ) := by
    rw [card_filter]; push_cast; exact sum_congr rfl fun A _ => by unfold ind; split_ifs <;> rfl
  rw [h1]
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    have : ((S.powersetCard 0).filter fun A => i ∈ A) = ∅ := by simp
    rw [this]; simp
  · have h2 := prob_many (S := S) (T := {i}) (i := 1) (singleton_subset_iff.mpr hi) ha h
    have h3 : ((S.powersetCard a).filter fun A => i ∈ A) = (S.powersetCard a).filter fun A => 1 ≤ (A ∩ {i}).card := by
      refine filter_congr fun A _ => ?_
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
      constructor
      · intro h; exact ⟨i, by simp [h]⟩
      · rintro ⟨x, hx⟩; obtain ⟨h1, h2⟩ := mem_inter.mp hx; rwa [mem_singleton.mp h2] at h1
    rw [h3]
    refine h2.trans (le_of_eq ?_)
    simp; ring

variable {r t n N d J : ℕ}

theorem rank_mem (hr : 0 < r) (hN : N + t = n) {j : ℕ} (hj : r*j < N) (hjd : j ≤ d) (hP : d - j ≤ N - r*j) {B' : ℝ} (hB1 : 1 ≤ B')
    (hB : (r:ℝ)*((d:ℝ)-j) ≤ B'*(N-r*j)) (i : ℕ) :
    (((rk n d (N-r*j) j).filter fun X => i ∈ X).card : ℝ) ≤ B'/r * Wt r t N d j := by
  classical
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hjd
  have hPn : N - r*j ≤ n := by omega
  have hnP : n - (N - r*j) = t + r*j := by omega
  have ha : j ≤ n - (N-r*j) := by rw [hnP]; have := Nat.le_mul_of_pos_left j hr; omega
  have hg : g ≤ N - r*j := by omega
  have hcard : ((rk n (j+g) (N-r*j) j).card : ℝ) = Wt r t N (j+g) j := by
    rw [card_rk hPn, hnP, Wt, Nat.add_sub_cancel_left]; push_cast; rfl
  have hPR : ((N-r*j:ℕ):ℝ) = N - r*j := by rw [Nat.cast_sub hj.le]; push_cast; ring
  have hP0 : (0:ℝ) < (N-r*j:ℕ) := by exact_mod_cast (by omega : 0 < N - r*j)
  rw [← hcard, mul_comm (B'/r)]
  have hW : (0:ℝ) ≤ (rk n (j+g) (N-r*j) j).card := Nat.cast_nonneg _
  by_cases hi : i ∈ range (N - r*j)
  · have h1 := frac_out hPn ha hg (fun A => i ∈ A)
    have h2 : ((rk n (j+g) (N-r*j) j).filter fun X => i ∈ X) = (rk n (j+g) (N-r*j) j).filter fun X => i ∈ X ∩ range (N-r*j) :=
      filter_congr fun X _ => by rw [mem_inter]; exact ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩
    rw [h2, h1]
    refine mul_le_mul_of_nonneg_left ((avg_mem1 hi (by rwa [card_range])).trans ?_) hW
    rw [card_range, div_le_div_iff₀ hP0 r0, hPR]
    push_cast at hB; linarith
  by_cases hi' : i ∈ Ico (N - r*j) n
  · have h1 := frac_in hPn ha hg (fun A => i ∈ A)
    have h2 : ((rk n (j+g) (N-r*j) j).filter fun X => i ∈ X) = (rk n (j+g) (N-r*j) j).filter fun X => i ∈ X \ range (N-r*j) :=
      filter_congr fun X _ => by rw [mem_sdiff]; exact ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩
    rw [h2, h1]
    refine mul_le_mul_of_nonneg_left ((avg_mem1 hi' (by rwa [Nat.card_Ico])).trans ?_) hW
    rw [Nat.card_Ico, hnP]
    rcases Nat.eq_zero_or_pos (t+r*j) with h | h
    · rw [h, Nat.cast_zero, div_zero]; positivity
    · have h0 : (0:ℝ) < (t+r*j:ℕ) := by exact_mod_cast h
      rw [div_le_div_iff₀ h0 r0]
      push_cast
      have : (0:ℝ) ≤ t := Nat.cast_nonneg _
      have : (0:ℝ) ≤ r*j := by positivity
      nlinarith
  · have h2 : ((rk n (j+g) (N-r*j) j).filter fun X => i ∈ X) = ∅ := by
      refine filter_eq_empty_iff.mpr fun X hX h => ?_
      have := mem_range.mp ((mem_rk.mp hX).1 h)
      rw [mem_range] at hi; exact hi' (mem_Ico.mpr ⟨by omega, this⟩)
    rw [h2, card_empty, Nat.cast_zero]; positivity

theorem label_count (hr : 0 < r) (hN : N + t = n) {ρ B' S : ℝ} (hρ : 0 ≤ ρ) (hB1 : 1 ≤ B') (hS : 0 ≤ S) (Kf : Finset (Finset ℕ))
    (hK : ∀ X ∈ Kf, ∃ j : ℕ, |(j:ℝ) - J| ≤ ρ ∧ X ∈ rk n d (N-r*j) j)
    (hj : ∀ j : ℕ, |(j:ℝ) - J| ≤ ρ → r*j < N ∧ j ≤ d ∧ d - j ≤ N - r*j ∧ Wt r t N d j ≤ S ∧ (r:ℝ)*((d:ℝ)-j) ≤ B'*(N-r*j)) (i : ℕ) :
    ((Kf.filter fun X => i ∈ X).card : ℝ) ≤ (2*ρ+1) * (B'/r * S) := by
  classical
  let Js := (range (d+1)).filter fun j : ℕ => |(j:ℝ) - J| ≤ ρ
  have hJs : (Js.card : ℝ) ≤ 2*ρ+1 := by
    have h1 : Js.card ≤ ⌊2*ρ⌋₊ + 1 := by
      refine few_close fun x hx y hy => ?_
      have h1 := abs_le.mp (mem_filter.mp hx).2; have h2 := abs_le.mp (mem_filter.mp hy).2
      have h4 := Nat.lt_floor_add_one (2*ρ)
      have h5 : (y:ℝ) < (x + ⌊2*ρ⌋₊ + 1 : ℕ) := by push_cast; linarith
      have := Nat.cast_lt.mp h5; omega
    have h2 : (Js.card : ℝ) ≤ (⌊2*ρ⌋₊ + 1 : ℕ) := by exact_mod_cast h1
    have := Nat.floor_le (show 0 ≤ 2*ρ by positivity)
    push_cast at h2; linarith
  have hcov : Kf.filter (fun X => i ∈ X) ⊆ Js.biUnion fun j => (rk n d (N-r*j) j).filter fun X => i ∈ X := by
    intro X hX
    obtain ⟨hX, hi⟩ := mem_filter.mp hX
    obtain ⟨j, h1, h2⟩ := hK X hX
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by have := (hj j h1).2.1; omega), h1⟩, mem_filter.mpr ⟨h2, hi⟩⟩
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
  push_cast at h1
  have h0 : 0 ≤ B'/r := by positivity
  calc _ ≤ _ := h1
    _ ≤ ∑ j ∈ Js, B'/r * S := sum_le_sum fun j hj' => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hj j (mem_filter.mp hj').2
      exact (rank_mem hr hN a1 a2 a3 hB1 a5 i).trans (mul_le_mul_of_nonneg_left a4 h0)
    _ = Js.card * (B'/r * S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJs (mul_nonneg h0 hS)

/-- double counting over a set of labels with weights -/
theorem weighted_count (Kf : Finset (Finset ℕ)) (T : Finset ℕ) {c : ℝ} (h : ∀ i, ((Kf.filter fun X => i ∈ X).card : ℝ) ≤ c) :
    ∑ X ∈ Kf, ((X ∩ T).card : ℝ) ≤ T.card * c := by
  have h1 : ∀ X ∈ Kf, ((X ∩ T).card : ℝ) = ∑ i ∈ T, if i ∈ X then (1:ℝ) else 0 := fun X _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]; push_cast; rfl
  rw [sum_congr rfl h1, sum_comm]
  calc _ = ∑ i ∈ T, ((Kf.filter fun X => i ∈ X).card : ℝ) := sum_congr rfl fun i _ => by rw [card_filter]; push_cast; rfl
    _ ≤ ∑ i ∈ T, c := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem markov (Kf : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) (hf : ∀ X ∈ Kf, 0 ≤ f X) {y c : ℝ} (hy : 0 < y) (h : ∑ X ∈ Kf, f X ≤ c) :
    ((Kf.filter fun X => y ≤ f X).card : ℝ) ≤ c/y := by
  rw [le_div_iff₀ hy, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun X hX => (mem_filter.mp hX).2).trans (le_trans ?_ h)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X hX _ => hf X hX

end First45
