module

public import FixedProof.LargeT.Fiber
public import FixedProof.LargeT.Small

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j K : ℕ} {ρ a b w : ℝ}

theorem card_layer (hm : m ≤ n) (hj : j ≤ d) : (layer n d m j).card = m.choose j * (n - m).choose (d - j) := by
  have h : ∀ A ∈ layer n d m j, A ∩ range m ∈ (range m).powersetCard j := fun A hA =>
    mem_powersetCard.mpr ⟨inter_subset_right, (mem_layer.mp hA).2⟩
  rw [card_eq_sum_card_fiberwise h, sum_congr rfl (g := fun _ => (n - m).choose (d - j)), sum_const, card_powersetCard,
    card_range, smul_eq_mul]
  intro J hJ
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hJ
  rw [← h2, ← fib_card hm h1 (by omega)]
  congr 1; ext A
  simp only [mem_filter, mem_layer, mem_fib]
  constructor
  · rintro ⟨⟨h3, _⟩, h4⟩; exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩; exact ⟨⟨h3, by unfold sz; rw [h4]⟩, h4⟩

theorem layer_big (hj : d < j) : (layer n d m j).card = 0 := by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem fun A hA => ?_
  obtain ⟨h1, h2⟩ := mem_layer.mp hA
  have := sz_le_card (j := m) h1; omega

theorem choose_lc (m : ℕ) {i j : ℕ} (h : i ≤ j) : m.choose (j+1) * m.choose i ≤ m.choose j * m.choose (i+1) := by
  have h1 := Nat.choose_succ_right_eq m j
  have h2 := Nat.choose_succ_right_eq m i
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (j+1) * (i+1) by positivity)
  calc m.choose (j+1) * m.choose i * ((j+1) * (i+1)) = (m.choose (j+1) * (j+1)) * (m.choose i * (i+1)) := by ring
    _ = m.choose j * m.choose i * ((m - j) * (i + 1)) := by rw [h1]; ring
    _ ≤ m.choose j * m.choose i * ((m - i) * (j + 1)) := by gcongr
    _ = m.choose j * (m.choose i * (m - i)) * (j + 1) := by ring
    _ = _ := by rw [← h2]; ring

theorem layer_lc (hm : m ≤ n) {i : ℕ} (h : i ≤ j) :
    (layer n d m (j+1)).card * (layer n d m i).card ≤ (layer n d m j).card * (layer n d m (i+1)).card := by
  by_cases hj : j + 1 ≤ d
  swap
  · rw [layer_big (by omega : d < j + 1), zero_mul]; exact Nat.zero_le _
  rw [card_layer hm hj, card_layer hm (by omega), card_layer hm (by omega), card_layer hm (by omega)]
  have h1 := choose_lc m h
  have h2 := choose_lc (n - m) (show d - (j+1) ≤ d - (i+1) by omega)
  rw [show d - (i+1) + 1 = d - i by omega, show d - (j+1) + 1 = d - j by omega] at h2
  calc _ = (m.choose (j+1) * m.choose i) * ((n-m).choose (d-i) * (n-m).choose (d-(j+1))) := by ring
    _ ≤ (m.choose j * m.choose (i+1)) * ((n-m).choose (d-(i+1)) * (n-m).choose (d-j)) := Nat.mul_le_mul h1 h2
    _ = _ := by ring

theorem ball_succ (n d m K : ℕ) : (ball n d m (K+1)).card = (ball n d m K).card + (layer n d m (K+1)).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext A; simp only [mem_union, mem_ball, mem_layer]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (sz m A) (K+1) with h | h
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  · refine disjoint_left.mpr fun A h1 h2 => ?_
    have := (mem_ball.mp h1).2; have := (mem_layer.mp h2).2; omega

theorem ball_zero (n d m : ℕ) : ball n d m 0 = layer n d m 0 := by
  ext A; simp only [mem_ball, mem_layer, Nat.le_zero]

theorem ball_sum (n d m K : ℕ) : (ball n d m K).card = ∑ j ∈ range (K+1), (layer n d m j).card := by
  induction K with
  | zero => simp [ball_zero]
  | succ K ih => rw [ball_succ, sum_range_succ, ih]

theorem ball_mono (n d m : ℕ) {K K' : ℕ} (h : K ≤ K') : (ball n d m K).card ≤ (ball n d m K').card :=
  card_le_card fun _ hA => mem_ball.mpr ⟨(mem_ball.mp hA).1, (mem_ball.mp hA).2.trans h⟩

theorem ball_lc (hm : m ≤ n) (j : ℕ) :
    (ball n d m (j+2)).card * (ball n d m j).card ≤ (ball n d m (j+1)).card * (ball n d m (j+1)).card := by
  have h1 : (layer n d m (j+2)).card * (ball n d m j).card ≤ (layer n d m (j+1)).card * (ball n d m (j+1)).card := by
    rw [ball_sum n d m j, ball_sum n d m (j+1), mul_sum, sum_range_succ' _ (j+1), mul_add, mul_sum]
    refine le_trans (sum_le_sum fun i hi => layer_lc hm (by have := mem_range.mp hi; omega)) (Nat.le_add_right _ _)
  rw [ball_succ n d m (j+1), add_mul]
  calc _ ≤ (ball n d m (j+1)).card * (ball n d m j).card + (layer n d m (j+1)).card * (ball n d m (j+1)).card := by gcongr
    _ = _ := by rw [ball_succ n d m j]; ring

/-- the tangent bound for a log-concave sequence -/
theorem tangent {g : ℕ → ℝ} (h0 : ∀ j, 0 ≤ g j) (hmono : ∀ j, g j ≤ g (j+1)) (hlc : ∀ j, g (j+2) * g j ≤ g (j+1) * g (j+1))
    {q : ℕ} (hq : 0 < g q) {l : ℝ} (hl : g (q+1) = l * g q) (j : ℕ) : g j * l ^ q ≤ g q * l ^ j := by
  have hl1 : 1 ≤ l := by
    by_contra h; push Not at h; have := hmono q; rw [hl] at this; nlinarith
  have hl0 : 0 < l := by linarith
  have up : ∀ i, 0 < g (q+i) ∧ g (q+i+1) ≤ l * g (q+i) := fun i => by
    induction i with
    | zero => exact ⟨hq, hl.le⟩
    | succ i ih =>
      have h1 : 0 < g (q+i+1) := lt_of_lt_of_le ih.1 (hmono _)
      refine ⟨h1, ?_⟩
      have h2 := hlc (q+i)
      refine le_of_mul_le_mul_right ?_ ih.1
      calc _ ≤ g (q+i+1) * g (q+i+1) := h2
        _ ≤ (l * g (q+i)) * g (q+i+1) := mul_le_mul_of_nonneg_right ih.2 h1.le
        _ = _ := by rw [← add_assoc]; ring
  have down : ∀ i, i ≤ q → l * g (q-i) ≤ g (q-i+1) := fun i => by
    induction i with
    | zero => intro _; exact hl.ge
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      obtain ⟨e, he⟩ : ∃ e, q - i = e + 1 := ⟨q - i - 1, by omega⟩
      rw [show q - (i+1) = e by omega]
      rw [he] at ih
      rcases (h0 (e+1)).eq_or_lt with h | h
      · have := hmono e; have := h0 e
        have : g e = 0 := by linarith
        rw [this, mul_zero]; exact h0 _
      · refine le_of_mul_le_mul_right ?_ h
        calc l * g e * g (e+1) = (l * g (e+1)) * g e := by ring
          _ ≤ g (e+2) * g e := mul_le_mul_of_nonneg_right ih (h0 _)
          _ ≤ _ := hlc e
  rcases Nat.le_total q j with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    have : g (q+i) ≤ g q * l ^ i := by
      clear h
      induction i with
      | zero => simp
      | succ i ih =>
        calc _ ≤ l * g (q+i) := (up i).2
          _ ≤ l * (g q * l ^ i) := by gcongr
          _ = _ := by ring
    calc _ ≤ g q * l ^ i * l ^ q := by gcongr
      _ = _ := by ring
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
    have : ∀ i ≤ q, g (q-i) * l ^ i ≤ g q := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have h1 := down (i+1) hi
        rw [show q - (i+1) + 1 = q - i by omega] at h1
        calc _ = l * g (q-(i+1)) * l ^ i := by ring
          _ ≤ g (q-i) * l ^ i := by gcongr
          _ ≤ _ := ih (by omega)
    have h2 := this i (by omega)
    rw [show q - i = j by omega] at h2
    calc g j * l ^ q = g j * l ^ i * l ^ j := by rw [hi]; ring
      _ ≤ _ := by gcongr

/-- sets in `ball m q` that leave when the label `m` counts too -/
theorem ball_step (hm : m < n) (q : ℕ) :
    ((ball n d (m+1) q).card : ℝ) * (n - m) = (ball n d m q).card * (n - m) - (d - q) * (layer n d m q).card := by
  have hnm : (0:ℝ) < n - m := by have : (m:ℝ) < n := by exact_mod_cast hm
                                 linarith
  have hs : ∀ A : Finset ℕ, sz (m+1) A = sz m A + if m ∈ A then 1 else 0 := fun A => by
    unfold sz; rw [trace_succ]
    split
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have h1 := share_near (n := n) (d := d) (W := layer n d m q) (x := ((d:ℝ) - q) / (n - m)) (y := 0) hm
    (filter_subset _ _) (fun A hA B hB h => mem_layer.mpr ⟨hB, by rw [← (mem_layer.mp hA).2]; unfold sz; rw [h]⟩)
    (fun A hA => by rw [(mem_layer.mp hA).2]; simp)
  rw [zero_mul] at h1
  have h2 := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have h3 : (ball n d m q).card = (ball n d (m+1) q).card + ((layer n d m q).filter fun A => m ∈ A).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext A; simp only [mem_union, mem_ball, mem_layer, mem_filter, hs]
      by_cases hA : m ∈ A
      · simp only [hA, ite_true, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge (sz m A) q with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · simp [hA]
    · refine disjoint_left.mpr fun A h1 h2 => ?_
      have h1 := (mem_ball.mp h1).2; obtain ⟨h2, h3⟩ := mem_filter.mp h2
      rw [hs, ite_eq_left h3, (mem_layer.mp h2).2] at h1; omega
  have h3 : ((ball n d m q).card : ℝ) = (ball n d (m+1) q).card + ((layer n d m q).filter fun A => m ∈ A).card := by
    exact_mod_cast h3
  rw [h2] at h3
  rw [h3]; field_simp; ring

end LargeT
