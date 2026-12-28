module

public import BoundProof.First45.Block

@[expose] public section

open Finset
namespace First45

/-- the grid positions; `gp P s Q Q = P` -/
def gp (P s Q a : ℕ) : ℕ := P - Q*s + a*s
/-- the cells -/
def cell (P s Q c : ℕ) : Finset ℕ := Ico (gp P s Q c) (gp P s Q (c+1))
/-- the coefficient of cell `c` in the cut at position `a` -/
def th (Q a c : ℕ) : ℝ := (if a ≤ c then 1 else 0) - (if Q ≤ c then 1 else 0)

variable {P s Q n d i a c : ℕ} {X : Finset ℕ}

theorem gp_succ : gp P s Q (a+1) = gp P s Q a + s := by unfold gp; ring
theorem gp_mid (h : Q*s ≤ P) : gp P s Q Q = P := by unfold gp; omega
theorem gp_mono {a b : ℕ} (h : a ≤ b) : gp P s Q a ≤ gp P s Q b := by
  unfold gp; have := Nat.mul_le_mul_right s h; omega
theorem gp_zero : gp P s Q 0 = P - Q*s := by simp [gp]
theorem gp_last (h : Q*s ≤ P) : gp P s Q (2*Q) = P + Q*s := by
  unfold gp; have : 2*Q*s = Q*s + Q*s := by ring
  omega
theorem gp_real (h : Q*s ≤ P) : (gp P s Q a : ℝ) = P + ((a:ℝ) - Q)*s := by
  unfold gp; push_cast [Nat.cast_sub h]; ring

theorem cell_card : (cell P s Q c).card = s := by rw [cell, Nat.card_Ico, gp_succ]; omega

theorem cut_step (X : Finset ℕ) (a : ℕ) :
    (X \ range (gp P s Q a)).card = (X \ range (gp P s Q (a+1))).card + (X ∩ cell P s Q a).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x
    have h1 := gp_succ (P := P) (s := s) (Q := Q) (a := a)
    simp only [mem_sdiff, mem_range, mem_union, mem_inter, cell, mem_Ico]
    constructor
    · rintro ⟨h, h'⟩
      by_cases h2 : x < gp P s Q (a+1)
      · exact .inr ⟨h, by omega, h2⟩
      · exact .inl ⟨h, h2⟩
    · rintro (⟨h, h'⟩ | ⟨h, h', -⟩) <;> exact ⟨h, by omega⟩
  · rw [disjoint_left]; intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_range.mpr (mem_Ico.mp (mem_inter.mp h2).2).2)

theorem cut_sum (X : Finset ℕ) (ha : a ≤ 2*Q) : (X \ range (gp P s Q a)).card =
    (X \ range (gp P s Q (2*Q))).card + ∑ c : Fin (2*Q), if a ≤ c.val then (X ∩ cell P s Q c).card else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun c => if a ≤ c then (X ∩ cell P s Q c).card else 0), ← sum_filter]
  have e : (range (2*Q)).filter (fun c => a ≤ c) = Ico a (2*Q) := by ext c; simp [and_comm]
  rw [e]
  induction ha using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    rw [cut_step, ih (by ext c; simp [and_comm]), ← Finset.insert_Ico_add_one_left_eq_Ico hk, sum_insert (by simp)]; ring

/-- the cut at a grid position in terms of the cell counts -/
theorem cut_grid (h : Q*s ≤ P) (X : Finset ℕ) (ha : a ≤ 2*Q) : ((X \ range (gp P s Q a)).card : ℝ) =
    (X \ range P).card + ∑ c : Fin (2*Q), th Q a c * (X ∩ cell P s Q c).card := by
  have h1 := cut_sum (P := P) (s := s) X ha
  have h2 := cut_sum (P := P) (s := s) (Q := Q) X (a := Q) (by omega)
  rw [gp_mid h] at h2
  rw [h1, h2]
  push_cast
  unfold th
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  ring

theorem th_sum (ha : a ≤ 2*Q) : ∑ c : Fin (2*Q), th Q a c = (Q:ℝ) - a := by
  have key : ∀ b ≤ 2*Q, ∑ c : Fin (2*Q), (if b ≤ c.val then (1:ℝ) else 0) = 2*Q - b := by
    intro b hb
    rw [Fin.sum_univ_eq_sum_range (fun c => if b ≤ c then (1:ℝ) else 0), ← sum_filter]
    have e : (range (2*Q)).filter (fun c => b ≤ c) = Ico b (2*Q) := by ext c; simp [and_comm]
    rw [e, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hb]; push_cast; ring
  unfold th
  rw [sum_sub_distrib, key a ha, key Q (by omega)]; ring

/-- the error of `X` at a grid position -/
theorem err_grid {r J : ℕ} (hr : 0 < r) (h : Q*s ≤ P) (X : Finset ℕ) (ha : a ≤ 2*Q) :
    ((X \ range (gp P s Q a)).card : ℝ) - (((P+r*J:ℕ):ℝ) - gp P s Q a)/r =
      ((X \ range P).card - (J:ℝ)) + ∑ c : Fin (2*Q), th Q a c * ((X ∩ cell P s Q c).card - (s:ℝ)/r) := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  rw [cut_grid h X ha, gp_real h]
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, th_sum ha]
  push_cast
  field_simp
  ring

/-- **the number of sets with given cell counts** -/
theorem type_count (h : Q*s ≤ P) (hn : P + Q*s ≤ n) (x : Fin (2*Q) → ℕ) (i : ℕ) :
    ((rk n d P i).filter fun X => ∀ c : Fin (2*Q), (X ∩ cell P s Q c).card = x c).card ≤
      (∏ c, s.choose (x c)) * ((P-Q*s).choose (d-i-∑ c, if c.val < Q then x c else 0) *
        (n-P-Q*s).choose (i-∑ c, if Q ≤ c.val then x c else 0)) := by
  classical
  let T : Finset ((Fin (2*Q) → Finset ℕ) × Finset ℕ × Finset ℕ) :=
    (Fintype.piFinset fun c : Fin (2*Q) => (cell P s Q c).powersetCard (x c)) ×ˢ
      ((range (P-Q*s)).powersetCard (d-i-∑ c, if c.val < Q then x c else 0) ×ˢ
        (Ico (P+Q*s) n).powersetCard (i-∑ c, if Q ≤ c.val then x c else 0))
  have hT : T.card = (∏ c, s.choose (x c)) * ((P-Q*s).choose (d-i-∑ c, if c.val < Q then x c else 0) *
        (n-P-Q*s).choose (i-∑ c, if Q ≤ c.val then x c else 0)) := by
    simp only [T, card_product, Fintype.card_piFinset, card_powersetCard, cell_card, card_range, Nat.card_Ico, Nat.sub_sub]
  rw [← hT]
  refine card_le_card_of_injOn (fun X => (fun c : Fin (2*Q) => X ∩ cell P s Q c, X ∩ range (P-Q*s), X \ range (P+Q*s))) ?_ ?_
  · intro X hX
    obtain ⟨hX, hx⟩ := mem_filter.mp hX
    obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
    have h1 := cut_sum (P := P) (s := s) (Q := Q) X (a := 0) (by omega)
    have h2 := cut_sum (P := P) (s := s) (Q := Q) X (a := Q) (by omega)
    rw [gp_mid h, gp_last h, x3] at h2
    rw [gp_zero, gp_last h] at h1
    simp only [hx, Nat.zero_le, if_true] at h1 h2
    have h3 : ∑ c, x c = ∑ c : Fin (2*Q), (if c.val < Q then x c else 0) + ∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
      by_cases hc : c.val < Q
      · simp [hc, not_le.mpr hc]
      · simp [hc, not_lt.mp hc]
    have h4 := card_sdiff_add_card_inter X (range (P-Q*s))
    simp only [T, coe_product, Set.mem_prod, mem_coe, Fintype.mem_piFinset, mem_powersetCard]
    refine ⟨fun c => ⟨inter_subset_right, hx c⟩, ⟨inter_subset_right, ?_⟩, ⟨fun y hy => ?_, ?_⟩⟩
    · rw [x2] at h4; rw [h3] at h1; omega
    · obtain ⟨y1, y2⟩ := mem_sdiff.mp hy
      have := mem_range.mp (x1 y1)
      rw [mem_range] at y2
      exact mem_Ico.mpr ⟨by omega, this⟩
    · omega
  · intro X hX Y hY hXY
    have e1 := congrArg Prod.fst hXY
    have e2 := congrArg (fun p => p.2.1) hXY
    have e3 := congrArg (fun p => p.2.2) hXY
    dsimp only at e1 e2 e3
    ext y
    rcases lt_or_ge y (P-Q*s) with hy | hy
    · have := Finset.ext_iff.mp e2 y
      simpa [hy] using this
    rcases le_or_gt (P+Q*s) y with hy' | hy'
    · have := Finset.ext_iff.mp e3 y
      simpa [not_lt.mpr hy'] using this
    -- the cell of `y`
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simp at hy hy'; omega
      · exact h0
    set c := (y-(P-Q*s))/s with hc
    have hc1 : c < 2*Q := by
      rw [hc, Nat.div_lt_iff_lt_mul hs]; have : 2*Q*s = Q*s + Q*s := by ring
      omega
    have hy2 : y ∈ cell P s Q c := by
      have a1 := Nat.div_mul_le_self (y-(P-Q*s)) s
      have a2 := Nat.lt_div_mul_add (a := y-(P-Q*s)) hs
      rw [← hc] at a1 a2
      have : (c+1)*s = c*s + s := by ring
      rw [cell, mem_Ico]; unfold gp; omega
    have := Finset.ext_iff.mp (congrFun e1 ⟨c, hc1⟩) y
    simpa [hy2] using this

end First45
