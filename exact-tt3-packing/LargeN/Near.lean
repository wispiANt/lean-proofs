module

public import LargeN.Except

@[expose] public section

/-!
# Proof of Theorem 2.2 from the parts of Section 7
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- Covered and uncovered ordered pairs. -/
lemma near_uncov (h : IsTour adj) {S : Finset V} {D : Finset (Finset V)} (hD : IsPack adj S D) :
    #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ ¬ Cov D p.1 p.2} + 6 * #D = 2 * (#S).choose 2 := by
  have h3 : 2 * (#S).choose 2 = #S.offDiag := by
    rw [offDiag_card, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_sub_one]
  rw [h3, ← hD.card_cov h, ← card_union_of_disjoint]
  · congr 1; ext ⟨x, y⟩
    simp only [mem_offDiag, mem_union, mem_filter, mem_product]
    have : Cov D x y → x ≠ y := fun h => h.1
    tauto
  · rw [disjoint_left]; intro p a b
    exact (mem_filter.1 a).2.2 (mem_filter.1 b).2

/-- The classes partition `A`. -/
lemma near_sum (A : Finset V) (c : V → Fin 3) :
    #{v ∈ A | c v = 0} + #{v ∈ A | c v = 1} + #{v ∈ A | c v = 2} = #A := by
  have := card_eq_sum_card_fiberwise (s := A) (f := c) (t := univ) (by simp)
  rw [Fin.sum_univ_three] at this
  exact this.symm

/-- (7.4): the excess before `E` is treated. -/
lemma near_exc_aux (A : Finset V) (c : V → Fin 3) (U : V → V → Prop) (hU : ∀ x y, ¬ U x y) :
    exc A c U = (#A : ℤ) * (#A - 1) -
      3 * ((#{v ∈ A | c v = 0} : ℤ) * (#{v ∈ A | c v = 0} - 1) +
        #{v ∈ A | c v = 1} * (#{v ∈ A | c v = 1} - 1) +
        #{v ∈ A | c v = 2} * (#{v ∈ A | c v = 2} - 1)) := by
  have off : ∀ B : Finset V, (#B.offDiag : ℤ) = #B * (#B - 1) := fun B => by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have hi : #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ c p.1 = c p.2} =
      ∑ i : Fin 3, #({v ∈ A | c v = i}.offDiag) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => c p.1) (t := univ) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    congr 1; ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨⟨a, b⟩, n, -, e⟩, rfl⟩; exact ⟨⟨a, rfl⟩, ⟨b, e.symm⟩, n⟩
    · rintro ⟨⟨a, rfl⟩, ⟨b, e⟩, n⟩; exact ⟨⟨⟨a, b⟩, n, hU _ _, e.symm⟩, rfl⟩
  have hc : #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ c p.1 ≠ c p.2} +
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ c p.1 = c p.2} = #A.offDiag := by
    rw [← card_union_of_disjoint]
    · congr 1; ext ⟨x, y⟩
      simp only [mem_offDiag, mem_union, mem_filter, mem_product]
      have := hU x y
      tauto
    · rw [disjoint_left]; intro p a b
      exact (mem_filter.1 a).2.2.2 (mem_filter.1 b).2.2.2
  have hi' := congrArg (Nat.cast : ℕ → ℤ) hi
  have hc' := congrArg (Nat.cast : ℕ → ℤ) hc
  rw [Fin.sum_univ_three] at hi'
  push_cast [off] at hi' hc'
  unfold exc
  linarith

lemma near_exc (A : Finset V) (c : V → Fin 3) :
    exc A c (fun _ _ => False) = (#A : ℤ) * (#A - 1) -
      3 * ((#{v ∈ A | c v = 0} : ℤ) * (#{v ∈ A | c v = 0} - 1) +
        #{v ∈ A | c v = 1} * (#{v ∈ A | c v = 1} - 1) +
        #{v ∈ A | c v = 2} * (#{v ∈ A | c v = 2} - 1)) :=
  near_exc_aux A c _ fun _ _ h => h

/-- Upper bounds for the initial excess: `2 #A` and, exactly, `2 L₀(#A)`. -/
lemma near_exc_le (A : Finset V) (c : V → Fin 3) (h : 3 ≤ #A) :
    exc A c (fun _ _ => False) ≤ 2 * #A ∧
      exc A c (fun _ _ => False) + 6 * yus #A ≤ 2 * (#A).choose 2 := by
  have hs := near_sum A c
  have hch : 2 * ((#A).choose 2 : ℤ) = #A * (#A - 1) := by
    have : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    zify [show 1 ≤ #A by omega] at this; exact this
  have hy : 6 * (yus #A : ℤ) ≤ #A * (#A - 3) + 5 := by
    have : 6 * yus #A ≤ #A * (#A - 3) + 5 := Nat.mul_div_le _ _
    zify [h] at this; exact this
  rw [near_exc, hch]
  generalize #{v ∈ A | c v = 0} = x at *
  generalize #{v ∈ A | c v = 1} = y at *
  generalize #{v ∈ A | c v = 2} = z at *
  have hs' : (#A : ℤ) = x + y + z := by rw [← hs]; push_cast; ring
  have ev : ∀ t : ℕ, ∃ q : ℤ, (t : ℤ) * (t - 1) = 2 * q := fun t => by
    obtain ⟨q, hq⟩ := Int.even_mul_pred_self (t : ℤ)
    exact ⟨q, by rw [hq]; ring⟩
  obtain ⟨p, hp⟩ := ev x
  obtain ⟨q, hq⟩ := ev y
  obtain ⟨r, hr⟩ := ev z
  have cv : (#A : ℤ) * (#A - 3) ≤ 3 * (x * (x - 1) + y * (y - 1) + z * (z - 1)) := by
    rw [hs']; nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((x : ℤ) - z)]
  constructor
  · nlinarith
  · rw [hp, hq, hr] at cv ⊢
    omega

/-- Lower bound for the initial excess. -/
lemma near_exc_ge (A : Finset V) (c : V → Fin 3) {s : ℝ}
    (h : ∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ s) :
    -(9 * s ^ 2) ≤ (exc A c (fun _ _ => False) : ℝ) := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (near_sum A c)
  have sq : ∀ i, ((#{v ∈ A | c v = i} : ℝ) - #A / 3) ^ 2 ≤ s ^ 2 := fun i =>
    sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  have h0 := sq 0
  have h1 := sq 1
  have h2 := sq 2
  rw [near_exc]
  push_cast at hs ⊢
  generalize (#{v ∈ A | c v = 0} : ℝ) = x at *
  generalize (#{v ∈ A | c v = 1} : ℝ) = y at *
  generalize (#{v ∈ A | c v = 2} : ℝ) = z at *
  have hA : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  generalize (#A : ℝ) = N at *
  subst hs
  nlinarith

/-- Joining the packings of `E`, of the pairs through `E`, and of the core. -/
lemma near_join (hT : IsTour adj) {E A : Finset V} {D₀ D₁ D₂ : Finset (Finset V)} {R u₀ u₁ : ℕ}
    (hEA : Disjoint E A) (h0 : IsPack adj E D₀) (h1 : IsPack adj (E ∪ A) D₁)
    (h2 : IsPack adj A D₂) (h1E : ∀ x ∈ E, ∀ y ∈ E, ¬ Cov D₁ x y)
    (h12 : ∀ x y, Cov D₂ x y → ¬ Cov D₁ x y) (hu0 : (#E).choose 2 = 3 * #D₀ + u₀)
    (hu1 : #{p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2} ≤ u₁)
    (hR : #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Cov D₁ p.1 p.2 ∧ ¬ Cov D₂ p.1 p.2} ≤ 2 * R) :
    Unc adj (E ∪ A) (u₀ + u₁ + R) := by
  obtain ⟨p01, -⟩ := IsPack.union hT (h0.mono subset_union_left) h1 fun x y h h' =>
    h1E x (h0.cov_mem h).1 y (h0.cov_mem h).2 h'
  obtain ⟨p, -⟩ := IsPack.union hT p01 (h2.mono subset_union_right) fun x y h h' => by
    rcases cov_union.1 h with h | h
    · exact disjoint_left.1 hEA (h0.cov_mem h).1 (h2.cov_mem h').1
    · exact h12 x y h' h
  refine unc_of_uncovered hT p ?_
  have e0 := near_uncov hT h0
  have hs : #({p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2}.image Prod.swap) ≤ u₁ := card_image_le.trans hu1
  refine le_trans (card_le_card (t := ({p ∈ E ×ˢ E | p.1 ≠ p.2 ∧ ¬ Cov D₀ p.1 p.2} ∪
      {p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Cov D₁ p.1 p.2 ∧ ¬ Cov D₂ p.1 p.2}) ∪
      ({p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2} ∪ {p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2}.image Prod.swap)) ?_) ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, cov_union, not_or, mem_union] at h
    obtain ⟨⟨hx, hy⟩, n, ⟨n0, n1⟩, n2⟩ := h
    rw [mem_union, mem_union, mem_union]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (Or.inl (mem_filter.2 ⟨mk_mem_product hx hy, n, n0⟩))
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mk_mem_product hx hy, n1⟩))
    · exact Or.inr (Or.inr (mem_image.2 ⟨(y, x), mem_filter.2 ⟨mk_mem_product hy hx,
        fun h => n1 h.symm⟩, rfl⟩))
    · exact Or.inl (Or.inr (mem_filter.2 ⟨mk_mem_product hx hy, n, n1, n2⟩))
  · have a1 := card_union_le {p ∈ E ×ˢ E | p.1 ≠ p.2 ∧ ¬ Cov D₀ p.1 p.2}
      {p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Cov D₁ p.1 p.2 ∧ ¬ Cov D₂ p.1 p.2}
    have a2 := card_union_le {p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2}
      ({p ∈ E ×ˢ A | ¬ Cov D₁ p.1 p.2}.image Prod.swap)
    refine (card_union_le _ _).trans ?_
    omega

/-- Lemma 7.2, upper bound: the excess is at most `2 (L₀(n) - 𝖴)`. -/
lemma near_excess {k N L y C u₀ d : ℕ} {X X₀ : ℤ} (hL : L + 3 * y = C)
    (hL1 : N + k - 1 ≤ L) (hN : 3 ≤ N) (hX : X + 600 * k * (k + 1) ≤ X₀) (hX0 : X₀ ≤ 2 * N)
    (hE : k = 0 → X₀ + 6 * y ≤ 2 * C) (hu : k.choose 2 = 3 * d + u₀) :
    X ≤ 2 * ((L : ℤ) - (u₀ + 2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hE rfl
    simp at hu hX
    omega
  · have h2 : 2 * k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    zify at h2 hu
    have h3 : (N : ℤ) + k - 1 ≤ L := by omega
    have h4 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith

set_option maxHeartbeats 400000 in
/-- Theorem 2.2. -/
theorem near (hP : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → PartitionStmt η)
    (hE : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → ExceptStmt η)
    (hC : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → CoreStmt η) : Near := by
  intro ε hε _
  obtain ⟨η, h0, h1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ^ 9 ∧ η ≤ ε :=
    ⟨min ε (1 / 10 ^ 9), lt_min hε (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨nP, hP⟩ := hP η h0 h1
  obtain ⟨nE, hE⟩ := hE η h0 h1
  obtain ⟨nC, hC⟩ := hC η h0 h1
  obtain ⟨M, hM⟩ := exists_nat_ge (1000 / η)
  refine ⟨η ^ 3 / 2000, by positivity, nP + 2 * nE + 2 * nC + 2 * M + 10, ?_⟩
  intro V adj S hT hn hdist
  obtain ⟨E, hES, c, hEc, hcore, herr⟩ := hP V adj S hT (by omega) hdist
  set A := S \ E with hA
  have hEA : Disjoint E A := disjoint_sdiff
  have hSu : E ∪ A = S := union_sdiff_of_subset hES
  have hcard : #S = #E + #A := by rw [← hSu, card_union_of_disjoint hEA]
  have hη2 : η ^ 2 ≤ η / 10 ^ 9 := by nlinarith
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hEη : (#E : ℝ) ≤ η * #A / 10 ^ 9 := by nlinarith [mul_le_mul_of_nonneg_right hη2 hA0]
  have hηA : η * #A ≤ #A / 10 ^ 9 := by nlinarith
  have hEA' : #E ≤ #A := by
    have : (#E : ℝ) ≤ #A := by nlinarith
    exact_mod_cast this
  have hbig : 1000 ≤ η * #A := by
    have a : (M : ℝ) ≤ #A := by exact_mod_cast (show M ≤ #A by omega)
    have := (div_le_iff₀ h0).1 (hM.trans a)
    linarith
  have hScast : (#S : ℝ) = #E + #A := by exact_mod_cast hcard
  have hηS : η * #A ≤ ε * #S := by
    rw [hScast]; have : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    nlinarith
  refine ⟨E, hES, by nlinarith, ?_⟩
  rintro k' ⟨D₀, hD0, hk'⟩
  obtain ⟨D₁, b1, b2, b3, b4, b5, b6⟩ := hE V adj A E c hT (by omega) hEA hEc hcore herr
  obtain ⟨u₀, hu0⟩ : ∃ u₀, (#E).choose 2 = 3 * #D₀ + u₀ := by
    have := near_uncov hT hD0
    exact ⟨(#E).choose 2 - 3 * #D₀, by omega⟩
  obtain ⟨L, hL⟩ : ∃ L, L + 3 * yus #S = (#S).choose 2 := by
    have := (L0_bounds (n := #S) (by omega)).1
    exact ⟨(#S).choose 2 - 3 * yus #S, by omega⟩
  have hLb := L0_bounds (n := #S) (by omega)
  obtain ⟨e1, e2⟩ := near_exc_le A c (by omega)
  have hexc : exc A c (Cov D₁) ≤ 2 * ((L : ℤ) - (u₀ + 2 * #E)) := by
    refine near_excess hL (N := #A) (by omega) (by omega) b5 e1 (fun h => ?_) hu0
    rw [show #S = #A by omega]; exact e2
  -- the least integer `R₂` with `3 a_i + 200 ≤ 2 R₂`
  obtain ⟨R₂, r1, r2⟩ : ∃ R₂ : ℕ, (∀ i, 3 * #{v ∈ A | c v = i} + 200 ≤ 2 * R₂) ∧
      ∃ i, 2 * R₂ ≤ 3 * #{v ∈ A | c v = i} + 201 := by
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i : Fin 3 => #{v ∈ A | c v = i}) ⟨0, by simp⟩
    refine ⟨(3 * #{v ∈ A | c v = i} + 201) / 2, fun j => ?_, i, by omega⟩
    have := hi j (mem_univ _)
    omega
  have hR2 : (R₂ : ℝ) ≤ #A / 2 + η * #A / 100 + 101 := by
    obtain ⟨i, hi⟩ := r2
    have a := (abs_le.1 (hcore.1 i)).2
    have hi' : 2 * (R₂ : ℝ) ≤ 3 * #{v ∈ A | c v = i} + 201 := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right hη2 hA0]
  have hlow : -(η ^ 2 * #A ^ 2 / 500) ≤ (exc A c (Cov D₁) : ℝ) := by
    have a := near_exc_ge A c hcore.1
    have b : (exc A c (fun _ _ => False) : ℝ) ≤ exc A c (Cov D₁) + #E * #A := by exact_mod_cast b6
    have d := mul_le_mul_of_nonneg_right hEc hA0
    have f : η ^ 2 ≤ 1 := by nlinarith
    have g : (η ^ 2 * #A) ^ 2 ≤ η ^ 2 * #A ^ 2 := by
      have : 0 ≤ η ^ 2 * (#A : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  obtain ⟨D₂, d1, d2, d3⟩ := hC V adj A c (Cov D₁) (max (L - (u₀ + 2 * #E)) R₂) hT
    (fun _ _ h => h.symm) (by omega) hcore
    (fun v hv => by
      have : (degIn A (Cov D₁) v : ℝ) ≤ #E := by exact_mod_cast b3 v hv
      nlinarith)
    (fun i => (r1 i).trans (by have := le_max_right (L - (u₀ + 2 * #E)) R₂; omega))
    (by
      rw [Nat.cast_max]
      refine max_le ?_ (by nlinarith)
      have : ((L - (u₀ + 2 * #E) : ℕ) : ℝ) ≤ #E + #A := by
        exact_mod_cast (show L - (u₀ + 2 * #E) ≤ #E + #A by omega)
      nlinarith)
    (by have := le_max_left (L - (u₀ + 2 * #E)) R₂; omega) hlow
  have hU := near_join hT hEA hD0 b1 d1 b2 d2 hu0 b4 d3
  rw [hSu] at hU
  refine ⟨_, hU, ?_⟩
  by_cases hc : R₂ < L - (u₀ + 2 * #E)
  · left; rw [max_eq_left hc.le]; omega
  · right; rw [max_eq_right (not_lt.1 hc)]
    have : (u₀ : ℝ) ≤ k' := by exact_mod_cast (show u₀ ≤ k' by omega)
    push_cast
    have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    have : (1 / 2 + ε) * (#S : ℝ) = #E / 2 + #A / 2 + ε * #S := by rw [hScast]; ring
    linarith

end LargeN
