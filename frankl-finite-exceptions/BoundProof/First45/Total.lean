module

public import BoundProof.First45.Count

@[expose] public section

open Finset
namespace First45

/-- the exponent that belongs to one cell -/
noncomputable def ph (Q : ℕ) (η A E L θ : ℝ) (c : ℕ) : ℝ := mu Q η A E c * (Real.exp (-(L*θ)) - 1) + L*θ*η

theorem cell_bounds {P s Q : ℕ} (h : Q*s ≤ P) (X : Finset ℕ) :
    (X \ range P).card + (∑ c : Fin (2*Q), if c.val < Q then (X ∩ cell P s Q c).card else 0) ≤ X.card ∧
    (∑ c : Fin (2*Q), if Q ≤ c.val then (X ∩ cell P s Q c).card else 0) ≤ (X \ range P).card := by
  have h1 := cut_sum (P := P) (s := s) (Q := Q) X (a := 0) (by omega)
  have h2 := cut_sum (P := P) (s := s) (Q := Q) X (a := Q) (by omega)
  rw [gp_mid h] at h2
  simp only [Nat.zero_le, if_true] at h1
  have h3 : ∑ c : Fin (2*Q), (X ∩ cell P s Q c).card = ∑ c : Fin (2*Q), (if c.val < Q then (X ∩ cell P s Q c).card else 0) +
      ∑ c : Fin (2*Q), if Q ≤ c.val then (X ∩ cell P s Q c).card else 0 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
    by_cases hc : c.val < Q
    · simp [hc, not_le.mpr hc]
    · simp [hc, not_lt.mp hc]
  have h4 := card_le_card (sdiff_subset (s := X) (t := range (gp P s Q 0)))
  exact ⟨by omega, by omega⟩

variable {a B Y δ : ℝ} {I r t n N d J s Q : ℕ}

theorem total (H : Rt0 a B Y δ I r t N d J) (hn : N + t = n) (hs : Q*s ≤ N - r*J) (hs' : N - r*J + Q*s ≤ n) (hY : (Q:ℝ)*s ≤ Y*r)
    {L ε : ℝ} (hLd : L = Real.log (rE r N d J / rA r t J)) (hL : 0 < L) (θ : Fin (2*Q) → ℝ) {M I₁ : ℕ} (hI : I₁ + M ≤ I)
    (Kf : Finset (Finset ℕ)) (hK : ∀ X ∈ Kf, X ⊆ range n ∧ X.card = d ∧ |((X \ range (N-r*J)).card:ℝ) - J| ≤ I₁ ∧
      ∑ c : Fin (2*Q), (X ∩ cell (N-r*J) s Q c).card ≤ M ∧
      ((X \ range (N-r*J)).card - (J:ℝ)) + ∑ c : Fin (2*Q), θ c * ((X ∩ cell (N-r*J) s Q c).card - (s:ℝ)/r) ≤ ε) :
    (Kf.card : ℝ) ≤ Wt r t N d J * Real.exp (2*δ) * (Real.exp (L*ε)/(1-Real.exp (-L))) *
      ∏ c : Fin (2*Q), Real.exp (ph Q ((s:ℝ)/r) (rA r t J) (rE r N d J) L (θ c) c) := by
  classical
  set P := N - r*J with hP
  set η := (s:ℝ)/r with hη
  set A := rA r t J with hA
  set E := rE r N d J with hE
  have hAp : 0 < A := H.pos.1
  have hEp : 0 < E := H.pos.2
  have hη0 : 0 ≤ η := by positivity
  have hmu : ∀ c, 0 ≤ mu Q η A E c := fun c => by unfold mu; split_ifs <;> positivity
  let pw : Fin (2*Q) → ℕ → ℝ := fun c k => (mu Q η A E c)^k/(k.factorial:ℝ) * Real.exp (-(mu Q η A E c))
  have hpw : ∀ c k, 0 ≤ pw c k := fun c k => by have := hmu c; positivity
  let xs : Finset (Fin (2*Q) → ℕ) := Fintype.piFinset fun _ => range (M+1)
  let ζ : (Fin (2*Q) → ℕ) → ℝ := fun x => ε - ∑ c, θ c * (x c - η)
  let ty : (Fin (2*Q) → ℕ) → ℕ → Finset (Finset ℕ) := fun x i =>
    Kf.filter fun X => (X \ range P).card = i ∧ ∀ c : Fin (2*Q), (X ∩ cell P s Q c).card = x c
  have hcov : Kf ⊆ xs.biUnion fun x => ((range (d+1)).filter fun i : ℕ => (i:ℝ) - J ≤ ζ x).biUnion fun i => ty x i := by
    intro X hX
    obtain ⟨x1, x2, x3, x4, x5⟩ := hK X hX
    refine mem_biUnion.mpr ⟨fun c => (X ∩ cell P s Q c).card, Fintype.mem_piFinset.mpr fun c => mem_range.mpr ?_,
      mem_biUnion.mpr ⟨(X \ range P).card, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_filter.mpr ⟨hX, rfl, fun _ => rfl⟩⟩⟩
    · have := single_le_sum (f := fun c : Fin (2*Q) => (X ∩ cell P s Q c).card) (fun _ _ => Nat.zero_le _) (mem_univ c)
      exact Nat.lt_succ_of_le (this.trans x4)
    · have := card_le_card (sdiff_subset (s := X) (t := range P)); omega
    · change _ ≤ ε - _; linarith
  set Wd := Wt r t N d J * Real.exp (2*δ) with hWd
  have hWd0 : 0 ≤ Wd := mul_nonneg Wt_nonneg (Real.exp_pos _).le
  have hty : ∀ x i, ((ty x i).card : ℝ) ≤ Wd * Real.exp (L*(i-J)) * ∏ c, pw c (x c) := by
    intro x i
    rcases (ty x i).eq_empty_or_nonempty with h0 | ⟨X, hX⟩
    · rw [h0, card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hWd0 (Real.exp_pos _).le) (prod_nonneg fun c _ => hpw c _)
    · obtain ⟨hX, hi, hx⟩ := mem_filter.mp hX
      obtain ⟨x1, x2, x3, x4, x5⟩ := hK X hX
      obtain ⟨b1, b2⟩ := cell_bounds hs X
      simp only [hx] at b1 b2 x4
      rw [hi] at b1 b2 x3
      rw [x2] at b1
      have u1 : (∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0) ≤ M :=
        (sum_le_sum fun c _ => by split_ifs <;> omega).trans x4
      have u2 : (∑ c : Fin (2*Q), if c.val < Q then x c else 0) ≤ M :=
        (sum_le_sum fun c _ => by split_ifs <;> omega).trans x4
      have u1' : ((∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0 : ℕ):ℝ) ≤ M := by exact_mod_cast u1
      have u2' : ((∑ c : Fin (2*Q), if c.val < Q then x c else 0 : ℕ):ℝ) ≤ M := by exact_mod_cast u2
      have u3 : (0:ℝ) ≤ ((∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0 : ℕ):ℝ) := Nat.cast_nonneg _
      have u4 : (0:ℝ) ≤ ((∑ c : Fin (2*Q), if c.val < Q then x c else 0 : ℕ):ℝ) := Nat.cast_nonneg _
      have u5 : (I₁:ℝ) + M ≤ I := by exact_mod_cast hI
      obtain ⟨v1, v2⟩ := abs_le.mp x3
      have := type_bound H hn hs hs' hY x i b1 b2 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [← hLd] at this
      refine le_trans ?_ this
      exact_mod_cast card_le_card fun Z hZ => by
        obtain ⟨hZ, z1, z2⟩ := mem_filter.mp hZ
        obtain ⟨w1, w2, -⟩ := hK Z hZ
        exact mem_filter.mpr ⟨mem_rk.mpr ⟨w1, w2, z1⟩, z2⟩
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum fun x _ => card_biUnion_le)))
  push_cast at h1
  have hrho : 0 < 1 - Real.exp (-L) := by
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  calc _ ≤ _ := h1
    _ ≤ ∑ x ∈ xs, ∑ i ∈ (range (d+1)).filter (fun i : ℕ => (i:ℝ) - J ≤ ζ x), Wd * Real.exp (L*(i-J)) * ∏ c, pw c (x c) :=
      sum_le_sum fun x _ => sum_le_sum fun i _ => hty x i
    _ = ∑ x ∈ xs, Wd * (∏ c, pw c (x c)) * ∑ i ∈ (range (d+1)).filter (fun i : ℕ => (i:ℝ) - J ≤ ζ x), Real.exp (L*(i-J)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ x ∈ xs, Wd * (∏ c, pw c (x c)) * (Real.exp (L*ζ x)/(1-Real.exp (-L))) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (geom_top hL _ _ _) (mul_nonneg hWd0 (prod_nonneg fun c _ => hpw c _))
    _ = Wd * (Real.exp (L*ε)/(1-Real.exp (-L))) * ∑ x ∈ xs, ∏ c, pw c (x c) * Real.exp (-(L*θ c)*(x c - η)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have : Real.exp (L*ζ x) = Real.exp (L*ε) * ∏ c, Real.exp (-(L*θ c)*(x c - η)) := by
        rw [← Real.exp_sum, ← Real.exp_add]; congr 1
        change L*(ε - _) = _
        rw [mul_sub, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1; exact sum_congr rfl fun c _ => by ring
      have e2 : ∏ c, pw c (x c) * Real.exp (-(L*θ c)*(x c - η)) = (∏ c, pw c (x c)) * ∏ c, Real.exp (-(L*θ c)*(x c - η)) := prod_mul_distrib
      rw [this, e2]
      generalize ∏ c, pw c (x c) = p1
      generalize ∏ c, Real.exp (-(L*θ c)*((x c:ℝ) - η)) = p2
      ring
    _ = Wd * (Real.exp (L*ε)/(1-Real.exp (-L))) * ∏ c, ∑ k ∈ range (M+1), pw c k * Real.exp (-(L*θ c)*(k - η)) := by
      congr 1; exact (prod_univ_sum (fun _ => range (M+1)) fun c k => pw c k * Real.exp (-(L*θ c)*((k:ℝ) - η))).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun c _ => sum_nonneg fun k _ => mul_nonneg (hpw c k) (Real.exp_pos _).le) fun c _ => ?_) (by positivity)
      set m := mu Q η A E c with hm
      have hm0 : 0 ≤ m := hmu c
      have e1 : ∀ k : ℕ, pw c k * Real.exp (-(L*θ c)*(k - η)) =
          Real.exp (-m + L*θ c*η) * ((m*Real.exp (-(L*θ c)))^k/(k.factorial:ℝ)) := by
        intro k
        change m^k/(k.factorial:ℝ) * Real.exp (-m) * _ = _
        rw [mul_pow, ← Real.exp_nat_mul, show -(L*θ c)*((k:ℝ) - η) = k * (-(L*θ c)) + L*θ c*η by ring, Real.exp_add, Real.exp_add]
        ring
      rw [sum_congr rfl fun k _ => e1 k, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; unfold ph; rw [← hm]; ring

end First45
