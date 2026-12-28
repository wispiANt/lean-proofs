module

public import Joined.Long.MassBalance
public import Joined.Long.MassPrefix

@[expose] public section

/-! The error of the local masses, uniformly over the second offset, for one split. One bound
`orderMax` for the four partial sums serves all offsets, and `massError` is a polynomial of
degree two in it, so its mean needs the second moment only. -/



open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} (b : Split a)

/-- The bound of the partial sums of the coefficients and of their centered squares. -/
noncomputable def orderMax (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (H : ℕ) (o : ChainOrders b) : ℝ :=
  (prefixMax (innerCoeff b hm c) b.K H o.1 + prefixMax (centeredSquare (innerCoeff b hm c)) b.K H o.1) +
  (prefixMax (outerCoeff b hm c) b.g H o.2 + prefixMax (centeredSquare (outerCoeff b hm c)) b.g H o.2)

theorem expect_orders (F : Equiv.Perm (Fin b.m) → ℝ) (G : Equiv.Perm (Fin b.N) → ℝ) :
    𝔼 o : ChainOrders b, (F o.1 + G o.2) = 𝔼 e, F e + 𝔼 e, G e := by
  rw [← univ_product_univ, expect_product]
  simp only [expect_add_distrib, expect_const univ_nonempty]

theorem orderMax_moment (hm : b.m ≤ a.n) {c : Fin a.n → ℝ} (hc : CenteredOnParts b c) {C E : ℝ}
    {H : ℕ} (hC : ∀ x, |c x| ≤ C) (hK : 2 ≤ b.K - H) (hg : 2 ≤ b.g - H)
    (hm' : (b.K + H) + (b.K + H) ≤ b.m) (hN : (b.g + H) + (b.g + H) ≤ b.N)
    (hE : ((b.K : ℝ) / b.m) * ∑ x, (c x)^2 ≤ E) (hE' : ((b.g : ℝ) / b.N) * ∑ x, (c x)^2 ≤ E) :
    𝔼 o : ChainOrders b, (orderMax b hm c H o)^2 ≤ 32832 * (1 + C^2) * E := by
  obtain ⟨hI, hO⟩ := centered_inner b hm hc
  obtain ⟨sI, sO⟩ := inner_square_le b hm c
  have part {n k : ℕ} {d : Fin n → ℝ} (hk : 2 ≤ k - H) (hn : (k + H) + (k + H) ≤ n)
      (hd : ∑ x, d x = 0) (hdC : ∀ x, |d x| ≤ C) (hs : ∑ x, (d x)^2 ≤ ∑ x, (c x)^2)
      (he : ((k : ℝ) / n) * ∑ x, (c x)^2 ≤ E) :
      𝔼 o, (prefixMax d k H o)^2 ≤ 4104 * E ∧
        𝔼 o, (prefixMax (centeredSquare d) k H o)^2 ≤ 4104 * (C^2 * E) := by
    have h0 : (0:ℝ) ≤ (k:ℝ) / n := by positivity
    have h1 := (mul_le_mul_of_nonneg_left hs h0).trans he
    refine ⟨(prefixMax_moment hk hn hd).trans (by linarith), ?_⟩
    refine (prefixMax_moment hk hn (centeredSquare_sum (by omega) d)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (centeredSquare_energy (by omega) hdC) h0
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
    nlinarith only [h2, h3]
  obtain ⟨a1, a2⟩ := part hK hm' hI (fun x => hC _) sI hE
  obtain ⟨a3, a4⟩ := part hg hN hO (fun x => hC _) sO hE'
  have h : 𝔼 o : ChainOrders b, (orderMax b hm c H o)^2 ≤ 𝔼 o : ChainOrders b,
      ((4 * (prefixMax (innerCoeff b hm c) b.K H o.1)^2 +
        4 * (prefixMax (centeredSquare (innerCoeff b hm c)) b.K H o.1)^2) +
      (4 * (prefixMax (outerCoeff b hm c) b.g H o.2)^2 +
        4 * (prefixMax (centeredSquare (outerCoeff b hm c)) b.g H o.2)^2)) := by
    refine expect_le_expect fun o _ => ?_
    unfold orderMax
    generalize prefixMax (innerCoeff b hm c) b.K H o.1 = x
    generalize prefixMax (centeredSquare (innerCoeff b hm c)) b.K H o.1 = y
    generalize prefixMax (outerCoeff b hm c) b.g H o.2 = z
    generalize prefixMax (centeredSquare (outerCoeff b hm c)) b.g H o.2 = w
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-w), sq_nonneg (y-z),
      sq_nonneg (y-w), sq_nonneg (z-w)]
  rw [expect_orders b (fun e => 4 * (prefixMax (innerCoeff b hm c) b.K H e)^2 +
        4 * (prefixMax (centeredSquare (innerCoeff b hm c)) b.K H e)^2)
      (fun e => 4 * (prefixMax (outerCoeff b hm c) b.g H e)^2 +
        4 * (prefixMax (centeredSquare (outerCoeff b hm c)) b.g H e)^2)] at h
  simp only [expect_add_distrib, ← mul_expect] at h
  linarith

/-- The coefficients of `massError` as a polynomial in `D`. -/
noncomputable def massConst (θ θ' C C₀ P : ℝ) (L : ℕ) : ℝ :=
  C₀ * ((4 * C * b.K * θ / P^3 + θ / P^2) + (4 * C * b.g * θ' / P^3 + θ' / P^2)) +
    (3 * (L + 1) * θ / P^2 + 3 * (L + 1) * θ' / P^2) / 2

noncomputable def massLinear (P : ℝ) (L : ℕ) : ℝ :=
  (L / b.K + L / b.g + imbalance b) / P + 1 / P^2

noncomputable def massSquare (P : ℝ) : ℝ := (1 / b.K + 1 / b.g) / P^2 / 2

theorem massError_eq (θ θ' C C₀ P D : ℝ) (L : ℕ) : massError b θ θ' C C₀ P D L =
    massConst b θ θ' C C₀ P L + massLinear b P L * D + massSquare b P * D^2 := by
  unfold massError massConst massLinear massSquare imbalance
  ring

/-- The mean of the error for a second moment `V` and any scale `S`. -/
noncomputable def meanError (θ θ' C C₀ P S V : ℝ) (L : ℕ) : ℝ :=
  massConst b θ θ' C C₀ P L + massLinear b P L * ((S + V / S) / 2) + massSquare b P * V

theorem massError_mean {θ θ' C C₀ P S V : ℝ} {L : ℕ} (hP : 0 < P) (hS : 0 < S)
    (D : ChainOrders b → ℝ) (hV : 𝔼 o, (D o)^2 ≤ V) :
    𝔼 o, massError b θ θ' C C₀ P (D o) L ≤ meanError b θ θ' C C₀ P S V L := by
  have hl : 0 ≤ massLinear b P L := by
    unfold massLinear imbalance; positivity
  have hq : 0 ≤ massSquare b P := by unfold massSquare; positivity
  have h1 : 𝔼 o, D o ≤ (S + V / S) / 2 := by
    have h2 : 𝔼 o, D o ≤ 𝔼 o : ChainOrders b, (S / 2 + 1 / (2 * S) * (D o)^2) := by
      refine expect_le_expect fun o _ => ?_
      have h3 : 0 ≤ 1 / (2 * S) * (D o - S)^2 := by positivity
      have h4 : 1 / (2 * S) * (D o - S)^2 = S / 2 + 1 / (2 * S) * (D o)^2 - D o := by
        field_simp; ring
      linarith
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect] at h2
    have h5 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 1 / (2 * S) by positivity)
    have h6 : (S + V / S) / 2 = S / 2 + 1 / (2 * S) * V := by field_simp
    linarith
  simp only [massError_eq, expect_add_distrib, expect_const univ_nonempty, ← mul_expect]
  unfold meanError
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hl))
    (mul_le_mul_of_nonneg_left hV hq)

open Classical in
/-- **32.6(1) uniformly in the second offset**, for one split and any stop `T` with `|T| ≤ H`. -/
theorem local_mass_uniform : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {c : Fin a.n → ℝ} {P C A E S η : ℝ} {χ : ℝ → ℝ} {H N : ℕ} (T : ChainOrders b → ℤ),
    SmoothCut χ A → 0 < P → 0 < S → 0 < η → CenteredOnParts b c → (∀ x, |c x| ≤ C) →
    4 ≤ b.K → 4 ≤ b.g → 9 * b.K ≤ b.m → 9 * b.g ≤ b.N → 4 * (N + H) ≤ b.K → 4 * (N + H) ≤ b.g →
    ((b.K : ℝ) / b.m) * ∑ x, (c x)^2 ≤ E → ((b.g : ℝ) / b.N) * ∑ x, (c x)^2 ≤ E →
    (∀ o, |T o| ≤ (H : ℤ)) →
    𝔼 o : ChainOrders b, (if ∃ z ∈ Icc (-(N : ℤ)) N, η < |(T o : ℝ)| *
        |localMass b hm c P χ o (T o) (z - T o) - localLimit χ ((b.K : ℝ) / ((b.m : ℝ) - b.K))
          (Real.sqrt (localVariance b (innerCoeff b hm c) (outerCoeff b hm c) P))
          (score c ((chainOfOrders o).row (T o)) / P)| then (1:ℝ) else 0) ≤
      H * A / η * meanError b (meanSquare (innerCoeff b hm c)) (meanSquare (outerCoeff b hm c))
        C C₀ P S (32832 * (1 + C^2) * E) (N + H) := by
  obtain ⟨C₀, hC₀, hloc⟩ := local_mass_error
  refine ⟨C₀, hC₀, ?_⟩
  intro a b hm c P C A E S η χ H N T hχ hP hS hη hcen hC hK hg hm9 hN9 hLK hLg hE hE' hT
  obtain ⟨hI, hO⟩ := centered_inner b hm hcen
  have hA := hχ.pos
  have hmom := orderMax_moment b hm hcen (H := H) hC (by omega) (by omega) (by omega) (by omega) hE hE'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (massError_mean b hP hS _ hmom)
    (show 0 ≤ H * A / η by positivity))
  rw [mul_expect]
  refine expect_le_expect fun o _ => ?_
  have ht := abs_le.mp (hT o)
  have key (z : ℤ) (hz : z ∈ Icc (-(N : ℤ)) N) := by
    have hz' := mem_Icc.mp hz
    have p1 := prefixMax_nonneg (innerCoeff b hm c) b.K H o.1
    have p2 := prefixMax_nonneg (centeredSquare (innerCoeff b hm c)) b.K H o.1
    have p3 := prefixMax_nonneg (outerCoeff b hm c) b.g H o.2
    have p4 := prefixMax_nonneg (centeredSquare (outerCoeff b hm c)) b.g H o.2
    have m1 (d : Fin b.m → ℝ) := prefix_le_max d (k := b.K) (W := H) (j := ((b.K : ℤ) + T o).toNat)
      (by omega) (by omega) (by omega) (by omega) (by omega) o.1
    have m2 (d : Fin b.N → ℝ) := prefix_le_max d (k := b.g) (W := H) (j := ((b.g : ℤ) - T o).toNat)
      (by omega) (by omega) (by omega) (by omega) (by omega) o.2
    exact hloc b hm c (D := orderMax b hm c H o) (L := N + H) o (T o) (z - T o) hχ hP hC hI hO
      ⟨hK, hm9, hLK, by omega, by omega⟩ ⟨hg, hN9, hLg, by omega, by omega⟩
      ((m1 _).trans (by unfold orderMax; linarith)) ((m2 _).trans (by unfold orderMax; linarith))
      ((m1 (centeredSquare (innerCoeff b hm c))).trans (by unfold orderMax; linarith))
      ((m2 (centeredSquare (outerCoeff b hm c))).trans (by unfold orderMax; linarith))
  set M := massError b (meanSquare (innerCoeff b hm c)) (meanSquare (outerCoeff b hm c)) C C₀ P
    (orderMax b hm c H o) (N + H)
  have hM : 0 ≤ A * M := (abs_nonneg _).trans (key 0 (mem_Icc.mpr ⟨by omega, by omega⟩))
  split_ifs with h
  · obtain ⟨z, hz, h⟩ := h
    have hTo : |(T o : ℝ)| ≤ H := by exact_mod_cast hT o
    have h1 := h.trans_le (mul_le_mul hTo (key z hz) (abs_nonneg _) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith
  · have : 0 ≤ (H:ℝ) / η * (A * M) := by positivity
    calc (0:ℝ) ≤ (H:ℝ) / η * (A * M) := this
      _ = _ := by ring

end WindowLong
