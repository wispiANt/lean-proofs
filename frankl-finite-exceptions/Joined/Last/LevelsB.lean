module

public import Joined.Last.Levels

@[expose] public section

universe u v w

/-! Lemma 24 (a): the operator `D` of disjoint sets. -/
open Finset
open scoped BigOperators InnerProductSpace
set_option linter.unusedSectionVars false

namespace Last.Lev
variable {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {A B j : ℕ}

variable (I) in
/-- `(D g)(X)` = the mean of `g(Y)` over the `B`-subsets `Y` of `I` that are disjoint from `X` -/
noncomputable def dis (B : ℕ) : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) where
  toFun g X := realExpect (powersetCard B (I \ X)) g
  map_add' f g := by funext X; exact expect_add_distrib _ _ _
  map_smul' c g := by funext X; exact (mul_expect _ _ _).symm

theorem dis_apply (g : Finset α → ℝ) (X : Finset α) : dis I B g X = 𝔼 Y ∈ powersetCard B (I \ X), g Y := rfl

/-- the share of the `B`-subsets that contain `J` -/
theorem contain {S J : Finset α} (hJ : J ⊆ S) (hB : B ≤ S.card) :
    𝔼 Y ∈ powersetCard B S, sub J Y = (B.descFactorial J.card : ℝ) / S.card.descFactorial J.card := by
  have hs := card_le_card hJ
  have hc : (0 : ℝ) < S.card.choose B := by exact_mod_cast Nat.choose_pos hB
  have hd : (0 : ℝ) < S.card.descFactorial J.card := by exact_mod_cast Nat.descFactorial_pos.mpr hs
  rw [expect_eq_sum_div_card, card_powersetCard]
  unfold sub; rw [sum_boole]
  rcases lt_or_ge B J.card with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, filter_eq_empty_iff.mpr]
    · simp
    · intro Y hY hJY
      have := card_le_card hJY; rw [(mem_powersetCard.mp hY).2] at this; omega
  have e : ((powersetCard B S).filter (J ⊆ ·)).card = (S.card - J.card).choose (B - J.card) := by
    rw [← card_sdiff_of_subset hJ, ← card_powersetCard]
    refine card_bij' (fun Y _ => Y \ J) (fun Z _ => Z ∪ J) ?_ ?_ ?_ ?_
    · intro Y hY
      rw [mem_filter, mem_powersetCard] at hY
      rw [mem_powersetCard, card_sdiff_of_subset hY.2, hY.1.2]
      exact ⟨sdiff_subset_sdiff hY.1.1 subset_rfl, rfl⟩
    · intro Z hZ
      rw [mem_powersetCard] at hZ
      rw [mem_filter, mem_powersetCard, card_union_of_disjoint (disjoint_of_subset_left hZ.1 sdiff_disjoint), hZ.2]
      exact ⟨⟨union_subset (hZ.1.trans sdiff_subset) hJ, by omega⟩, subset_union_right⟩
    · intro Y hY; exact sdiff_union_of_subset (mem_filter.mp hY).2
    · intro Z hZ
      rw [mem_powersetCard] at hZ
      exact union_sdiff_cancel_right (disjoint_of_subset_left hZ.1 sdiff_disjoint)
  rw [e, div_eq_div_iff hc.ne' hd.ne']
  have h1 := Nat.choose_mul (n := S.card) h
  have h2 := Nat.descFactorial_eq_factorial_mul_choose B J.card
  have h3 := Nat.descFactorial_eq_factorial_mul_choose S.card J.card
  rw [h2, h3]
  have h1' : ((S.card).choose B : ℝ) * B.choose J.card = S.card.choose J.card * (S.card - J.card).choose (B - J.card) := by
    exact_mod_cast h1
  push_cast; linear_combination -(J.card.factorial : ℝ) * h1'

/-- inclusion–exclusion: `1_{J ∩ X = ∅} = Σ_{J' ⊂ J} (-1)^{|J'|} 1_{J' ⊂ X}` -/
theorem disj_eq (J X : Finset α) : (if Disjoint J X then (1 : ℝ) else 0) = ∑ J' ∈ J.powerset, (-1) ^ J'.card * sub J' X := by
  have h : ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card * sub J' X = ∑ J' ∈ (J ∩ X).powerset, (-1 : ℝ) ^ J'.card := by
    unfold sub; simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]; congr 1
    ext K; simp only [mem_filter, mem_powerset, subset_inter_iff]
  have h2 := sum_powerset_neg_one_pow_card (x := J ∩ X)
  have h3 : ∑ J' ∈ (J ∩ X).powerset, (-1 : ℝ) ^ J'.card = if J ∩ X = ∅ then 1 else 0 := by exact_mod_cast h2
  rw [h, h3]; simp only [disjoint_iff_inter_eq_empty]

/-- `1_{J ∩ X = ∅} ≡ (-1)^{|J|} 1_{J ⊂ X}` modulo lower levels -/
theorem disj_mem {J : Finset α} (hJ : J ⊆ I) :
    res I A (fun X => if Disjoint J X then 1 else 0) - (-1 : ℝ) ^ J.card • res I A (sub J) ∈ V I A J.card := by
  have e : (fun X => if Disjoint J X then (1 : ℝ) else 0) = ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card • sub J' := by
    funext X; rw [disj_eq, Finset.sum_apply]; rfl
  rw [e, map_sum, ← sum_erase_add _ _ (mem_powerset_self J), map_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun K hK => ?_
  rw [mem_erase, mem_powerset] at hK
  rw [map_smul]
  exact Submodule.smul_mem _ _ (sub_mem (hK.2.trans hJ) (card_lt_card (hK.2.ssubset_of_ne hK.1)))

/-- the coefficient of `D` on the generators of degree `j` -/
noncomputable def cf (M A B j : ℕ) : ℝ := (B.descFactorial j : ℝ) / (M - A).descFactorial j

theorem dis_sub {J X : Finset α} (hJ : J ⊆ I) (hX : X ∈ powersetCard A I) (hAB : A + B ≤ I.card) :
    dis I B (sub J) X = cf I.card A B J.card * if Disjoint J X then 1 else 0 := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  have hc : (I \ X).card = I.card - A := by rw [card_sdiff_of_subset h1, h2]
  rw [dis_apply]
  split
  · next h =>
    rw [contain (subset_sdiff.mpr ⟨hJ, h⟩) (by omega), hc, mul_one]; rfl
  · next h =>
    rw [mul_zero]
    refine expect_eq_zero fun Y hY => ite_eq_right fun hJY => h ?_
    exact (subset_sdiff.mp (hJY.trans (mem_powersetCard.mp hY).1)).2

variable (I) in
/-- `D` from functions on `B`-sets to functions on `A`-sets -/
noncomputable def D (A B : ℕ) : E I B →ₗ[ℝ] E I A := res I A ∘ₗ dis I B ∘ₗ ext I B

theorem dis_congr {f g : Finset α → ℝ} (h : ∀ Y ∈ powersetCard B I, f Y = g Y) (X : Finset α) : dis I B f X = dis I B g X :=
  expect_congr rfl fun Y hY => h Y (mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hY).1.trans sdiff_subset, (mem_powersetCard.mp hY).2⟩)

theorem D_res (g : Finset α → ℝ) : D I A B (res I B g) = res I A (dis I B g) :=
  res_congr fun X _ => dis_congr (fun _ hY => ext_res g hY) X

/-- `D` is triangular -/
theorem D_sub {J : Finset α} (hJ : J ⊆ I) (hAB : A + B ≤ I.card) :
    D I A B (res I B (sub J)) - ((-1) ^ J.card * cf I.card A B J.card) • res I A (sub J) ∈ V I A J.card := by
  rw [D_res, res_congr (g := cf I.card A B J.card • fun X => if Disjoint J X then 1 else 0) fun X hX => dis_sub hJ hX hAB,
    map_smul, mul_comm, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (disj_mem hJ)

theorem D_mem (hAB : A + B ≤ I.card) {i : ℕ} {x : E I B} (hx : x ∈ V I B i) : D I A B x ∈ V I A i := by
  refine Submodule.span_induction (p := fun y _ => D I A B y ∈ V I A i) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨J, ⟨h1, h2⟩, rfl⟩
    have := Submodule.add_mem _ (V_mono h2.le (D_sub h1 hAB)) (Submodule.smul_mem _ ((-1) ^ J.card * cf I.card A B J.card) (sub_mem (A := A) h1 h2))
    rwa [sub_add_cancel] at this
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- the adjoint of `D_{A,B}` is a multiple of `D_{B,A}` -/
theorem D_adj (hAB : A + B ≤ I.card) (g : E I B) (f : E I A) :
    (I.card - A).choose B * ⟪D I A B g, f⟫_ℝ = (I.card - B).choose A * ⟪g, D I B A f⟫_ℝ := by
  rw [← res_ext g, ← res_ext f, D_res, D_res, inner_res, inner_res, mul_sum, mul_sum]
  set f' := ext I A f; set g' := ext I B g
  have h1 : ∀ X ∈ powersetCard A I, ((I.card - A).choose B : ℝ) * (dis I B g' X * f' X) =
      ∑ Y ∈ powersetCard B I, if Disjoint X Y then f' X * g' Y else 0 := fun X hX => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
    have hc : (I \ X).card = I.card - A := by rw [card_sdiff_of_subset h1, h2]
    have h0 : (0 : ℝ) < (I.card - A).choose B := by exact_mod_cast Nat.choose_pos (by omega)
    rw [dis_apply, expect_eq_sum_div_card, card_powersetCard, hc, ← sum_filter]
    have : (powersetCard B I).filter (Disjoint X) = powersetCard B (I \ X) := by
      ext Y; rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_sdiff, disjoint_comm]; tauto
    rw [this, ← mul_sum]; field_simp
  have h2 : ∀ Y ∈ powersetCard B I, ((I.card - B).choose A : ℝ) * (g' Y * dis I A f' Y) =
      ∑ X ∈ powersetCard A I, if Disjoint X Y then f' X * g' Y else 0 := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hY
    have hc : (I \ Y).card = I.card - B := by rw [card_sdiff_of_subset h1, h2]
    have h0 : (0 : ℝ) < (I.card - B).choose A := by exact_mod_cast Nat.choose_pos (by omega)
    rw [dis_apply, expect_eq_sum_div_card, card_powersetCard, hc, ← sum_filter]
    have : (powersetCard A I).filter (Disjoint · Y) = powersetCard A (I \ Y) := by
      ext X; rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_sdiff]; tauto
    rw [this, ← sum_mul]; field_simp
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]

theorem DD_symm (hAB : A + B ≤ I.card) : (D I A B ∘ₗ D I B A).IsSymmetric := fun f g => by
  have h0 : (0 : ℝ) < (I.card - A).choose B := by exact_mod_cast Nat.choose_pos (by omega)
  refine mul_left_cancel₀ h0.ne' ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D_adj hAB, real_inner_comm _ f, D_adj hAB, real_inner_comm]

variable (A B) in
/-- `τ_j² = (A)_j (B)_j / ((M - A)_j (M - B)_j)` -/
noncomputable def tsq (M j : ℕ) : ℝ := cf M A B j * cf M B A j

/-- Lemma 24 (a): `D D*` is the scalar `τ_j²` on `𝓛_j` -/
theorem DD_scalar (hAB : A + B ≤ I.card) {x : E I A} (hx : x ∈ L I A j) : D I A B (D I B A x) = tsq A B I.card j • x := by
  refine scalar (T := D I A B ∘ₗ D I B A) (DD_symm hAB) (μ := tsq A B I.card) (fun J hJ => ?_) hx
  have h1 := D_mem hAB (D_sub (A := B) (B := A) hJ (by omega))
  have h2 := Submodule.smul_mem _ ((-1) ^ J.card * cf I.card B A J.card) (D_sub (A := A) (B := B) hJ hAB)
  have h3 := Submodule.add_mem _ h1 h2
  convert h3 using 1
  have e : (-1 : ℝ) ^ J.card * (-1) ^ J.card = 1 := by rw [← mul_pow]; simp
  rw [LinearMap.comp_apply, map_sub, map_smul, smul_sub, smul_smul,
    show (-1 : ℝ) ^ J.card * cf I.card B A J.card * ((-1) ^ J.card * cf I.card A B J.card) = tsq A B I.card J.card by
      unfold tsq; linear_combination cf I.card B A J.card * cf I.card A B J.card * e]
  abel

/-- Lemma 24 (a): if `A = B` then `D = (-1)^j τ_j` on `𝓛_j` -/
theorem D_scalar (hAB : A + A ≤ I.card) {x : E I A} (hx : x ∈ L I A j) : D I A A x = ((-1) ^ j * cf I.card A A j) • x := by
  refine scalar (T := D I A A) (fun f g => ?_) (μ := fun j => (-1) ^ j * cf I.card A A j) (fun J hJ => D_sub hJ hAB) hx
  have h0 : (0 : ℝ) < (I.card - A).choose A := by exact_mod_cast Nat.choose_pos (by omega)
  exact mul_left_cancel₀ h0.ne' (D_adj hAB f g)

theorem cf_nonneg (M A B j : ℕ) : 0 ≤ cf M A B j := by unfold cf; positivity

/-- `τ_j ≤ ρ^j` -/
theorem cf_le {M : ℕ} (hAB : A + B ≤ M) (hA : A < M) : cf M A B j ≤ ((B : ℝ) / (M - A : ℕ)) ^ j := by
  induction j with
  | zero => simp [cf]
  | succ j ih =>
    have e : cf M A B (j + 1) = ((B - j : ℕ) : ℝ) / (M - A - j : ℕ) * cf M A B j := by
      unfold cf; rw [Nat.descFactorial_succ, Nat.descFactorial_succ]; push_cast; rw [mul_div_mul_comm]
    have M0 : (0 : ℝ) < (M - A : ℕ) := by exact_mod_cast (by omega : 0 < M - A)
    rw [e, pow_succ']
    refine mul_le_mul ?_ ih (cf_nonneg _ _ _ _) (by positivity)
    rcases Nat.lt_or_ge j (M - A) with h | h
    · have : (0 : ℝ) < (M - A - j : ℕ) := by exact_mod_cast (by omega : 0 < M - A - j)
      rw [div_le_div_iff₀ this M0]
      norm_cast
      rcases Nat.le_total B j with h2 | h2
      · rw [Nat.sub_eq_zero_of_le h2, zero_mul]; exact Nat.zero_le _
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h.le
        rw [hc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        have : b ≤ c := by omega
        nlinarith
    · rw [Nat.sub_eq_zero_of_le h]; simp; positivity

end Last.Lev
