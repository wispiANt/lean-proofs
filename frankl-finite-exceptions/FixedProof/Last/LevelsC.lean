module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Joined.Last.LevelsB

@[expose] public section

/-! Lemma 24 (e): products of two sides. The form `1 + b D ⊗ D'` is at least `1 - 1/b` above degree one. -/
open Finset
open scoped BigOperators InnerProductSpace
set_option linter.unusedSectionVars false

namespace Last.Lev
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {I : Finset α} {I' : Finset β} {A A' : ℕ}

/-- the matrix of an operator -/
noncomputable def ker (T : E I A →ₗ[ℝ] E I A) (X Y : powersetCard A I) : ℝ := T (EuclideanSpace.single Y 1) X

theorem ker_apply (T : E I A →ₗ[ℝ] E I A) (g : E I A) (X : powersetCard A I) : T g X = ∑ Y, ker T X Y * g Y := by
  have h : g = ∑ Y, g Y • EuclideanSpace.single Y (1 : ℝ) := by
    ext X; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp
  conv_lhs => rw [h, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun Y _ => by rw [map_smul]; simp [ker, mul_comm]

/-- functions on pairs of sets -/
abbrev Fn (I : Finset α) (I' : Finset β) (A A' : ℕ) := powersetCard A I → powersetCard A' I' → ℝ

noncomputable def l1 (T : E I A →ₗ[ℝ] E I A) (F : Fn I I' A A') : Fn I I' A A' := fun X X' => T (WithLp.toLp 2 fun Y => F Y X') X
noncomputable def l2 (T : E I' A' →ₗ[ℝ] E I' A') (F : Fn I I' A A') : Fn I I' A A' := fun X X' => T (WithLp.toLp 2 (F X)) X'

theorem l1_l2 (T : E I A →ₗ[ℝ] E I A) (T' : E I' A' →ₗ[ℝ] E I' A') (F : Fn I I' A A') : l1 T (l2 T' F) = l2 T' (l1 T F) := by
  funext X X'
  simp only [l1, l2, ker_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem l1_comp (T S : E I A →ₗ[ℝ] E I A) (F : Fn I I' A A') : l1 T (l1 S F) = l1 (T ∘ₗ S) F := rfl
theorem l2_comp (T S : E I' A' →ₗ[ℝ] E I' A') (F : Fn I I' A A') : l2 T (l2 S F) = l2 (T ∘ₗ S) F := rfl

theorem l1_add (T : E I A →ₗ[ℝ] E I A) (F G : Fn I I' A A') : l1 T (F + G) = l1 T F + l1 T G := by
  funext X X'
  exact congrArg (fun z : E I A => z X) (map_add T (WithLp.toLp 2 fun Y => F Y X') (WithLp.toLp 2 fun Y => G Y X'))
theorem l1_smul (T : E I A →ₗ[ℝ] E I A) (c : ℝ) (F : Fn I I' A A') : l1 T (c • F) = c • l1 T F := by
  funext X X'
  exact congrArg (fun z : E I A => z X) (map_smul T c (WithLp.toLp 2 fun Y => F Y X'))

theorem l2_add (T : E I' A' →ₗ[ℝ] E I' A') (F G : Fn I I' A A') : l2 T (F + G) = l2 T F + l2 T G := by
  funext X X'
  exact congrArg (fun z : E I' A' => z X') (map_add T (WithLp.toLp 2 (F X)) (WithLp.toLp 2 (G X)))
theorem l2_smul (T : E I' A' →ₗ[ℝ] E I' A') (c : ℝ) (F : Fn I I' A A') : l2 T (c • F) = c • l2 T F := by
  funext X X'
  exact congrArg (fun z : E I' A' => z X') (map_smul T c (WithLp.toLp 2 (F X)))

/-- the sum of the products -/
def bil (F G : Fn I I' A A') : ℝ := ∑ X, ∑ X', F X X' * G X X'

/-- the component of degree `(i, l)` -/
noncomputable def comp (i l : ℕ) (F : Fn I I' A A') : Fn I I' A A' := l1 (pr I A i) (l2 (pr I' A' l) F)

theorem comp_sum (F : Fn I I' A A') : ∑ p ∈ range (A + 1) ×ˢ range (A' + 1), comp p.1 p.2 F = F := by
  funext X X'
  rw [sum_product_right]
  have h1 : ∀ (G : Fn I I' A A'), ∑ i ∈ range (A + 1), l1 (pr I A i) G X X' = G X X' := fun G => by
    have := congrArg (fun z : E I A => z X) (pr_sum (WithLp.toLp 2 fun Y => G Y X'))
    dsimp only at this
    rw [WithLp.ofLp_sum, Finset.sum_apply] at this; exact this
  have h2 : ∑ l ∈ range (A' + 1), l2 (pr I' A' l) F X X' = F X X' := by
    have := congrArg (fun z : E I' A' => z X') (pr_sum (WithLp.toLp 2 (F X)))
    dsimp only at this
    rw [WithLp.ofLp_sum, Finset.sum_apply] at this; exact this
  simp only [Finset.sum_apply]
  rw [← h2]; exact sum_congr rfl fun l _ => h1 _

theorem comp_orth {i l i' l' : ℕ} (h : (i, l) ≠ (i', l')) (F : Fn I I' A A') : bil (comp i l F) (comp i' l' F) = 0 := by
  by_cases hi : i = i'
  · have hl : l ≠ l' := fun e => h (by rw [hi, e])
    unfold bil comp
    rw [l1_l2, l1_l2]
    refine sum_eq_zero fun X _ => ?_
    have := L_orth hl (pr_mem (j := l) (WithLp.toLp 2 (l1 (pr I A i) F X))) (pr_mem (j := l') (WithLp.toLp 2 (l1 (pr I A i') F X)))
    rw [PiLp.inner_apply] at this
    rw [← this]; exact sum_congr rfl fun _ _ => by simp [l2, mul_comm]
  · unfold bil comp
    rw [sum_comm]
    refine sum_eq_zero fun X' _ => ?_
    have := L_orth hi (pr_mem (j := i) (WithLp.toLp 2 fun Y => l2 (pr I' A' l) F Y X'))
      (pr_mem (j := i') (WithLp.toLp 2 fun Y => l2 (pr I' A' l') F Y X'))
    rw [PiLp.inner_apply] at this
    rw [← this]; exact sum_congr rfl fun _ _ => by simp [l1, mul_comm]

theorem bil_sum {ι : Type*} (s : Finset ι) (F : ι → Fn I I' A A') (G : Fn I I' A A') : bil (∑ i ∈ s, F i) G = ∑ i ∈ s, bil (F i) G := by
  unfold bil
  simp only [Finset.sum_apply, sum_mul]
  rw [sum_comm]
  rw [sum_comm (s := s)]
  exact (sum_comm.trans (sum_congr rfl fun X _ => sum_comm))

theorem bil_comm (F G : Fn I I' A A') : bil F G = bil G F := by
  unfold bil; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem bil_smul (c : ℝ) (F G : Fn I I' A A') : bil (c • F) G = c * bil F G := by
  unfold bil; simp only [mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem bil_self (F : Fn I I' A A') : 0 ≤ bil F F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

/-- `D ⊗ D'` as a linear map -/
noncomputable def DD (I : Finset α) (I' : Finset β) (A A' : ℕ) : Fn I I' A A' →ₗ[ℝ] Fn I I' A A' where
  toFun F := l1 (D I A A) (l2 (D I' A' A') F)
  map_add' F G := by rw [l2_add, l1_add]
  map_smul' c F := by rw [l2_smul, l1_smul]; rfl

theorem DD_apply (F : Fn I I' A A') : DD I I' A A' F = l1 (D I A A) (l2 (D I' A' A') F) := rfl

theorem DD_comp (h : A + A ≤ I.card) (h' : A' + A' ≤ I'.card) (F : Fn I I' A A') (i l : ℕ) : DD I I' A A' (comp i l F) =
    (((-1) ^ i * cf I.card A A i) * ((-1) ^ l * cf I'.card A' A' l)) • comp i l F := by
  have h1 : ∀ G : Fn I I' A A', l1 (D I A A) (l1 (pr I A i) G) = ((-1) ^ i * cf I.card A A i) • l1 (pr I A i) G := fun G => by
    funext X X'; exact congrArg (fun z : E I A => z X) (D_scalar h (pr_mem (j := i) (WithLp.toLp 2 fun Y => G Y X')))
  have h2 : ∀ G : Fn I I' A A', l2 (D I' A' A') (l2 (pr I' A' l) G) = ((-1) ^ l * cf I'.card A' A' l) • l2 (pr I' A' l) G := fun G => by
    funext X X'; exact congrArg (fun z : E I' A' => z X') (D_scalar h' (pr_mem (j := l) (WithLp.toLp 2 (G X))))
  rw [DD_apply, comp, ← l1_l2 (pr I A i), h2, l1_smul, l1_smul, h1, smul_smul, mul_comm]

/-- affine functions of the two sets -/
def Aff (G : Fn I I' A A') : Prop := ∃ (a : ℝ) (c : α → ℝ) (c' : β → ℝ), ∀ X X', G X X' = a + ∑ x ∈ X.1, c x + ∑ x ∈ X'.1, c' x

theorem Aff.add {F G : Fn I I' A A'} (hF : Aff F) (hG : Aff G) : Aff (F + G) := by
  obtain ⟨a, c, c', h⟩ := hF; obtain ⟨b, e, e', h'⟩ := hG
  refine ⟨a + b, c + e, c' + e', fun X X' => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, h, h']; simp only [Pi.add_apply, sum_add_distrib]; ring

theorem Aff.sum {ι : Type*} (s : Finset ι) (F : ι → Fn I I' A A') (h : ∀ i ∈ s, Aff (F i)) : Aff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, fun X X' => by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem V_one {g : E I A} (h : g ∈ V I A 1) : ∃ a : ℝ, ∀ X, g X = a := by
  refine Submodule.span_induction (p := fun g _ => ∃ a : ℝ, ∀ X, g X = a) ?_ ⟨0, fun _ => rfl⟩ ?_ ?_ h
  · rintro _ ⟨J, ⟨_, h2⟩, rfl⟩
    have : J = ∅ := card_eq_zero.mp (by omega)
    subst this; exact ⟨1, fun X => by simp [sub]⟩
  · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, fun X => by rw [PiLp.add_apply, ha, hb]⟩
  · rintro c x _ ⟨a, ha⟩; exact ⟨c * a, fun X => by rw [PiLp.smul_apply, ha, smul_eq_mul]⟩

theorem V_two {g : E I A} (h : g ∈ V I A 2) : ∃ (a : ℝ) (c : α → ℝ), ∀ X, g X = a + ∑ x ∈ X.1, c x := by
  refine Submodule.span_induction (p := fun g _ => ∃ (a : ℝ) (c : α → ℝ), ∀ X, g X = a + ∑ x ∈ X.1, c x) ?_ ⟨0, 0, fun _ => by simp⟩ ?_ ?_ h
  · rintro _ ⟨J, ⟨_, h2⟩, rfl⟩
    rcases (by omega : J.card = 0 ∨ J.card = 1) with h | h
    · have := card_eq_zero.mp h
      subst this; exact ⟨1, 0, fun X => by simp [sub]⟩
    · obtain ⟨y, rfl⟩ := card_eq_one.mp h
      exact ⟨0, fun x => if x = y then 1 else 0, fun X => by simp [sub]⟩
  · rintro x y _ _ ⟨a, c, ha⟩ ⟨b, e, hb⟩
    exact ⟨a + b, c + e, fun X => by rw [PiLp.add_apply, ha, hb]; simp only [Pi.add_apply, sum_add_distrib]; ring⟩
  · rintro k x _ ⟨a, c, ha⟩
    exact ⟨k * a, k • c, fun X => by rw [PiLp.smul_apply, ha, smul_eq_mul, mul_add, mul_sum]; rfl⟩

theorem comp_aff {i l : ℕ} (h : i + l < 2) (F : Fn I I' A A') : Aff (comp i l F) := by
  rcases isEmpty_or_nonempty (powersetCard A I) with e | ⟨⟨X₀⟩⟩
  · exact ⟨0, 0, 0, fun X => (e.false X).elim⟩
  rcases isEmpty_or_nonempty (powersetCard A' I') with e | ⟨⟨X₁⟩⟩
  · exact ⟨0, 0, 0, fun _ X => (e.false X).elim⟩
  have c1 : ∀ X', (WithLp.toLp 2 fun X => comp i l F X X') ∈ V I A (i + 1) := fun X' => (pr_mem (j := i) _).1
  have c2 : ∀ X, (WithLp.toLp 2 (comp i l F X)) ∈ V I' A' (l + 1) := fun X => by
    rw [comp, l1_l2]; exact (pr_mem (j := l) _).1
  rcases (by omega : l = 0 ∨ i = 0) with rfl | rfl
  · obtain ⟨a, c, h1⟩ := V_two (V_mono (by omega : i + 1 ≤ 2) (c1 X₁))
    refine ⟨a, c, 0, fun X X' => ?_⟩
    obtain ⟨z, hz⟩ := V_one (c2 X)
    have := h1 X
    calc _ = z := hz X'
      _ = comp i 0 F X X₁ := (hz X₁).symm
      _ = _ := by simpa using this
  · obtain ⟨a, c, h1⟩ := V_two (V_mono (by omega : l + 1 ≤ 2) (c2 X₀))
    refine ⟨a, 0, c, fun X X' => ?_⟩
    obtain ⟨z, hz⟩ := V_one (c1 X')
    have := h1 X'
    calc _ = z := hz X
      _ = comp 0 l F X₀ X' := (hz X₀).symm
      _ = _ := by simpa using this

theorem bil_comp (F : Fn I I' A A') (u : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (hu : u ⊆ range (A + 1) ×ˢ range (A' + 1)) :
    bil F (∑ p ∈ u, w p • comp p.1 p.2 F) = ∑ p ∈ u, w p * bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
  rw [bil_comm, bil_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [bil_smul]; congr 1
  have h1 : bil (∑ q ∈ range (A + 1) ×ˢ range (A' + 1), comp q.1 q.2 F) (comp p.1 p.2 F) = bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
    rw [bil_sum]
    exact sum_eq_single p (fun q _ hq => comp_orth hq F) (fun hq => absurd (hu hp) hq)
  rw [comp_sum] at h1
  rw [bil_comm]; exact h1

theorem bil_part (F : Fn I I' A A') (u : Finset (ℕ × ℕ)) :
    bil (∑ p ∈ u, comp p.1 p.2 F) (∑ p ∈ u, comp p.1 p.2 F) = ∑ p ∈ u, bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
  rw [bil_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [bil_comm, bil_sum]
  exact sum_eq_single p (fun q _ hq => comp_orth hq F) (fun hq => absurd hp hq)

theorem coef_ge {b x y : ℝ} (hb : 1 < b) {i l : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ (1 / b) ^ i) (hy' : y ≤ (1 / b) ^ l) :
    (if 2 ≤ i + l then 1 - 1 / b else 0) ≤ 1 + b * (((-1) ^ i * x) * ((-1) ^ l * y)) := by
  have b0 : 0 < b := by linarith
  have q1 : 1 / b ≤ 1 := by rw [div_le_one b0]; exact hb.le
  have q0 : 0 < 1 / b := by positivity
  have e : ((-1 : ℝ) ^ i * x) * ((-1) ^ l * y) = (-1) ^ (i + l) * (x * y) := by rw [pow_add]; ring
  have xy : x * y ≤ (1 / b) ^ (i + l) := by rw [pow_add]; gcongr
  have xy0 : 0 ≤ x * y := by positivity
  have bq : b * (1 / b) = 1 := by field_simp
  have lo : -(x * y) ≤ (-1 : ℝ) ^ (i + l) * (x * y) := by
    rcases neg_one_pow_eq_or ℝ (i + l) with h | h <;> rw [h] <;> linarith
  rw [e]
  split
  · next h =>
    have : (1 / b) ^ (i + l) ≤ (1 / b) ^ 2 := pow_le_pow_of_le_one q0.le q1 h
    have h2 : b * (x * y) ≤ 1 / b := by
      calc _ ≤ b * (1 / b) ^ 2 := by gcongr; exact xy.trans this
        _ = 1 / b * (b * (1 / b)) := by ring
        _ = _ := by rw [bq, mul_one]
    have := mul_le_mul_of_nonneg_left lo b0.le
    linarith
  · next h =>
    rcases (by omega : i + l = 0 ∨ i + l = 1) with h | h
    · rw [h]; have := mul_nonneg b0.le xy0; simpa using by linarith
    · rw [h] at xy lo ⊢
      have : b * (x * y) ≤ 1 := by
        calc _ ≤ b * (1 / b) ^ 1 := by gcongr
          _ = 1 := by rw [pow_one, bq]
      have := mul_le_mul_of_nonneg_left lo b0.le
      linarith

/-- above degree one, `1 + b D ⊗ D' ≥ 1 - 1/b` -/
theorem form_ge {b : ℝ} (hb : 1 < b) (h : A + A ≤ I.card) (h' : A' + A' ≤ I'.card)
    (hc : ∀ j, cf I.card A A j ≤ (1 / b) ^ j) (hc' : ∀ j, cf I'.card A' A' j ≤ (1 / b) ^ j) (F : Fn I I' A A') :
    ∃ G R : Fn I I' A A', Aff G ∧ F = G + R ∧ (1 - 1 / b) * bil R R ≤ bil F F + b * bil F (DD I I' A A' F) := by
  classical
  have e1 : DD I I' A A' F = ∑ p ∈ range (A + 1) ×ˢ range (A' + 1),
      (((-1) ^ p.1 * cf I.card A A p.1) * ((-1) ^ p.2 * cf I'.card A' A' p.2)) • comp p.1 p.2 F := by
    conv_lhs => rw [← comp_sum F, map_sum]
    exact sum_congr rfl fun p _ => DD_comp h h' F p.1 p.2
  have e2 : bil F F = ∑ p ∈ range (A + 1) ×ˢ range (A' + 1), bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
    have := bil_part F (range (A + 1) ×ˢ range (A' + 1))
    rwa [comp_sum] at this
  refine ⟨∑ p ∈ (range (A + 1) ×ˢ range (A' + 1)).filter (fun p => ¬ 2 ≤ p.1 + p.2), comp p.1 p.2 F,
    ∑ p ∈ (range (A + 1) ×ˢ range (A' + 1)).filter (fun p => 2 ≤ p.1 + p.2), comp p.1 p.2 F,
    Aff.sum _ _ fun p hp => comp_aff (by have := (mem_filter.mp hp).2; omega) F, ?_, ?_⟩
  · rw [add_comm, sum_filter_add_sum_filter_not, comp_sum]
  · rw [bil_part, e1, bil_comp F _ _ subset_rfl, e2, mul_sum, mul_sum, ← sum_add_distrib, sum_filter]
    refine sum_le_sum fun p _ => ?_
    have := mul_le_mul_of_nonneg_right (coef_ge hb (cf_nonneg I.card A A p.1) (cf_nonneg I'.card A' A' p.2) (hc _) (hc' _))
      (bil_self (comp p.1 p.2 F))
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    split <;> simp

end Last.Lev
