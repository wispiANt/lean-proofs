module

public import Joined.Short.InclusionSum
public import Joined.Short.LargeSequence

@[expose] public section

/-! Summary 27.2 with the designations of 25.3, stated for a sequence. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

/-- `𝖡₂ = 1 + α S²`. -/
noncomputable def budgetTwo {a : Parameters} (b : Split a) (S : ℝ) : ℝ := 1 + b.α * S^2

/-- The conditions of 25.3(b) on the weights of `N` designations on the part `A`: a lower
bound, bounded oscillation, and size `τ`, at the slot density `(N + r) / |A|`. -/
structure PartTilt {n : ℕ} (A : Row n) (r : ℕ) (w : Fin n → ℝ) (N : ℕ) (D τ : ℝ) : Prop where
  lower : ∀ x ∈ A, 1 / D ≤ w x
  osc : ∀ x ∈ A, ∀ y ∈ A, ((N : ℝ) + r) / A.card * |w x - w y| ≤ D
  square : (((N : ℝ) + r) / A.card)^2 * ∑ x ∈ A, (w x - 1)^2 ≤ r * τ^2

/-- The inclusion probabilities of `N₁` weighted holes and `N₂` weighted repeats. -/
noncomputable def partInclusion {a : Parameters} (b : Split a) (w : Fin a.n → ℝ) (N₁ N₂ : ℕ)
    (x : Fin a.n) : ℝ :=
  if x.val < b.m then wincl (initialSegment a.n b.m) w N₁ {x}
  else wincl (initialSegment a.n b.m)ᶜ w N₂ {x}

/-- The last sentence of Summary 27.2, for the linear part of the cutoff: marks on at most
`r / 500` of the designations of a part, or on all of them (`t - z` holes, `t + u - z`
repeats), do not raise the averaged mean above `o(𝖡₂)`. By 25.3(c) holes change the averaged
mean of the score by `-r⁻¹ ∑ c π`, repeats by `r⁻¹ ∑ c π`. -/
def DesignationBound (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop :=
  ∃ z : ℕ → ℕ, (∀ᶠ i in atTop, 1000 * z i ≤ (s.params i).r + 1000 ∧ z i ≤ (s.params i).t) ∧
    ∀ D : ℝ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let P := initialSegment (s.params i).n b.m
      let τ := D * budgetTwo b (S i) / S i
      ∀ (w : Fin (s.params i).n → ℝ) (N₁ N₂ : ℕ),
        (N₁ = (s.params i).t - z i ∨ 500 * N₁ ≤ (s.params i).r) →
        (N₂ = (s.params i).t + (s.params i).u.toNat - z i ∨ 500 * N₂ ≤ (s.params i).r) →
        PartTilt P (s.params i).r w N₁ D τ → PartTilt Pᶜ (s.params i).r w N₂ D τ →
        μ i - (∑ x, signedCoeff b.m (c i) x * partInclusion b w N₁ N₂ x) / (s.params i).r ≤
          ε * budgetTwo b (S i)

/-- **Summary 27.2** for the clip `[-M, L]`, with 24.1 and 24.5 for its coefficients. -/
structure ClipSummary (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop extends LinearCutoff s K S M L μ c where
  fourth : FourthMoment s K S M L
  ceiling : ∀ᶠ i in atTop, ∀ x, signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ≤ 1
  mean_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
      (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) + ε * budgetTwo b (S i)
  integral : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ →
      ∑ x, (c i x - round (c i x))^2 ≤ ε * (s.params i).r * (S i)^2
  designation : DesignationBound s K S μ c

theorem partTilt_trivial {n : ℕ} (A : Row n) (r : ℕ) {w : Fin n → ℝ} (N : ℕ) {D τ : ℝ}
    (hD : 1 ≤ D) (hw : ∀ x ∈ A, w x = 1) : PartTilt A r w N D τ := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, ?_⟩
  · rw [hw x hx, div_le_one (by linarith)]; exact hD
  · rw [hw x hx, hw y hy, sub_self, abs_zero, mul_zero]; linarith
  · rw [sum_eq_zero fun x hx => by rw [hw x hx, sub_self, sq, mul_zero], mul_zero]
    positivity

theorem wincl_zero {n : ℕ} (A : Row n) (w : Fin n → ℝ) (x : Fin n) : wincl A w 0 {x} = 0 := by
  simp [wincl, wmean]

theorem sum_partInclusion {a : Parameters} (b : Split a) (y w : Fin a.n → ℝ) (N₁ N₂ : ℕ) :
    ∑ x, y x * partInclusion b w N₁ N₂ x =
      ∑ x ∈ initialSegment a.n b.m, y x * wincl (initialSegment a.n b.m) w N₁ {x} +
      ∑ x ∈ (initialSegment a.n b.m)ᶜ, y x * wincl (initialSegment a.n b.m)ᶜ w N₂ {x} := by
  rw [← sum_add_sum_compl (initialSegment a.n b.m)]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [partInclusion, if_pos (by simpa [initialSegment] using hx)]
  · refine sum_congr rfl fun x hx => ?_
    rw [partInclusion, if_neg (by simpa [initialSegment] using hx)]

/-- The signed coefficients are centred on both parts. -/
theorem signedCoeff_centred {a : Parameters} {b : Split a} {c : Fin a.n → ℝ}
    (hc : CenteredOnParts b c) :
    ∑ x ∈ initialSegment a.n b.m, signedCoeff b.m c x = 0 ∧
      ∑ x ∈ (initialSegment a.n b.m)ᶜ, signedCoeff b.m c x = 0 := by
  obtain ⟨h₁, h₂⟩ := hc
  constructor
  · rw [← h₁]
    refine sum_congr rfl fun x hx => ?_
    rw [signedCoeff, if_pos (by simpa [initialSegment] using hx)]
  · rw [← neg_eq_zero, ← sum_neg_distrib, ← h₂]
    refine sum_congr rfl fun x hx => ?_
    rw [signedCoeff, if_neg (by simpa [initialSegment] using hx), neg_neg]

/-! ### The tilt of the first case on one part -/

/-- `-y` on `[-R, -1/2]`, zero elsewhere. -/
noncomputable def adverse {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (x : Fin n) : ℝ :=
  if -R ≤ y x ∧ y x ≤ -(1 / 2) then -y x else 0

theorem adverse_facts {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (y : Fin n → ℝ) (x : Fin n) :
    0 ≤ adverse R y x ∧ adverse R y x ≤ R ∧ adverse R y x ≤ 2 * (y x)^2 ∧
      (adverse R y x)^2 ≤ (y x)^2 ∧ adverse R y x * |y x| = (adverse R y x)^2 ∧
      (adverse R y x ≠ 0 → y x < 0) := by
  unfold adverse
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := h
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, ?_, fun _ => by linarith⟩
    rw [abs_of_neg (by linarith)]; ring
  · refine ⟨le_rfl, hR, by positivity, by simpa using sq_nonneg (y x), by simp, fun h => absurd rfl h⟩

set_option maxHeartbeats 800000 in
/-- The weights `1 + (k / S²) a` with `⌊r / (500 A)⌋` marks: they are admissible, and they
move the linear score by a fixed multiple of `∑ a² / S²`. -/
theorem first_tilt {n : ℕ} (P : Row n) (hP : P.Nonempty) (y : Fin n → ℝ)
    (hy : ∑ x ∈ P, y x = 0) {r k N : ℕ} {A S V : ℝ} (hA : 1 ≤ A) (hS : 1 ≤ S) (hV : 0 ≤ V)
    (hk : 1 ≤ k) (hr : 0 < r) (hm₁ : (r : ℝ) * k ≤ 3 * P.card) (hm₂ : (P.card : ℝ) ≤ 4 * r * k)
    (hsq : ∑ x ∈ P, (y x)^2 ≤ V * r * S^2) (hN₀ : 1 ≤ N) (hNP : N ≤ P.card)
    (hN₁ : (N : ℝ) ≤ r / (500 * A)) (hN₂ : r / (1000 * A) ≤ (N : ℝ)) :
    let w x := 1 + (k : ℝ) / S^2 * adverse (A * S) y x
    PartTilt P r w N (6 * A + 36 * V + 1) ((6 * A + 36 * V + 1) / S) ∧
      1 / (2000 * A * (4 + 2 * V)) * (∑ x ∈ P, (adverse (A * S) y x)^2) / S^2 ≤
        -(∑ x ∈ P, y x * wincl P w N {x}) := by
  intro w
  let D := 6 * A + 36 * V + 1
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hk₀ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hS₀ : 0 < S := by linarith
  have hA₀ : 0 < A := by linarith
  have hAS : 0 ≤ A * S := by positivity
  have hc₀ : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hNr : (N : ℝ) ≤ r := hN₁.trans (div_le_self hr₀.le (by linarith))
  have hdens : ((N : ℝ) + r) / P.card ≤ 6 / k := by
    rw [div_le_div_iff₀ hc₀ hkp]; nlinarith
  have hdens₀ : 0 ≤ ((N : ℝ) + r) / P.card := by positivity
  have fac := adverse_facts hAS y
  have hww (x) : w x - 1 = (k : ℝ) / S^2 * adverse (A * S) y x := by dsimp only [w]; ring
  have hsa : ∑ x ∈ P, (adverse (A * S) y x)^2 ≤ V * r * S^2 :=
    (sum_le_sum fun x _ => (fac x).2.2.2.1).trans hsq
  have hks : 0 ≤ (k : ℝ) / S^2 := by positivity
  refine ⟨⟨fun x _ => ?_, fun x _ z _ => ?_, ?_⟩, ?_⟩
  · have : 0 ≤ (k : ℝ) / S^2 * adverse (A * S) y x := mul_nonneg hks (fac x).1
    have h₁ : 1 / D ≤ 1 := by rw [div_le_one (by linarith)]; exact hD
    change 1 / D ≤ 1 + _
    linarith
  · have e : w x - w z = (k : ℝ) / S^2 * (adverse (A * S) y x - adverse (A * S) y z) := by
      dsimp only [w]; ring
    have h₁ : |adverse (A * S) y x - adverse (A * S) y z| ≤ A * S :=
      abs_le.mpr ⟨by linarith [(fac x).1, (fac z).2.1], by linarith [(fac z).1, (fac x).2.1]⟩
    calc
      _ ≤ 6 / (k : ℝ) * ((k : ℝ) / S^2 * (A * S)) := by
        rw [e, abs_mul, abs_of_nonneg hks]; gcongr
      _ = 6 * A / S := by field_simp
      _ ≤ 6 * A := div_le_self (by positivity) hS
      _ ≤ _ := by linarith
  · simp only [hww, mul_pow, ← mul_sum]
    calc
      _ ≤ (6 / (k : ℝ))^2 * (((k : ℝ) / S^2)^2 * (V * r * S^2)) := by gcongr
      _ = r * (36 * V / S^2) := by field_simp; ring
      _ ≤ r * (D / S)^2 := by
        have : 36 * V ≤ D^2 := by
          have : 36 * V ≤ D := by dsimp only [D]; linarith
          nlinarith
        rw [div_pow]; gcongr
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN₀
    rw [add_comm 1 j] at *
    push_cast at hN₁ hN₂
    let W := ∑ x ∈ P, w x
    let Q := ∑ x ∈ P, (adverse (A * S) y x)^2
    have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
    have hW₁ : (P.card : ℝ) ≤ W := by
      have : ∑ _x ∈ P, (1 : ℝ) ≤ W := sum_le_sum fun x _ => by
        have : 0 ≤ (k : ℝ) / S^2 * adverse (A * S) y x := mul_nonneg hks (fac x).1
        dsimp only [w]; linarith
      simpa using this
    have hW₀ : 0 < W := by linarith
    have hW₂ : W ≤ r * k * (4 + 2 * V) := by
      have h₁ : ∑ x ∈ P, adverse (A * S) y x ≤ 2 * (V * r * S^2) := by
        refine (sum_le_sum fun x _ => (fac x).2.2.1).trans ?_
        rw [← mul_sum]; linarith
      have h₂ : W = P.card + (k : ℝ) / S^2 * ∑ x ∈ P, adverse (A * S) y x := by
        dsimp only [W, w]; rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have h₃ : (k : ℝ) / S^2 * ∑ x ∈ P, adverse (A * S) y x ≤ 2 * V * r * k := by
        refine (mul_le_mul_of_nonneg_left h₁ hks).trans (le_of_eq ?_)
        field_simp
      rw [h₂]; linarith
    have hB (x) (_ : x ∈ P) : 1 + ((1 : ℝ) / S^2) * k * adverse (A * S) y x ≤ 1 + k * A := by
      have : (1 : ℝ) / S^2 * k * adverse (A * S) y x ≤ 1 / S^2 * k * (A * S) :=
        mul_le_mul_of_nonneg_left (fac x).2.1 (by positivity)
      have h₂ : (1 : ℝ) / S^2 * k * (A * S) = k * A / S := by field_simp
      have h₃ : (k : ℝ) * A / S ≤ k * A := div_le_self (by positivity) hS
      linarith
    have hwe (x) : w x = 1 + ((1 : ℝ) / S^2) * k * adverse (A * S) y x := by
      dsimp only [w]; ring
    have he : ((j : ℝ) + 1) * (1 + k * A) /
        (∑ x ∈ P, (1 + ((1 : ℝ) / S^2) * k * adverse (A * S) y x)) ≤ 1 / 8 := by
      simp only [← hwe]
      rw [div_le_iff₀ hW₀]
      have h₁ : ((j : ℝ) + 1) * (1 + k * A) ≤ r / (500 * A) * (2 * k * A) := by
        gcongr
        nlinarith
      have h₂ : r / (500 * A) * (2 * k * A) = r * k / 250 := by field_simp; norm_num
      linarith
    have key := (WindowTree.markedGain_relative P y (adverse (A * S) y) j hP hy
      (fun x _ => (fac x).1) (fun x _ h => (fac x).2.2.2.2.2 h) (1 / S^2) k 1 1 (1 + k * A)
      (by positivity) hkp.le zero_le_one zero_le_one hNP hB (he.trans (by norm_num))).1
    unfold WindowTree.markedGain at key
    simp only [← hwe, (fac _).2.2.2.2.1] at key he
    have hgain : 0 ≤ ((j : ℝ) + 1) / W * (1 / 1 * (1 / S^2 * k) * Q) := by positivity
    have h₄ : (5 / 8) * (((j : ℝ) + 1) / W * (1 / 1 * (1 / S^2 * k) * Q)) ≤
        -∑ x ∈ P, y x * wincl P w (j + 1) {x} := by
      refine (mul_le_mul_of_nonneg_right ?_ hgain).trans (key.trans (le_of_eq ?_))
      · change _ ≤ 1 - 3 * (((j : ℝ) + 1) * (1 + k * A) / W)
        linarith
      · rw [← sum_neg_distrib, div_one, one_mul]
        exact sum_congr rfl fun x _ => by ring
    refine le_trans ?_ h₄
    have h₅ : r / (1000 * A) / (r * k * (4 + 2 * V)) ≤ ((j : ℝ) + 1) / W :=
      div_le_div₀ (by positivity) hN₂ hW₀ hW₂
    calc
      _ = 1 / 2 * (r / (1000 * A) / (r * k * (4 + 2 * V)) * (1 / 1 * (1 / S^2 * k) * Q)) := by
        dsimp only [Q]; field_simp; ring
      _ ≤ 5 / 8 * (r / (1000 * A) / (r * k * (4 + 2 * V)) * (1 / 1 * (1 / S^2 * k) * Q)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by gcongr

end WindowShort
