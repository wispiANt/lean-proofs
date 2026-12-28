module

public import Joined.FourthMoment
public import Joined.LastTools.Moments
public import Joined.Long.MovedScore

@[expose] public section

/-! §33.6. A fixed proportion of a central rank has score at most -S/50.

This replaces the central limit theorem in the lower bound for the width. It uses the
exact variance of a slice, the fourth moment and one pointwise inequality. -/

universe u
open Finset Window LastTools WindowSlices
open scoped BigOperators

namespace WindowLong


theorem score_fourth_on_population {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k : ℕ}
    (hk : k ≤ I.card) (b : α → ℝ) (hb : ∑ x ∈ I, b x = 0) {B : ℝ} (hB : ∀ x ∈ I, |b x| ≤ B) :
    let V := (k : ℝ) / I.card * ∑ x ∈ I, b x ^ 2
    smean I k (fun X => (∑ x ∈ X, b x) ^ 4) ≤ B ^ 2 * V + 3 * V ^ 2 := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let j : Fin I.card ↪ α := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hj : (univ : Finset (Fin I.card)).map j = I := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro hx
      exact mem_map.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  have hsum (f : α → ℝ) : ∑ t, f (j t) = ∑ i ∈ I, f i := by
    rw [← sum_map, hj]
  have hc := score_fourth_moment hk (b ∘ j) (by simpa only [Function.comp_apply, hsum] using hb)
    (fun i => hB (j i) (e i).property)
  dsimp only [Function.comp_apply] at hc ⊢
  have hs := hsum (fun x => b x ^ 2)
  rw [hs] at hc
  have hmean : smean I k (fun X => (∑ x ∈ X, b x) ^ 4) =
      smean (univ : Finset (Fin I.card)) k (fun X => (∑ x ∈ X, b (j x)) ^ 4) := by
    unfold smean
    calc
      _ = 𝔼 X ∈ ((univ : Finset (Fin I.card)).map j).powersetCard k, (∑ x ∈ X, b x) ^ 4 :=
        congrArg (fun J : Finset α => 𝔼 X ∈ J.powersetCard k, (∑ x ∈ X, b x) ^ 4) hj.symm
      _ = _ := by
        rw [powersetCard_map, expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
        congr 1
        refine sum_congr rfl fun X _ => ?_
        change (∑ x ∈ X.map j, b x) ^ 4 = _
        rw [sum_map]
  rw [hmean]
  exact hc

theorem lower_tail_pointwise (t c : ℝ) (hc : 0 ≤ c) :
    3/16 * t^2 - 1/27 * t^4 - 1/4 * t - c/2 ≤ if t ≤ -c then 1 else 0 := by
  have hq : t^2 - 4/27 * t^4 ≤ |t| := by
    have h0 := abs_nonneg t
    rw [show t^4 = |t|^4 by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t^4)],
      ← sq_abs t]
    have : 0 ≤ |t| * ((2 * |t| - 3)^2 * (|t| + 3)) := by positivity
    nlinarith only [this]
  split_ifs with h
  · have ht : |t| = -t := abs_of_nonpos (by linarith)
    rw [ht] at hq
    nlinarith only [hq, hc, sq_nonneg (t + 4)]
  · push Not at h
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at hq
      nlinarith only [hq, hc, sq_nonneg t]
    · rw [abs_of_nonpos h0] at hq
      nlinarith only [hq, h, sq_nonneg t]

variable {α : Type*} [DecidableEq α]

/-- Sum of the first four mixed powers over a product of two samples. -/
theorem product_moments (S T : Finset (Finset α)) (u v : Finset α → ℝ)
    (hu : ∑ X ∈ S, u X = 0) (hv : ∑ Y ∈ T, v Y = 0) :
    (∑ p ∈ S ×ˢ T, (u p.1 + v p.2) = 0) ∧
    (∑ p ∈ S ×ˢ T, (u p.1 + v p.2)^2 =
      T.card * ∑ X ∈ S, (u X)^2 + S.card * ∑ Y ∈ T, (v Y)^2) ∧
    (∑ p ∈ S ×ˢ T, (u p.1 + v p.2)^4 =
      T.card * ∑ X ∈ S, (u X)^4 + 6 * (∑ X ∈ S, (u X)^2) * (∑ Y ∈ T, (v Y)^2) +
        S.card * ∑ Y ∈ T, (v Y)^4) := by
  have hf (f : Finset α → ℝ) : ∑ p ∈ S ×ˢ T, f p.1 = T.card * ∑ X ∈ S, f X := by
    rw [sum_product, mul_sum]; simp only [sum_const, nsmul_eq_mul]
  have hg (g : Finset α → ℝ) : ∑ p ∈ S ×ˢ T, g p.2 = S.card * ∑ Y ∈ T, g Y := by
    rw [sum_product_right, mul_sum]; simp only [sum_const, nsmul_eq_mul]
  have hfg (f g : Finset α → ℝ) : ∑ p ∈ S ×ˢ T, f p.1 * g p.2 =
      (∑ X ∈ S, f X) * ∑ Y ∈ T, g Y := by rw [sum_mul_sum, sum_product]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_add_distrib, hf, hg, hu, hv]; simp
  · have h (p : Finset α × Finset α) : (u p.1 + v p.2)^2 =
        (u p.1)^2 + 2 * (u p.1 * v p.2) + (v p.2)^2 := by ring
    simp only [h, sum_add_distrib, ← mul_sum]
    rw [hf fun X => (u X)^2, hg fun X => (v X)^2, hfg, hu]
    ring
  · have h (p : Finset α × Finset α) : (u p.1 + v p.2)^4 =
        (u p.1)^4 + 4 * ((u p.1)^3 * v p.2) + 6 * ((u p.1)^2 * (v p.2)^2) +
          4 * (u p.1 * (v p.2)^3) + (v p.2)^4 := by ring
    simp only [h, sum_add_distrib, ← mul_sum]
    rw [hf fun X => (u X)^4, hg fun X => (v X)^4, hfg (fun X => (u X)^3) v,
      hfg (fun X => (u X)^2) (fun X => (v X)^2), hfg u (fun X => (v X)^3), hu, hv]
    ring

/-- One slice: mean zero, variance at least the finite population value, fourth moment. -/
theorem slice_moments (I : Finset α) (c : α → ℝ) {k : ℕ} (hk : 2 ≤ k) (hkI : k < I.card)
    (hc : ∑ x ∈ I, c x = 0) {B : ℝ} (hB : ∀ x ∈ I, |c x| ≤ B) :
    let S := I.powersetCard k
    let Q := ∑ x ∈ I, (c x)^2
    (∑ X ∈ S, ∑ x ∈ X, c x = 0) ∧
    (S.card : ℝ) * ((k : ℝ) / I.card * (1 - k / I.card) * Q) ≤ ∑ X ∈ S, (∑ x ∈ X, c x)^2 ∧
    (∑ X ∈ S, (∑ x ∈ X, c x)^2 ≤ S.card * ((k : ℝ) / I.card * Q)) ∧
    (∑ X ∈ S, (∑ x ∈ X, c x)^4 ≤
      S.card * (B^2 * ((k : ℝ) / I.card * Q) + 3 * ((k : ℝ) / I.card * Q)^2)) := by
  intro S Q
  have hS : (0 : ℝ) < S.card := by exact_mod_cast (powersetCard_nonempty.mpr hkI.le).card_pos
  have hm (f : Finset α → ℝ) : ∑ X ∈ S, f X = S.card * smean I k f := by
    rw [smean, expect_eq_sum_div_card, mul_div_cancel₀ _ hS.ne']
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hI : (2 : ℝ) < I.card := by exact_mod_cast (by omega : 2 < I.card)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkI' : (k : ℝ) < I.card := by exact_mod_cast hkI
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, smean_linear hkI.le, hc]; simp
  · rw [hm]
    apply mul_le_mul_of_nonneg_left _ hS.le
    have h := smean_mul hkI.le hc c
    have e : smean I k (fun X => (∑ x ∈ X, c x)^2) =
        (k : ℝ) * (I.card - k) / (I.card * (I.card - 1)) * Q := by
      simp only [sq]
      rw [h]
      simp only [Q, sq]
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hQ
    have e2 : (k : ℝ) / I.card * (1 - k / I.card) = k * (I.card - k) / (I.card * I.card) := by
      field_simp
    rw [e2]
    apply div_le_div_of_nonneg_left
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
    · nlinarith only [hI]
  · have := centered_slice_second_moment I c hk hkI.le hc
    rw [mul_assoc] at this
    exact this
  · rw [hm]
    exact mul_le_mul_of_nonneg_left (score_fourth_on_population hkI.le c hc hB) hS.le

/-- The lower tail of a centred bounded score on one rank. -/
theorem rank_lower_tail {a : Parameters} (b : Split a) (c : Fin a.n → ℝ) {k l : ℕ}
    (hd : k + l = a.d) (hm : b.m ≤ a.n) (hk : 2 ≤ k) (hl : 2 ≤ l) (hk' : k < b.m) (hl' : l < b.N)
    {ρ V B : ℝ} (hρ : 0 < ρ)
    (hk₁ : 99/100 * ρ ≤ (k : ℝ) / b.m * (1 - k / b.m)) (hk₂ : (k : ℝ) / b.m ≤ 101/100 * ρ)
    (hl₁ : 99/100 * ρ ≤ (l : ℝ) / b.N * (1 - l / b.N)) (hl₂ : (l : ℝ) / b.N ≤ 101/100 * ρ)
    (hc₁ : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (hc₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0)
    (hB : ∀ x, |c x| ≤ B) (hV : 0 < V) (hBV : 100 * B^2 ≤ V^2)
    (hVar : V^2 = ρ * ∑ x, (c x)^2) :
    ((b.rank ((k : ℤ) - b.K)).card : ℝ) / 17 ≤
      ((b.rank ((k : ℤ) - b.K)).filter fun X => score c X ≤ -(V / 50)).card := by
  let I := initialSegment a.n b.m
  let S := I.powersetCard k
  let T := Iᶜ.powersetCard l
  let u (X : Row a.n) : ℝ := ∑ x ∈ X, c x
  have hI : I.card = b.m := card_initialSegment hm
  have hJ : Iᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, hI]; rfl
  obtain ⟨s₁, s₂, s₃, s₄⟩ := slice_moments I c hk (by rwa [hI]) hc₁ (B := B) (fun x _ => hB x)
  obtain ⟨t₁, t₂, t₃, t₄⟩ := slice_moments Iᶜ c hl (by rwa [hJ]) hc₂ (B := B) (fun x _ => hB x)
  rw [hI] at s₂ s₃ s₄
  rw [hJ] at t₂ t₃ t₄
  obtain ⟨p₁, p₂, p₄⟩ := product_moments S T u u s₁ t₁
  set QI := ∑ x ∈ I, (c x)^2 with hQI
  set QJ := ∑ x ∈ Iᶜ, (c x)^2 with hQJ
  have hQ : QI + QJ = ∑ x, (c x)^2 := sum_add_sum_compl I _
  have hQI0 : 0 ≤ QI := sum_nonneg fun _ _ => sq_nonneg _
  have hQJ0 : 0 ≤ QJ := sum_nonneg fun _ _ => sq_nonneg _
  set x := ρ * QI with hx
  set y := ρ * QJ with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxy : x + y = V^2 := by rw [hVar, ← hQ]; ring
  have hsc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have htc : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hB2 : 0 ≤ B^2 := sq_nonneg _
  have s₂' : (S.card : ℝ) * (99/100 * x) ≤ ∑ X ∈ S, (u X)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (by
      rw [hx, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk₁ hQI0) hsc) s₂
  have t₂' : (T.card : ℝ) * (99/100 * y) ≤ ∑ X ∈ T, (u X)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (by
      rw [hy, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hl₁ hQJ0) htc) t₂
  have kx : (k : ℝ) / b.m * QI ≤ 101/100 * x := by
    rw [hx, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk₂ hQI0
  have ly : (l : ℝ) / b.N * QJ ≤ 101/100 * y := by
    rw [hy, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hl₂ hQJ0
  have kx0 : 0 ≤ (k : ℝ) / b.m * QI := by positivity
  have ly0 : 0 ≤ (l : ℝ) / b.N * QJ := by positivity
  have s₃' : ∑ X ∈ S, (u X)^2 ≤ S.card * (101/100 * x) :=
    s₃.trans (mul_le_mul_of_nonneg_left kx hsc)
  have t₃' : ∑ X ∈ T, (u X)^2 ≤ T.card * (101/100 * y) :=
    t₃.trans (mul_le_mul_of_nonneg_left ly htc)
  have s₄' : ∑ X ∈ S, (u X)^4 ≤ S.card * (B^2 * (101/100 * x) + 3 * (101/100 * x)^2) :=
    s₄.trans (mul_le_mul_of_nonneg_left (by gcongr) hsc)
  have t₄' : ∑ X ∈ T, (u X)^4 ≤ T.card * (B^2 * (101/100 * y) + 3 * (101/100 * y)^2) :=
    t₄.trans (mul_le_mul_of_nonneg_left (by gcongr) htc)
  set M : ℝ := (S.card : ℝ) * T.card with hM
  have hM0 : 0 ≤ M := mul_nonneg hsc htc
  have m₂ : M * (99/100 * V^2) ≤ ∑ p ∈ S ×ˢ T, (u p.1 + u p.2)^2 := by
    rw [p₂, ← hxy]
    have := mul_le_mul_of_nonneg_left s₂' htc
    have := mul_le_mul_of_nonneg_left t₂' hsc
    rw [hM]; linarith
  have m₄ : ∑ p ∈ S ×ˢ T, (u p.1 + u p.2)^4 ≤ M * (31/10 * V^4) := by
    rw [p₄]
    have h₁ := mul_le_mul_of_nonneg_left s₄' htc
    have h₂ := mul_le_mul_of_nonneg_left t₄' hsc
    have h₃ : (∑ X ∈ S, (u X)^2) * (∑ X ∈ T, (u X)^2) ≤
        (S.card * (101/100 * x)) * (T.card * (101/100 * y)) :=
      mul_le_mul s₃' t₃' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h₄ : B^2 * (101/100 * V^2) + 3 * (101/100 * V^2)^2 ≤ 31/10 * V^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hBV (sq_nonneg V), sq_nonneg (V^2)]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hM0
    calc _ ≤ T.card * (S.card * (B^2 * (101/100 * x) + 3 * (101/100 * x)^2)) +
          6 * ((S.card * (101/100 * x)) * (T.card * (101/100 * y))) +
          S.card * (T.card * (B^2 * (101/100 * y) + 3 * (101/100 * y)^2)) := by linarith
      _ = M * (B^2 * (101/100 * (x+y)) + 3 * (101/100 * (x+y))^2) := by rw [hM]; ring
      _ ≤ _ := by rw [hxy]; exact h₅
  let R := b.rank ((k : ℤ) - b.K)
  have hRsum (f : Row a.n → ℝ) : ∑ X ∈ R, f X = ∑ p ∈ S ×ˢ T, f (p.1 ∪ p.2) :=
    sum_rank b k l hd f
  have hRcard : (R.card : ℝ) = M := by
    have := hRsum fun _ => 1
    simpa [hM, card_product] using this
  have hsc' (p : Row a.n × Row a.n) (hp : p ∈ S ×ˢ T) : score c (p.1 ∪ p.2) = u p.1 + u p.2 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    exact sum_union (disjoint_compl_right.mono (mem_powersetCard.mp h₁).1
      (mem_powersetCard.mp h₂).1)
  have e₁ : ∑ X ∈ R, score c X = 0 := by
    rw [hRsum, sum_congr rfl hsc', p₁]
  have e₂ : M * (99/100 * V^2) ≤ ∑ X ∈ R, (score c X)^2 := by
    rw [hRsum, sum_congr rfl fun p hp => by rw [hsc' p hp]]; exact m₂
  have e₄ : ∑ X ∈ R, (score c X)^4 ≤ M * (31/10 * V^4) := by
    rw [hRsum, sum_congr rfl fun p hp => by rw [hsc' p hp]]; exact m₄
  have hpoint (X : Row a.n) (_ : X ∈ R) :
      3/16 / V^2 * (score c X)^2 - 1/27 / V^4 * (score c X)^4 - 1/4 / V * score c X - 1/100 ≤
        if score c X ≤ -(V/50) then (1 : ℝ) else 0 := by
    have h := lower_tail_pointwise (score c X / V) (1/50) (by norm_num)
    have he : (score c X / V ≤ -(1/50)) ↔ score c X ≤ -(V/50) := by
      rw [div_le_iff₀ hV]
      constructor <;> intro h <;> linarith
    simp only [he] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  have hsum := sum_le_sum hpoint
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hsum
  refine le_trans ?_ hsum
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [e₁, hRcard]
  have f₂ := mul_le_mul_of_nonneg_left e₂ (show 0 ≤ 3/16 / V^2 by positivity)
  have f₄ := mul_le_mul_of_nonneg_left e₄ (show 0 ≤ 1/27 / V^4 by positivity)
  have g₂ : 3/16 / V^2 * (M * (99/100 * V^2)) = 297/1600 * M := by field_simp; ring
  have g₄ : 1/27 / V^4 * (M * (31/10 * V^4)) = 31/270 * M := by field_simp; ring
  rw [g₂] at f₂
  rw [g₄] at f₄
  linarith

end WindowLong
