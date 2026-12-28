module

public import Joined.Join.Averages
public import Joined.Local.DesignBalance

@[expose] public section

open Finset Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped BigOperators Pointwise

namespace WindowJoin

section Join
variable {r m N K g : ℕ}

theorem join_sum (c₁ : Fin m → ℝ) (c₂ : Fin N → ℝ) (f : ℝ → ℝ) :
    ∑ x, f (freeJoin c₁ c₂ x) = (∑ x, f (c₁ x)) + ∑ y, f (c₂ y) := by
  rw [Fin.sum_univ_add]
  unfold freeJoin
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem join_centered {c₁ : Fin m → ℝ} {c₂ : Fin N → ℝ} (h₁ : ∑ x, c₁ x = 0) (h₂ : ∑ y, c₂ y = 0) :
    CenteredOnParts (freeSpl r m N K g) (freeJoin c₁ c₂) := by
  have hin : ∑ x ∈ initialSegment (freePar r m N K g).n (freeSpl r m N K g).m, freeJoin c₁ c₂ x = 0 := by
    have key : ∑ x : Fin (m + N), (if x.val < m then freeJoin c₁ c₂ x else 0) = 0 := by
      rw [Fin.sum_univ_add]
      unfold freeJoin
      simp [h₁]
    exact (sum_filter _ _).trans key
  refine ⟨hin, ?_⟩
  have h := sum_add_sum_compl (initialSegment (freePar r m N K g).n (freeSpl r m N K g).m)
    fun x => freeJoin c₁ c₂ x
  have h3 : ∑ x : Fin (freePar r m N K g).n, freeJoin c₁ c₂ x = 0 := by
    have := join_sum c₁ c₂ id
    simp only [id] at this
    rw [h₁, h₂, add_zero] at this
    exact this
  rw [hin, h3, zero_add] at h
  exact h

end Join

theorem eighth_of_sixteenth {Ω : Type*} [Fintype Ω] [Nonempty Ω] (T : Ω → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : 𝔼 o, (T o)^16 ≤ E^16) : 𝔼 o, (T o)^8 ≤ E^8 := by
  have h1 : (𝔼 o, (T o)^8)^2 ≤ 𝔼 o, ((T o)^8)^2 := by
    have h3 := sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun o => (T o)^8) fun _ => 1
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h3
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))]
  refine (sq_le_sq₀ (expect_nonneg fun o _ => (by decide : Even 8).pow_nonneg _) (by positivity)).mp ?_
  refine h1.trans ?_
  simpa only [← pow_mul] using h

theorem ratio_mem {r K m E : ℝ} (hr : 0 < r) (hK : 0 < K) (h : |m - r * K| ≤ r * E) (hE : 3 * E ≤ K) :
    r * (K / m) ∈ Set.Icc (1/2 : ℝ) 2 := by
  have h1 := abs_le.mp h
  have h2 : r * E ≤ r * K / 3 := by
    have := mul_le_mul_of_nonneg_left hE hr.le; linarith
  have h3 := mul_pos hr hK
  have hm : 0 < m := by linarith [h1.1]
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hm).mpr (by linarith [h1.2]), (div_le_iff₀ hm).mpr (by linarith [h1.1])⟩

variable {a : Parameters} {b : Split a} {B : Family a.n} {p : PrecisionScore a.n} {C H₁ ε : ℝ}

/-- The first stop on the free labels of the outcome `x`. -/
noncomputable def pairTrial (E : PairData a b B p C H₁ ε) (x : E.D.Outcome) : IndexTrial where
  a := freePar a.r E.D.Aᶜ.card (univ.map E.D.label)ᶜ.card b.K (b.g - E.z)
  b := leafSplit E.D E.z
  hm := freeSpl_le _ _ _ _ _
  coeff := leafCoeff E.t x
  M := 10*E.Q*lowClip b
  L := lowClip b
  first := leafTests E.t x E.z E.i₁
  v := (0 : Fin 1)
  second := leafTests E.t x E.z E.i₂
  v' := (0 : Fin 1)
  weight := leafWeight E.t x

/-- The sizes needed at one index. -/
structure PairRoom (b : Split a) (Q : ℕ) (R : ℝ) : Prop where
  P_large : 96 ≤ b.P
  outside : (b.K : ℝ) ≤ 3 * b.g
  clip : 24 * (10*Q*lowClip b + 1) ≤ b.K
  range : ⌈3*R⌉₊ ≤ lowClip b

theorem pairTrial_fits (E : PairData a b B p C H₁ ε) (x : E.D.Outcome) (hx : x ∉ E.bad) {R A C₀ e : ℝ}
    (hr : PairRoom b E.Q R) (hS : 0 ≤ p.scale) (hA : 0 ≤ A) (hC : 2 * C ≤ C₀) (hC₀ : 32 ≤ C₀)
    (h₁ : 𝔼 o : ChainOrders (leafSplit E.D E.z), ((leafTests E.t x E.z E.i₁).cutoff o (0 : Fin 1) : ℝ)^16 ≤
      (A * p.scale)^16)
    (h₂ : 𝔼 o : ChainOrders (leafSplit E.D E.z), ((leafTests E.t x E.z E.i₂).cutoff o (0 : Fin 1) : ℝ)^16 ≤
      (A * p.scale)^16)
    (hl : ∃ base : ℝ, 𝔼 o : ChainOrders (leafSplit E.D E.z),
      (((leafTests E.t x E.z E.i₁).cutoff o (0 : Fin 1) : ℝ) - base -
        score (leafCoeff E.t x) ((chainOfOrders o).row 0))^2 ≤ e * p.scale^2) :
    (pairTrial E x).Fits p.scale R A C₀ (1/4) ε e := by
  obtain ⟨hP, hg, hclip, hrange⟩ := hr
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := E.sizes (by linarith)
  set s := leafSplit E.D E.z with hs
  have hsP : s.P = b.P := rfl
  have hsK : s.K = b.K := rfl
  have hPK : b.P^2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK : (0:ℝ) < b.K := by rw [← hPK]; positivity
  have hg0 : (b.K : ℝ) ≤ 4 * s.g := by
    have : (3:ℝ) * b.g ≤ 4 * s.g := by exact_mod_cast z6
    linarith
  have hsg : (0:ℝ) < s.g := by linarith
  have hr0 : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hQ := E.Q_large
  have hb : 3 * (32 * b.P) ≤ b.K := by rw [← hPK]; nlinarith only [hP]
  have hP0 : 0 ≤ b.P := by linarith
  have hC1 : 0 ≤ C := (abs_nonneg _).trans (E.facts.bound (E.t.σ x.1 ⟨0, by
    have h1 : 9 * s.K ≤ E.D.Aᶜ.card := z4
    have h2 : 0 < s.K := by exact_mod_cast hK
    omega⟩))
  have hI : univ.map (E.t.σ x.1) ⊆ initialSegment a.n b.m := by
    rw [E.good.map_σ, ← E.X.map_φ]; exact map_subset_map.mpr (subset_univ _)
  have hO : univ.map (E.t.τ x.2) ⊆ (initialSegment a.n b.m)ᶜ := by
    rw [E.good.map_τ, ← E.X.map_ψ]; exact map_subset_map.mpr (subset_univ _)
  obtain ⟨i1, i2, i3, -⟩ := node_centered (E.t.σ x.1) p.coeff _ hI E.facts.inside C hC1 E.facts.bound
  obtain ⟨o1, o2, o3, -⟩ := node_centered (E.t.τ x.2) p.coeff _ hO E.facts.outside C hC1 E.facts.bound
  have hlow : lowClip b ≤ 10*E.Q*lowClip b := Nat.le_mul_of_pos_left _ (by omega)
  have hgn : b.K ≤ 4 * s.g := by exact_mod_cast hg0
  refine ⟨(E.valid x).1, (E.valid x).2, fun w => Subsingleton.elim (α := Fin 1) _ _,
    join_centered i1 o1, ?_, z4, z5, ratio_mem hr0 hK z1 hb, ratio_mem hr0 hsg z2 ?_, ?_, ?_, hlow, ?_,
    ?_, hrange, ?_, ?_, eighth_of_sixteenth _ (by positivity) h₁, eighth_of_sixteenth _ (by positivity) h₂,
    hl, ?_⟩
  · change 1/4 * (b.K:ℝ) ≤ s.g
    linarith
  · change 3 * (32 * b.P * s.g / b.K) ≤ (s.g : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ hK]
    nlinarith only [mul_le_mul_of_nonneg_right hb hsg.le]
  · refine z1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₀ hP0) hr0.le)
  · refine z2.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀ hP0) hsg.le) (Nat.cast_nonneg _)
  · change 6 * (10*E.Q*lowClip b + 1) ≤ b.K
    omega
  · change 6 * (10*E.Q*lowClip b + 1) ≤ s.g
    omega
  · intro y
    change |freeJoin _ _ y| ≤ _
    unfold freeJoin
    refine Fin.addCases (fun y => ?_) (fun y => ?_) y
    · rw [Fin.addCases_left]; exact (i2 y).trans hC
    · rw [Fin.addCases_right]; exact (o2 y).trans hC
  · have h3 : ∑ y, (leafCoeff E.t x y)^2 ≤ ∑ y, (p.coeff y)^2 := by
      refine (join_sum _ _ fun u => u^2).le.trans ?_
      rw [← sum_add_sum_compl (initialSegment a.n b.m)]
      exact add_le_add i3 o3
    refine h3.trans (E.facts.energy.trans ?_)
    have h4 : (0:ℝ) ≤ a.r * p.scale^2 := by positivity
    change _ ≤ C₀ * (a.r:ℝ) * p.scale^2
    nlinarith only [h4, hC₀]
  · have hN : ⌈3*R⌉₊ + lowClip b ≤ 10*E.Q*lowClip b := by
      have : 2 * lowClip b ≤ 10*E.Q*lowClip b := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (trialGain_clipped (leafSplit E.D E.z) (leafTests E.t x E.z E.i₁) (0 : Fin 1)
      (freeSpl_le _ _ _ _ _) (leafCoeff E.t x) _ (leafWeight E.t x) (leafTest E.t x E.i₂) hN
      fun j X hj h => by
        have h4 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h
        rcases h4 with h4 | h4 <;> omega).symm.trans_le (E.gain x hx _ (by omega))

end WindowJoin
