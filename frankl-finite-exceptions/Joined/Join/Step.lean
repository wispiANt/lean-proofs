module

public import Joined.Join.Count
public import Joined.Join.Gain
public import Joined.Join.Index

@[expose] public section

/-! One index of the sequence: outside a small fraction of the designs, the free labels carry an
experiment with the finite conditions of the first stop. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowJoin

/-- For every design in `good` the free labels carry an experiment with the finite conditions of the
first stop, and few designs are exceptional. `H` bounds the moments, and `A` is free, so that the
exceptional fraction is `2 H/A^16` up to terms of order `ε`. -/
def GoodSet (a : Parameters) (K : ℕ) (p : PrecisionScore a.n) (R H ε : ℝ) (z : ℕ) (A C : ℝ)
    (good : Finset (DesignSets a.n)) : Prop :=
  ((designSets a K z \ good).card : ℝ) ≤ (2 * ε + 2 * H / A^16) * (designSets a K z).card ∧
  ∀ G ∈ good, ∃ X : IndexTrial, X.Fits p.scale R A C (1/4) ε ε ∧
    (∀ t, X.weight t ∈ Set.Icc (0:ℝ) 2 ∧ (|t| ≤ 4 → Real.exp (-256) ≤ X.weight t)) ∧
    X.a.r = a.r ∧ X.b.K = K ∧
    let I := initialSegment a.n (Split.pure a K).m
    ∀ M ∈ [I \ G.1, Iᶜ \ G.2], ∃ (φ : Fin a.n → Fin X.a.n) (μ : ℝ),
      Set.InjOn φ M ∧ ∀ x ∈ M, X.coeff (φ x) = p.coeff x - μ

/-- What the first stop needs at one index. -/
def IndexGood (a : Parameters) (K : ℕ) (p : PrecisionScore a.n) (R H C₀ ε : ℝ) : Prop :=
  ∃ z : ℕ, ∀ A C : ℝ, 1 ≤ A → C₀ ≤ C → ∃ good, GoodSet a K p R H ε z A C good

theorem IndexGood.mono {a : Parameters} {K : ℕ} {p : PrecisionScore a.n} {R H C₀ ε ε' : ℝ}
    (h : IndexGood a K p R H C₀ ε) (hε : ε ≤ ε') : IndexGood a K p R H C₀ ε' := by
  obtain ⟨z, h⟩ := h
  refine ⟨z, fun A C hA hC => ?_⟩
  obtain ⟨good, h1, h2⟩ := h A C hA hC
  refine ⟨good, h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)), fun G hG => ?_⟩
  obtain ⟨X, h3, h4⟩ := h2 G hG
  refine ⟨X, { h3 with gain := h3.gain.trans hε, linear := ?_ }, h4⟩
  obtain ⟨base, hb⟩ := h3.linear
  exact ⟨base, hb.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩

theorem place_compl {m n : ℕ} (φ : Fin m ↪ Fin n) (I : Row n) (h : univ.map φ = I)
    (π : Equiv.Perm (Fin m)) (A : Row m) : I \ (π • A).map φ = (π • Aᶜ).map φ := by
  classical
  rw [← h, ← Finset.map_sdiff]
  congr 1
  rw [compl_eq_univ_sdiff, smul_finset_sdiff, smul_finset_univ]

set_option maxHeartbeats 800000 in
open Classical in
theorem index_good {a : Parameters} {K : ℕ} {B : Family a.n} {p : PrecisionScore a.n}
    {C H₁ ε R C' : ℝ} (E : PairData a (Split.pure a K) B p C H₁ ε) (hu : EvenMass E.D)
    (hr : PairRoom (Split.pure a K) E.Q R) (hm : (Split.pure a K).m ≤ a.n) (hS : 0 < p.scale)
    (hε : 0 < ε) (hrow : UniformRow (Split.pure a K) p B E.Q E.δ C')
    (hsmall : (Split.pure a K).P^2 * (Split.pure a K).P^(-(2/5) : ℝ) ≤ ε * (ε * p.scale^2))
    (hsize : (Split.pure a K).N + a.t + a.u = a.r * (Split.pure a K).g) :
    IndexGood a K p R (2*H₁+1) (max 32 (2*C)) ε := by
  have hP : 0 < (Split.pure a K).P := by linarith [hr.P_large]
  have hQ : 0 < E.Q := by have := E.Q_large; omega
  refine ⟨rootOffset E.Q a.r, fun A C₀ hA hC₀ => ?_⟩
  -- the three averages
  have m₁ := row_moment E.good E.facts E.mem E.mem₁ hQ
  have m₂ := row_moment E.good E.facts E.mem E.mem₂ hQ
  obtain ⟨base, m₃⟩ := row_linear E.good E.facts E.mem E.mem₁ hQ hm E.β_pos E.fits hu hP hrow
  rw [E.size₁] at m₁
  rw [E.size₂] at m₂
  rw [E.size₁] at m₃
  dsimp only at m₁ m₂
  have ev := fun f => even_average (D := E.D) hu E.mass_one f
  rw [ev] at m₁ m₂ m₃
  set F₁ : E.D.Outcome → ℝ := fun x => 𝔼 o : ChainOrders (leafSplit E.D E.z),
    ((leafTests E.t x E.z E.i₁).cutoff o (0 : Fin 1) : ℝ)^16 with hF₁
  set F₂ : E.D.Outcome → ℝ := fun x => 𝔼 o : ChainOrders (leafSplit E.D E.z),
    ((leafTests E.t x E.z E.i₂).cutoff o (0 : Fin 1) : ℝ)^16 with hF₂
  set F₃ : E.D.Outcome → ℝ := fun x => 𝔼 o : ChainOrders (leafSplit E.D E.z),
    (((leafTests E.t x E.z E.i₁).cutoff o (0 : Fin 1) : ℝ) - base x -
      score (leafCoeff E.t x) ((chainOfOrders o).row 0))^2 with hF₃
  have p₁ (x) : 0 ≤ F₁ x := expect_nonneg fun _ _ => by positivity
  have p₂ (x) : 0 ≤ F₂ x := expect_nonneg fun _ _ => by positivity
  have p₃ (x) : 0 ≤ F₃ x := expect_nonneg fun _ _ => by positivity
  have hAS : 0 < (A * p.scale)^16 := by positivity
  have q₁ := uniform_markov F₁ p₁ hAS m₁
  have q₂ := uniform_markov F₂ p₂ hAS m₂
  have hεS : 0 < ε * p.scale^2 := by positivity
  have q₃ := uniform_markov F₃ p₃ hεS (m₃.trans hsmall)
  have e₁ : (2*H₁+1) * p.scale^16 / (A * p.scale)^16 = (2*H₁+1) / A^16 := by
    rw [mul_pow]; field_simp
  rw [mul_div_cancel_right₀ _ hεS.ne'] at q₃
  rw [e₁] at q₁ q₂
  have q₀ : 𝔼 x : E.D.Outcome, (if x ∈ E.bad then (1:ℝ) else 0) ≤ ε := by
    rw [← ev]
    refine le_trans (le_of_eq ?_) E.bad_mass
    simp [mul_ite, sum_ite_mem]
  let bad : Finset E.D.Outcome := univ.filter fun x => x ∈ E.bad ∨ (A * p.scale)^16 < F₁ x ∨
    (A * p.scale)^16 < F₂ x ∨ ε * p.scale^2 < F₃ x
  have hbad : 𝔼 x : E.D.Outcome, (if x ∈ bad then (1:ℝ) else 0) ≤ 2 * ε + 2 * (2*H₁+1) / A^16 := by
    have h : 𝔼 x : E.D.Outcome, (if x ∈ bad then (1:ℝ) else 0) ≤
        𝔼 x : E.D.Outcome, (((if x ∈ E.bad then (1:ℝ) else 0) +
          (if (A * p.scale)^16 < F₁ x then (1:ℝ) else 0)) +
          ((if (A * p.scale)^16 < F₂ x then (1:ℝ) else 0) +
          (if ε * p.scale^2 < F₃ x then (1:ℝ) else 0))) := by
      refine expect_le_expect fun x _ => ?_
      simp only [bad, mem_filter, mem_univ, true_and]
      by_cases h0 : x ∈ E.bad <;> by_cases h1 : (A * p.scale)^16 < F₁ x <;>
        by_cases h2 : (A * p.scale)^16 < F₂ x <;> by_cases h3 : ε * p.scale^2 < F₃ x <;>
        simp only [h0, h1, h2, h3, or_true, true_or, or_false, ite_true, ite_false] <;> norm_num
    rw [expect_add_distrib, expect_add_distrib, expect_add_distrib] at h
    refine h.trans ((add_le_add (add_le_add q₀ q₁) (add_le_add q₂ q₃)).trans (le_of_eq ?_))
    ring
  have hholes : E.D.A.card = holes a (rootOffset E.Q a.r) := by
    have := E.fits.holes_card
    unfold holes; omega
  have hreps : E.D.slots = repeats a (rootOffset E.Q a.r) := by
    have := E.fits.repeats_card
    unfold repeats; omega
  refine ⟨badᶜ.image (outcomeSets E.D E.X), few_designs bad ?_ hbad, fun G hG => ?_⟩
  · rw [hholes, hreps]; rfl
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hG
  have hx : x ∉ E.bad ∧ F₁ x ≤ (A * p.scale)^16 ∧ F₂ x ≤ (A * p.scale)^16 ∧
      F₃ x ≤ ε * p.scale^2 := by
    simpa only [bad, mem_compl, mem_filter, mem_univ, true_and, not_or, not_lt] using hx
  refine ⟨pairTrial E x, pairTrial_fits E x hx.1 hr hS.le (by linarith)
    ((le_max_right _ _).trans hC₀) ((le_max_left _ _).trans hC₀) hx.2.1 hx.2.2.1 ⟨base x, hx.2.2.2⟩,
    E.weight x, rfl, rfl, ?_⟩
  have h0 : 0 < E.D.Aᶜ.card + (univ.map E.D.label)ᶜ.card := by
    have h1 := (leaf_room E.good E.mem E.mem₁ hQ).2.1
    have h2 : 0 < (Split.pure a K).K := by
      have := hr.clip; omega
    exact Nat.add_pos_left (by omega) _
  obtain ⟨n₁, n₂⟩ := free_number (E.t.σ x.1) (E.t.τ x.2) p.coeff h0
  rw [E.good.map_σ] at n₁
  rw [E.good.map_τ] at n₂
  intro I M hM
  rcases List.mem_cons.mp hM with rfl | hM
  · have h1 : I \ (outcomeSets E.D E.X x).1 = (x.1 • E.D.Aᶜ).map E.X.φ :=
      place_compl E.X.φ _ E.X.map_φ x.1 E.D.A
    rw [h1]; exact n₁
  · rw [List.mem_singleton] at hM
    subst hM
    have h1 : Iᶜ \ (outcomeSets E.D E.X x).2 = (x.2 • (univ.map E.D.label)ᶜ).map E.X.ψ :=
      place_compl E.X.ψ _ E.X.map_ψ x.2 _
    rw [h1]; exact n₂

end WindowJoin
