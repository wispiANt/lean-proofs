module

public import FixedProof.Compose.Move
public import FixedProof.Greedy.CoreB

@[expose] public section

/-! One step of a list on both sides, averaged over the designations. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N N' : ℕ} {ι : Type*} [Fintype ι]

/-- the estimate for one step of a list on one side, for every weight -/
def Step1 (d : Fin N → ℝ) (κ : Fin N → ι → ℝ) (P Q Q₁ : Finset (Fin N)) (k : ℝ) : Prop :=
  ∀ (H : (ι → ℝ) → ℝ) (C : ℝ) (x0 : ι → ℝ) (φ ψ : Finset (Fin N) → ℝ), Wt 3 H C →
    |avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • Q₁)) * H (xs x0 d κ π)| ≤
      k * C * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q))

/-- the scores of both sides -/
def x2 (d : Fin N → ℝ) (d' : Fin N' → ℝ) (κ : Fin N → ι → ℝ) (κ' : Fin N' → ι → ℝ) (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) : ι → ℝ :=
  xs (xs 0 d' κ' π') d κ π

omit [Fintype ι] in
theorem x2_comm (d : Fin N → ℝ) (d' : Fin N' → ℝ) (κ : Fin N → ι → ℝ) (κ' : Fin N' → ι → ℝ) (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) :
    x2 d d' κ κ' π π' = xs (xs 0 d κ π) d' κ' π' := by unfold x2 xs; abel

theorem avg_two (f g : Equiv.Perm (Fin N) → ℝ) (hf : ∀ π, 0 ≤ f π) (hg : ∀ π, 0 ≤ g π) : avg N 0 (fun π => √(f π) * √√(g π)) ≤ √(avg N 0 f) * √√(avg N 0 g) := by
  refine (avg_mul_le_sqrt _ _).trans ?_
  simp only [Real.sq_sqrt (hf _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ((avg_sq_le _).trans_eq ?_))) (Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (hg _)]

variable {d : Fin N → ℝ} {d' : Fin N' → ℝ} {κ : Fin N → ι → ℝ} {κ' : Fin N' → ι → ℝ} {P Q Q₁ : Finset (Fin N)} {P' Q' Q₁' : Finset (Fin N')} {k k' : ℝ}
  {H : (ι → ℝ) → ℝ} {C : ℝ}

theorem Step1.two (h : Step1 d κ P Q Q₁ k) (h' : Step1 d' κ' P' Q' Q₁' k') (k0 : 0 ≤ k) (k0' : 0 ≤ k') (hc : Q₁.card = Q.card) (hH : Wt 3 H C)
    (U V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    |avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q) (π' • Q') - V (π • Q₁) (π' • Q₁')) * H (x2 d d' κ κ' π π')| ≤
      (k + k') * C * (√(avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') ^ 2) * √√(avg N 0 fun π => avg N' 0 fun π' => V (π • Q) (π' • Q') ^ 4)) := by
  have C0 := hH.C0
  have s1 : |avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q) (π' • Q') - V (π • Q₁) (π' • Q')) * H (x2 d d' κ κ' π π')| ≤
      k * C * (√(avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') ^ 2) * √√(avg N 0 fun π => avg N' 0 fun π' => V (π • Q) (π' • Q') ^ 4)) := by
    rw [avg_comm', avg_comm' (fun π π' => U (π • P) (π' • P') ^ 2), avg_comm' (fun π π' => V (π • Q) (π' • Q') ^ 4)]
    refine (abs_avg_le _).trans ((avg_mono fun π' _ => h H C _ (fun X => U X (π' • P')) (fun X => V X (π' • Q')) hH).trans ?_)
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (avg_two _ _ (fun _ => avg_nonneg fun _ _ => sq_nonneg _) fun _ => avg_nonneg fun _ _ => by positivity) (by positivity)
  have s2 : |avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q₁) (π' • Q') - V (π • Q₁) (π' • Q₁')) * H (x2 d d' κ κ' π π')| ≤
      k' * C * (√(avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') ^ 2) * √√(avg N 0 fun π => avg N' 0 fun π' => V (π • Q) (π' • Q') ^ 4)) := by
    have e : (avg N 0 fun π => avg N' 0 fun π' => V (π • Q) (π' • Q') ^ 4) = avg N 0 fun π => avg N' 0 fun π' => V (π • Q₁) (π' • Q') ^ 4 := by
      rw [avg_card Q fun Z => avg N' 0 fun π' => V Z (π' • Q') ^ 4, avg_card Q₁ fun Z => avg N' 0 fun π' => V Z (π' • Q') ^ 4, hc]
    rw [e]
    simp only [x2_comm]
    refine (abs_avg_le _).trans ((avg_mono fun π _ => h' H C _ (fun X => U (π • P) X) (fun X => V (π • Q₁) X) hH).trans ?_)
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (avg_two _ _ (fun _ => avg_nonneg fun _ _ => sq_nonneg _) fun _ => avg_nonneg fun _ _ => by positivity) (by positivity)
  have e : (avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q) (π' • Q') - V (π • Q₁) (π' • Q₁')) * H (x2 d d' κ κ' π π')) =
      (avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q) (π' • Q') - V (π • Q₁) (π' • Q')) * H (x2 d d' κ κ' π π')) +
      avg N 0 fun π => avg N' 0 fun π' => U (π • P) (π' • P') * (V (π • Q₁) (π' • Q') - V (π • Q₁) (π' • Q₁')) * H (x2 d d' κ κ' π π') := by
    rw [← avg_add]; congr 1; funext π; rw [← avg_add]; congr 1; funext π'; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add s1 s2).trans_eq (by ring))

variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ}

/-- Cauchy–Schwarz over the designations -/
theorem sum_two (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) (f g : Δ → ℝ) (hf : ∀ δ, 0 ≤ f δ) (hg : ∀ δ, 0 ≤ g δ) :
    ∑ δ, ω δ * (√(f δ) * √√(g δ)) ≤ √(∑ δ, ω δ * f δ) * √√(∑ δ, ω δ * g δ) := by
  have e1 := Real.sum_sqrt_mul_sqrt_le univ (f := fun δ => ω δ * f δ) (g := fun δ => ω δ * √(g δ)) (fun δ => mul_nonneg (h0 δ) (hf δ)) fun δ => mul_nonneg (h0 δ) (Real.sqrt_nonneg _)
  have e2 := Real.sum_sqrt_mul_sqrt_le univ (f := ω) (g := fun δ => ω δ * g δ) h0 fun δ => mul_nonneg (h0 δ) (hg δ)
  have i1 : ∀ δ, √(ω δ * f δ) * √(ω δ * √(g δ)) = ω δ * (√(f δ) * √√(g δ)) := fun δ => by
    rw [Real.sqrt_mul (h0 δ), Real.sqrt_mul (h0 δ)]
    linear_combination (√(f δ) * √√(g δ)) * Real.mul_self_sqrt (h0 δ)
  have i2 : ∀ δ, √(ω δ) * √(ω δ * g δ) = ω δ * √(g δ) := fun δ => by
    rw [Real.sqrt_mul (h0 δ)]; linear_combination √(g δ) * Real.mul_self_sqrt (h0 δ)
  simp only [i1] at e1; simp only [i2] at e2
  refine e1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (e2.trans ?_)) (Real.sqrt_nonneg _))
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1)

/-- the step on both sides, averaged over the designations -/
theorem two_Ew (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) {d : Δ → Fin N → ℝ} {d' : Δ → Fin N' → ℝ} (h : ∀ δ, ω δ ≠ 0 → Step1 (d δ) κ P Q Q₁ k)
    (h' : ∀ δ, ω δ ≠ 0 → Step1 (d' δ) κ' P' Q' Q₁' k') (k0 : 0 ≤ k) (k0' : 0 ≤ k') (hc : Q₁.card = Q.card) {H : Δ → (ι → ℝ) → ℝ} (hC : 0 ≤ C) (hH : ∀ δ, ω δ ≠ 0 → Wt 3 (H δ) C)
    (U V : Δ → Finset (Fin N) → Finset (Fin N') → ℝ) :
    |Ew N N' ω fun δ π π' => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q₁')) * H δ (x2 (d δ) (d' δ) κ κ' π π')| ≤
      (k + k') * C * (√(Ew N N' ω fun δ π π' => U δ (π • P) (π' • P') ^ 2) * √√(Ew N N' ω fun δ π π' => V δ (π • Q) (π' • Q') ^ 4)) := by
  unfold Ew
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun δ _ => ?_) (le_trans (mul_sum _ _ _).ge (mul_le_mul_of_nonneg_left (sum_two h0 h1 _ _ (fun δ => avg_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _)
    fun δ => avg_nonneg fun _ _ => avg_nonneg fun _ _ => by positivity) (by positivity)))
  by_cases hδ : ω δ = 0
  · simp [hδ]
  rw [abs_mul, abs_of_nonneg (h0 δ), mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((h δ hδ).two (h' δ hδ) k0 k0' hc (hH δ hδ) (U δ) (V δ)) (h0 δ)

/-- the classes of positions from three disjoint sets -/
theorem Cls.of {p : ℝ} (hp : 0 < p) (hN : 0 < N) {X Y Z : Finset (Fin N)} (hXP : X ⊆ P) (hYQ : Y ⊆ Q) (hPQ : Disjoint P Q) (hZP : Disjoint Z P) (hZQ : Disjoint Z Q)
    (cX : p * N ≤ X.card) (cY : p * N ≤ Y.card) (cZ : p * N ≤ Z.card) {α β γ : ι → ℝ} (hα : ∀ q ∈ X, κ q = α) (hβ : ∀ q ∈ Y, κ q = β) (hγ : ∀ q ∈ Z, κ q = γ)
    (n1 : ‖β - γ‖ ≤ 1) {j : ι} (k1 : (β - γ) j = 1) (k0 : (α - γ) j = 0) :
    ∃ (M : ℕ) (t : Fin M ↪ Fin N) (X' Y' : Finset (Fin M)), Cls p t X' Y' P Q κ α β γ j ∧ p * N ≤ M := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set T := X ∪ Y ∪ Z with hT
  set t : Fin T.card ↪ Fin N := (T.orderEmbOfFin rfl).toEmbedding with ht
  have tT : ∀ i, t i ∈ T := fun i => T.orderEmbOfFin_mem rfl i
  have tr : ∀ q ∈ T, ∃ i, t i = q := fun q hq => by
    have := T.range_orderEmbOfFin rfl
    have h : q ∈ Set.range (T.orderEmbOfFin rfl) := by rw [this]; exact hq
    exact h
  have dXY : Disjoint X Y := disjoint_of_subset_left hXP (disjoint_of_subset_right hYQ hPQ)
  have cc : ∀ W ⊆ T, (univ.filter fun i => t i ∈ W).card = W.card := fun W hW => by
    rw [← card_map t]; congr 1; ext q
    simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, h, e⟩ => e ▸ h, fun h => by obtain ⟨i, rfl⟩ := tr q (hW h); exact ⟨i, h, rfl⟩⟩
  have sX : X ⊆ T := subset_union_left.trans subset_union_left
  have sY : Y ⊆ T := subset_union_right.trans subset_union_left
  have cT : T.card = X.card + Y.card + Z.card := by
    rw [hT, card_union_of_disjoint, card_union_of_disjoint dXY]
    rw [disjoint_union_left]
    exact ⟨(disjoint_of_subset_right hXP hZP).symm, (disjoint_of_subset_right hYQ hZQ).symm⟩
  have mT : (T.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin N)
  have pT : p * T.card ≤ p * N := mul_le_mul_of_nonneg_left mT hp.le
  have cT' : (T.card : ℝ) = X.card + Y.card + Z.card := by exact_mod_cast cT
  have hTt : ∀ i, t i ∈ X ∨ t i ∈ Y ∨ t i ∈ Z := fun i => by have := tT i; simp only [hT, mem_union] at this; tauto
  refine ⟨T.card, t, univ.filter fun i => t i ∈ X, univ.filter fun i => t i ∈ Y, ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, n1, k1, k0⟩, ?_⟩
  · have : (0 : ℝ) < T.card := by rw [cT']; have : 0 < p * N := by positivity
                                  linarith
    exact_mod_cast this
  · rw [disjoint_filter]; exact fun i _ h => disjoint_left.mp dXY h
  · intro i; rw [mem_filter]; refine ⟨fun h => ⟨mem_univ _, ?_⟩, fun h => hXP h.2⟩
    rcases hTt i with h1 | h1 | h1
    · exact h1
    · exact absurd (hYQ h1) (disjoint_left.mp hPQ h)
    · exact absurd h (disjoint_left.mp hZP h1)
  · intro i; rw [mem_filter]; refine ⟨fun h => ⟨mem_univ _, ?_⟩, fun h => hYQ h.2⟩
    rcases hTt i with h1 | h1 | h1
    · exact absurd h (disjoint_left.mp hPQ (hXP h1))
    · exact h1
    · exact absurd h (disjoint_left.mp hZQ h1)
  · exact fun i h => hα _ (mem_filter.mp h).2
  · exact fun i h => hβ _ (mem_filter.mp h).2
  · intro i h h'
    simp only [mem_filter, mem_univ, true_and] at h h'
    exact hγ _ (((hTt i).resolve_left h).resolve_left h')
  · rw [cc X sX]; exact pT.trans cX
  · rw [cc Y sY]; exact pT.trans cY
  · rw [cc X sX, cc Y sY]; linarith
  · rw [cT']; have : (0 : ℝ) ≤ X.card := by positivity
    have : (0 : ℝ) ≤ Y.card := by positivity
    linarith

end Last.Comp
