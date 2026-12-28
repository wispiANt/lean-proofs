module

public import Joined.Full.CellDensity
public import Joined.Full.ChainDensity

@[expose] public section

/-! Second moments of the chain likelihoods of `Full.ChainDensity`. -/

open Finset Window LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

variable {m : ℕ}

/-- The hypotheses on the weights at the slot density `ρ` that all moments use. -/
structure WeightAt (w : Fin m → ℝ) (r : ℕ) (D ρ τ : ℝ) : Prop where
  posD : 0 < D
  pos : 0 < ρ
  small : 24 * ρ ≤ 1
  rows : 0 < r
  lower : ∀ x, 1 / D ≤ w x
  osc : ∀ x y, ρ * |w x - w y| ≤ D
  square : ρ^2 * ∑ x, (w x - 1)^2 ≤ r * τ^2

theorem WeightAt.weight_pos {w : Fin m → ℝ} {r : ℕ} {D ρ τ : ℝ} (h : WeightAt w r D ρ τ)
    (x : Fin m) : 0 < w x := lt_of_lt_of_le (by have := h.posD; positivity) (h.lower x)

theorem WeightAt.cell {w : Fin m → ℝ} {r : ℕ} {D ρ τ : ℝ} (h : WeightAt w r D ρ τ)
    (A : Row m) {k i j : ℕ} (hi : (i : ℝ) ≤ 4 * ρ * k) (hj : (j : ℝ) ≤ 4 * ρ * A.card)
    (hk : 1 ≤ k) (hkA : k ≤ A.card) (hsize : A.card ≤ 3 * (A.card - k))
    (hscale : (k : ℝ) / (A.card + 1 - k : ℕ) ≤ 12 / r) (hik : i ≤ k) (hjk : j ≤ A.card - k) :
    let P (T : Row m) := cellMean w i T * cellMean w j (A \ T)
    0 < (𝔼 T ∈ A.powersetCard k, P T) ∧ (𝔼 T ∈ A.powersetCard k, (P T)^2) ≤
      Real.exp (tiltConstant D * τ^2) * (𝔼 T ∈ A.powersetCard k, P T)^2 := by
  intro P
  let Q (T : Row m) := Real.exp (logCellLikelihood A w j i T)
  let c : ℝ := ((A.card - k).choose j : ℝ) * (k.choose i : ℝ)
  have hc : 0 < c := by
    have h₁ := Nat.choose_pos hik
    have h₂ := Nat.choose_pos hjk
    dsimp only [c]
    exact mul_pos (by exact_mod_cast h₂) (by exact_mod_cast h₁)
  have hne : (A.powersetCard k).Nonempty := powersetCard_nonempty.mpr hkA
  have hQP (T) (hT : T ∈ A.powersetCard k) : P T = Q T / c := by
    obtain ⟨hTA, hTk⟩ := mem_powersetCard.mp hT
    have hs : (A \ T).card = A.card - k := by rw [card_sdiff_of_subset hTA, hTk]
    dsimp only [P, Q, c]
    rw [cellMean_eq, cellMean_eq, hs, hTk, logCellLikelihood, Real.exp_add,
      Real.exp_log (es_pos (fun x _ => h.weight_pos x) (by omega)),
      Real.exp_log (es_pos (fun x _ => h.weight_pos x) (by omega))]
    rw [div_mul_div_comm, mul_comm (es T w i), mul_comm ((k.choose i : ℕ) : ℝ)]
  have hQ₀ : 0 < 𝔼 T ∈ A.powersetCard k, Q T := expect_pos (fun _ _ => Real.exp_pos _) hne
  have hsq : ρ^2 * ∑ x ∈ A, (w x - 1)^2 ≤ r * τ^2 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      fun _ _ _ => sq_nonneg _) (sq_nonneg ρ)).trans h.square
  have hv := cell_density (A := A) (w := w) (k := k) (j := j) (i := i) (r := r) (b := 1) (τ := τ)
    h.posD h.pos h.small h.rows (fun x _ => h.lower x) (fun x _ y _ => h.osc x y) hsq hi hj hk hkA
    hsize (by simpa using hscale)
  rw [Nat.cast_one, one_mul] at hv
  have hv' := second_of_variance hne hQ₀ hv
  have e₁ : (𝔼 T ∈ A.powersetCard k, P T) = (𝔼 T ∈ A.powersetCard k, Q T) / c := by
    rw [expect_div]; exact expect_congr rfl hQP
  have e₂ : (𝔼 T ∈ A.powersetCard k, (P T)^2) = (𝔼 T ∈ A.powersetCard k, (Q T)^2) / c^2 := by
    rw [expect_div]; exact expect_congr rfl fun T hT => by rw [hQP T hT, div_pow]
  refine ⟨by rw [e₁]; positivity, ?_⟩
  rw [e₁, e₂, div_pow, mul_div_assoc']
  exact div_le_div_of_nonneg_right hv' (by positivity)

/-- One cell of marks: the likelihood is the mean over the labels outside the clip. -/
theorem WeightAt.one_cell {w : Fin m → ℝ} {r : ℕ} {D ρ τ : ℝ} (h : WeightAt w r D ρ τ)
    (I : Row m) {j : ℕ} (hj : (j : ℝ) ≤ 4 * ρ * m) (hk : 1 ≤ I.card)
    (hsize : m ≤ 3 * (m - I.card)) (hscale : (I.card : ℝ) / (m + 1 - I.card : ℕ) ≤ 12 / r)
    (hjk : j ≤ m - I.card) :
    let P (π : Equiv.Perm (Fin m)) := cellMean w j (π • Iᶜ)
    0 < (𝔼 π, P π) ∧ (𝔼 π, (P π)^2) ≤ Real.exp (tiltConstant D * τ^2) * (𝔼 π, P π)^2 := by
  intro P
  have hI : I ∈ slice m I.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hIm : I.card ≤ m := by simpa using card_le_univ I
  have hc : (univ : Row m).card = m := by simp
  have := h.cell (univ : Row m) (k := I.card) (i := 0) (j := j)
    (by push_cast; have := h.pos; positivity) (by rwa [hc]) hk (by rwa [hc]) (by rwa [hc])
    (by rwa [hc]) (Nat.zero_le _) (by rwa [hc])
  have hz (T : Row m) : cellMean w 0 T = 1 := by simp [cellMean_eq]
  simp only [hz, one_mul] at this
  have e (f : ℝ → ℝ) : (𝔼 π, f (P π)) = 𝔼 T ∈ slice m I.card, f (cellMean w j (univ \ T)) := by
    rw [← uniform_permuted_row hI]
    exact expect_congr rfl fun π _ => by rw [← compl_eq_univ_sdiff, ← smul_compl']
  rw [show (𝔼 π, P π) = _ from e id, e fun x => x^2]
  exact this

/-- Two cells of marks, before and after the clip. -/
theorem WeightAt.two_cells {w : Fin m → ℝ} {r : ℕ} {D ρ τ : ℝ} (h : WeightAt w r D ρ τ)
    {I₁ I₂ I₃ T₁ T₃ : Row m} (h₁₂ : Disjoint I₁ I₂) (h₃ : I₃ = I₂ᶜ \ I₁)
    (hT₁ : T₁ ⊆ I₁) (hT₃ : T₃ ⊆ I₃) (hk₂ : 1 ≤ I₂.card) (hk₁ : 1 ≤ I₁.card)
    (hi : (T₁.card : ℝ) ≤ 4 * ρ * I₁.card)
    (hj : ((T₁.card + T₃.card : ℕ) : ℝ) ≤ 4 * ρ * (m - I₂.card : ℕ))
    (hsize₂ : m ≤ 3 * (m - I₂.card)) (hsize₁ : m - I₂.card ≤ 3 * (m - I₂.card - I₁.card))
    (hscale₂ : (I₂.card : ℝ) / (m + 1 - I₂.card : ℕ) ≤ 12 / r)
    (hscale₁ : (I₁.card : ℝ) / (m - I₂.card + 1 - I₁.card : ℕ) ≤ 12 / r) :
    let P (π : Equiv.Perm (Fin m)) := cellMean w T₁.card (π • I₁) * cellMean w T₃.card (π • I₃)
    0 < (𝔼 π, P π) ∧ (𝔼 π, (P π)^2) ≤ Real.exp (2 * (tiltConstant D * τ^2)) * (𝔼 π, P π)^2 := by
  intro P
  set G := tiltConstant D * τ^2
  let F (D T : Row m) := cellMean w T₁.card T * cellMean w T₃.card (Dᶜ \ T)
  let e (D : Row m) := 𝔼 X ∈ Dᶜ.powersetCard I₁.card, F D X
  have hsub : I₁ ⊆ I₂ᶜ := fun x hx => mem_compl.mpr fun h' => disjoint_left.mp h₁₂ hx h'
  have hPF (π : Equiv.Perm (Fin m)) : P π = F (π • I₂) (π • I₁) := by
    dsimp only [P, F]
    rw [h₃, smul_finset_sdiff, smul_compl']
  have hcard : I₁.card ≤ m - I₂.card := by
    have := card_le_card hsub
    rwa [card_compl, Fintype.card_fin] at this
  have hcard₃ : I₃.card = m - I₂.card - I₁.card := by
    rw [h₃, card_sdiff_of_subset hsub, card_compl, Fintype.card_fin]
  have hT₁' := card_le_card hT₁
  have hT₃' := card_le_card hT₃
  have hcell (D) (hD : D ∈ slice m I₂.card) : 0 < e D ∧
      (𝔼 X ∈ Dᶜ.powersetCard I₁.card, (F D X)^2) ≤ Real.exp G * (e D)^2 := by
    have hc : (Dᶜ : Row m).card = m - I₂.card := by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hD).2]
    refine h.cell Dᶜ hi ?_ hk₁ (by rwa [hc]) (by rwa [hc]) (by rwa [hc]) hT₁' (by omega)
    rw [hc]
    refine le_trans ?_ hj
    push_cast; linarith [(Nat.cast_nonneg T₁.card : (0 : ℝ) ≤ T₁.card)]
  have hI₂ : I₂ ∈ slice m I₂.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hne : (slice m I₂.card).Nonempty := ⟨_, hI₂⟩
  -- the two descriptions of the likelihood of the middle cell
  let q (D : Row m) := cellMean w (T₁ ∪ T₃).card Dᶜ
  have h₁₃ : Disjoint I₁ I₃ := by
    rw [h₃]; exact disjoint_sdiff
  have hsub₂ : I₂ ⊆ I₃ᶜ := fun x hx => by
    rw [mem_compl, h₃, mem_sdiff, mem_compl]; exact fun h' => h'.1 hx
  have hT : T₁ ∪ T₃ ⊆ I₂ᶜ := union_subset (hT₁.trans hsub)
    (hT₃.trans (by rw [h₃]; exact sdiff_subset))
  have hmid (f : Row m → ℝ) :
      (𝔼 D ∈ slice m I₂.card, e D * f D) = 𝔼 D ∈ slice m I₂.card, q D * f D := by
    have hf (S : Row m) (hS : I₂ ⊆ S) (π ρ : Equiv.Perm (Fin m)) (hρ : ∀ x ∈ S, ρ x = x) :
        f ((π * ρ) • I₂) = f (π • I₂) := by rw [mul_smul, smul_eq_of_fix hS hρ]
    have a₁ := markWeight_mean_two h₁₃ hT₁ hT₃ w (f := fun π => f (π • I₂))
      (hf I₁ᶜ fun x hx => mem_compl.mpr fun h' => disjoint_left.mp h₁₂ h' hx) (hf I₃ᶜ hsub₂)
    have a₂ := markWeight_mean hT w (f := fun π => f (π • I₂)) (hf I₂ subset_rfl)
    have a₃ := two_cell_law hsub fun D X => F D X * f D
    have a₄ := uniform_permuted_row hI₂ fun D => q D * f D
    simp only [← expect_mul] at a₃
    rw [← a₄, ← a₃]
    calc
      _ = 𝔼 π, P π * f (π • I₂) := expect_congr rfl fun π _ => by rw [hPF]
      _ = _ := a₁.symm.trans a₂
      _ = _ := expect_congr rfl fun π _ => by dsimp only [q]; rw [smul_compl']
  have hq := h.one_cell I₂ (j := (T₁ ∪ T₃).card) (by
      rw [card_union_of_disjoint (h₁₃.mono hT₁ hT₃)]
      refine hj.trans ?_
      have := h.pos
      gcongr
      exact Nat.sub_le _ _) hk₂ hsize₂ hscale₂
    (by have := card_le_card hT; rwa [card_compl, Fintype.card_fin] at this)
  have eq₁ (f : ℝ → ℝ) : (𝔼 π : Equiv.Perm (Fin m), f (cellMean w (T₁ ∪ T₃).card (π • I₂ᶜ))) =
      𝔼 D ∈ slice m I₂.card, f (q D) := by
    rw [← uniform_permuted_row hI₂]
    exact expect_congr rfl fun π _ => by rw [smul_compl']
  have eq₂ : (𝔼 D ∈ slice m I₂.card, (e D)^2) = 𝔼 D ∈ slice m I₂.card, (q D)^2 := by
    simp only [sq]
    rw [hmid e]
    simp only [mul_comm (q _) (e _)]
    exact hmid q
  have eq₃ : (𝔼 D ∈ slice m I₂.card, e D) = 𝔼 D ∈ slice m I₂.card, q D := by
    simpa using hmid fun _ => 1
  have hP₁ : (𝔼 π, P π) = 𝔼 D ∈ slice m I₂.card, e D := by
    rw [← two_cell_law hsub F]; exact expect_congr rfl fun π _ => hPF π
  have hP₂ : (𝔼 π, (P π)^2) =
      𝔼 D ∈ slice m I₂.card, 𝔼 X ∈ Dᶜ.powersetCard I₁.card, (F D X)^2 := by
    rw [← two_cell_law hsub fun D X => (F D X)^2]; exact expect_congr rfl fun π _ => by rw [hPF π]
  refine ⟨by rw [hP₁]; exact expect_pos (fun D hD => (hcell D hD).1) hne, ?_⟩
  have hq₂ := hq.2
  dsimp only at hq₂
  rw [show (𝔼 π : Equiv.Perm (Fin m), cellMean w (T₁ ∪ T₃).card (π • I₂ᶜ)) = _ from eq₁ id,
    eq₁ fun x => x^2, ← eq₂] at hq₂
  rw [hP₂, hP₁, eq₃]
  calc
    _ ≤ 𝔼 D ∈ slice m I₂.card, Real.exp G * (e D)^2 := expect_le_expect fun D hD => (hcell D hD).2
    _ = Real.exp G * 𝔼 D ∈ slice m I₂.card, (e D)^2 := (mul_expect ..).symm
    _ ≤ Real.exp G * (Real.exp G * (𝔼 D ∈ slice m I₂.card, q D)^2) :=
      mul_le_mul_of_nonneg_left hq₂ (Real.exp_pos _).le
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end WindowFull
