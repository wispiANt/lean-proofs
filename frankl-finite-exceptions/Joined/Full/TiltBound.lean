module

public import Joined.Full.ChainMoment
public import Joined.Full.FreeOrder
public import Joined.Full.RowLaw

@[expose] public section

/-! 25.3(b) on a chain: the tilted mean of a centred function of the rows of the clip. -/

open Finset Window LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

variable {m N : ℕ}

theorem tiltMean_eq {w : Fin m → ℝ} {u : Fin N → ℝ} {T₁ : Row m} {T₂ : Row N}
    {P₁ : Equiv.Perm (Fin m) → ℝ} {P₂ : Equiv.Perm (Fin N) → ℝ} (F : OrderPair m N → ℝ)
    (h₁ : ∀ y, (𝔼 x, markWeight w T₁ x * F (x, y)) = 𝔼 x, P₁ x * F (x, y))
    (h₂ : ∀ x, (𝔼 y, markWeight u T₂ y * F (x, y)) = 𝔼 y, P₂ y * F (x, y))
    (e₁ : (𝔼 x, markWeight w T₁ x) = 𝔼 x, P₁ x) (e₂ : (𝔼 y, markWeight u T₂ y) = 𝔼 y, P₂ y) :
    tiltMean w u T₁ T₂ F =
      𝔼 p : OrderPair m N, (P₁ p.1 * P₂ p.2 / ((𝔼 x, P₁ x) * 𝔼 y, P₂ y)) * F p := by
  unfold tiltMean
  rw [e₁, e₂, expect_prod', expect_div]
  have : (𝔼 x, 𝔼 y, markWeight w T₁ x * markWeight u T₂ y * F (x, y)) =
      𝔼 x, 𝔼 y, P₁ x * P₂ y * F (x, y) := by
    calc
      _ = 𝔼 x, markWeight w T₁ x * 𝔼 y, P₂ y * F (x, y) :=
        expect_congr rfl fun x _ => by
          rw [← h₂, mul_expect]; exact expect_congr rfl fun y _ => by ring
      _ = 𝔼 y, P₂ y * 𝔼 x, markWeight w T₁ x * F (x, y) := by
        simp only [mul_expect]; rw [expect_comm]
        exact expect_congr rfl fun y _ => expect_congr rfl fun x _ => by ring
      _ = 𝔼 y, 𝔼 x, P₁ x * P₂ y * F (x, y) :=
        expect_congr rfl fun y _ => by
          rw [h₁, mul_expect]; exact expect_congr rfl fun x _ => by ring
      _ = _ := expect_comm ..
  rw [← expect_div, this, expect_div]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_div]
  exact expect_congr rfl fun y _ => by ring

/-- Cauchy–Schwarz for a product likelihood. -/
theorem product_density {P₁ : Equiv.Perm (Fin m) → ℝ} {P₂ : Equiv.Perm (Fin N) → ℝ} {g₁ g₂ V : ℝ}
    (h₁ : 0 < (𝔼 x, P₁ x) ∧ (𝔼 x, (P₁ x)^2) ≤ Real.exp g₁ * (𝔼 x, P₁ x)^2)
    (h₂ : 0 < (𝔼 y, P₂ y) ∧ (𝔼 y, (P₂ y)^2) ≤ Real.exp g₂ * (𝔼 y, P₂ y)^2)
    {F : OrderPair m N → ℝ} (hF : (𝔼 p, F p) = 0) (hV : (𝔼 p, (F p)^2) ≤ V) :
    |𝔼 p : OrderPair m N, (P₁ p.1 * P₂ p.2 / ((𝔼 x, P₁ x) * 𝔼 y, P₂ y)) * F p| ≤
      Real.sqrt ((Real.exp (g₁ + g₂) - 1) * V) := by
  obtain ⟨p₁, s₁⟩ := h₁
  obtain ⟨p₂, s₂⟩ := h₂
  set E₁ := 𝔼 x, P₁ x
  set E₂ := 𝔼 y, P₂ y
  have hprod (f : Equiv.Perm (Fin m) → ℝ) (g : Equiv.Perm (Fin N) → ℝ) :
      (𝔼 p : OrderPair m N, f p.1 * g p.2) = (𝔼 x, f x) * 𝔼 y, g y := by
    rw [expect_prod', expect_mul]
    exact expect_congr rfl fun x _ => by simp only [mul_expect]
  refine density_centred ?_ ?_ hF hV
  · rw [← expect_div, hprod]
    exact div_self (by positivity)
  · have : (𝔼 p : OrderPair m N, (P₁ p.1 * P₂ p.2 / (E₁ * E₂))^2) =
        ((𝔼 x, (P₁ x)^2) * 𝔼 y, (P₂ y)^2) / (E₁ * E₂)^2 := by
      rw [← hprod (fun x => (P₁ x)^2) fun y => (P₂ y)^2, expect_div]
      exact expect_congr rfl fun p _ => by rw [div_pow, mul_pow]
    rw [this, add_sub_cancel, div_le_iff₀ (by positivity), Real.exp_add]
    calc
      _ ≤ (Real.exp g₁ * E₁^2) * (Real.exp g₂ * E₂^2) :=
        mul_le_mul s₁ s₂ (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring

/-- A function of the chain that only sees the rows of the clip `[-M, L]`. -/
structure ClipFunction (K g M L : ℕ) (F : OrderPair m N → ℝ) : Prop where
  inside : ∀ (x ρ : Equiv.Perm (Fin m)) (y : Equiv.Perm (Fin N)),
    (∀ i ∈ firstPositions m (K + L), ρ i = i) → F (x * ρ, y) = F (x, y)
  before : ∀ (x : Equiv.Perm (Fin m)) (y ρ : Equiv.Perm (Fin N)),
    (∀ i ∈ (firstPositions N (g - L))ᶜ, ρ i = i) → F (x, y * ρ) = F (x, y)
  behind : ∀ (x : Equiv.Perm (Fin m)) (y ρ : Equiv.Perm (Fin N)),
    (∀ i ∈ firstPositions N (g + M), ρ i = i) → F (x, y * ρ) = F (x, y)

set_option maxHeartbeats 800000 in
theorem tilt_centred {K g M L r : ℕ} {D ρ₁ ρ₂ τ V : ℝ} {w : Fin m → ℝ} {u : Fin N → ℝ}
    (hw : WeightAt w r D ρ₁ τ) (hu : WeightAt u r D ρ₂ τ) (hr : 10 ≤ r) (hK : 1 ≤ K)
    (hLM : L ≤ M) (hLK : 20 * L ≤ K) (hg : 8 ≤ g) (hMg : 8 * M ≤ g) (hL : 1 ≤ L) (hLg : 20 * L ≤ g)
    (hm : 19 * (r * K) ≤ 20 * m) (hN : 19 * (r * g) ≤ 20 * N)
    {T₁ : Row m} {T₂ : Row N} {i : ℕ} (hT₁ : ∀ x ∈ T₁, K + L ≤ x.val)
    (hT₂ : ∀ x ∈ T₂, x.val < i ∨ g + M ≤ x.val) (hi : i + L ≤ g)
    (c₁ : (T₁.card : ℝ) ≤ ρ₁ * m) (c₂ : (T₂.card : ℝ) ≤ ρ₂ * N)
    (c₃ : ((T₂ ∩ firstPositions N i).card : ℝ) ≤ 3 * ρ₂ * g)
    {F : OrderPair m N → ℝ} (hF : ClipFunction K g M L F) (hF₀ : (𝔼 p, F p) = 0)
    (hV : (𝔼 p, (F p)^2) ≤ V) :
    |tiltMean w u T₁ T₂ F| ≤ Real.sqrt ((Real.exp (3 * (tiltConstant D * τ^2)) - 1) * V) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrK : 10 * K ≤ r * K := Nat.mul_le_mul_right _ hr
  have hrg : 10 * g ≤ r * g := Nat.mul_le_mul_right _ hr
  have hp₁ := hw.pos
  have hp₂ := hu.pos
  have hs₁ := hw.small
  have hs₂ := hu.small
  -- scales
  have hscale {k n h : ℕ} (hk : k ≤ 2 * h) (hn : 19 * (r * h) ≤ 20 * n + 40 * h) (hkn : k ≤ n)
      (hh : 0 < h) : (k : ℝ) / (n + 1 - k : ℕ) ≤ 12 / r := by
    have hden : (0 : ℝ) < (n + 1 - k : ℕ) := by exact_mod_cast (show 0 < n + 1 - k by omega)
    rw [div_le_div_iff₀ hden hr₀]
    have h₁ : k * r ≤ 12 * (n + 1 - k) := by
      have a₁ : k * r ≤ 2 * h * r := Nat.mul_le_mul_right _ hk
      have a₂ : 10 * h ≤ r * h := Nat.mul_le_mul_right _ hr
      have a₃ : 2 * h * r = 2 * (r * h) := by ring
      omega
    exact_mod_cast h₁
  -- the inside cell
  let I := firstPositions m (K + L)
  have hI : I.card = K + L := firstPositions_card (by omega)
  have hT₁I : T₁ ⊆ Iᶜ := fun x hx => by
    rw [mem_compl]; intro h
    have := (mem_filter.mp h).2; have := hT₁ x hx; omega
  have hTc : T₁.card ≤ m - (K + L) := by
    have := card_le_card hT₁I
    rwa [card_compl, Fintype.card_fin, hI] at this
  have hone := hw.one_cell I (j := T₁.card)
    (c₁.trans (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (by omega) (by omega)
    (by rw [hI]; exact hscale (h := K) (by omega) (by omega) (by omega) (by omega))
    (by rwa [hI])
  have in₁ (f : Equiv.Perm (Fin m) → ℝ)
      (hf : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ I, ρ x = x) → f (π * ρ) = f π) :
      (𝔼 x, markWeight w T₁ x * f x) = 𝔼 x, cellMean w T₁.card (x • Iᶜ) * f x :=
    markWeight_mean hT₁I w hf
  -- the outside cells
  let I₁ := firstPositions N (g - L)
  let I₃ := (firstPositions N (g + M))ᶜ
  let I₂ := firstPositions N (g + M) \ I₁
  have hsub : I₁ ⊆ firstPositions N (g + M) := fun x hx => by
    have := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hI₁ : I₁.card = g - L := firstPositions_card (by omega)
  have hI₂ : I₂.card = L + M := by
    dsimp only [I₂]; rw [card_sdiff_of_subset hsub, hI₁, firstPositions_card (by omega)]; omega
  have hI₃ : I₃ = I₂ᶜ \ I₁ := by
    ext x
    simp only [I₃, I₂, mem_compl, mem_sdiff]
    constructor
    · exact fun h => ⟨fun h' => h h'.1, fun h' => h (hsub h')⟩
    · rintro ⟨h, h'⟩ hx; exact h ⟨hx, h'⟩
  let S₁ := T₂ ∩ firstPositions N i
  let S₃ := T₂ \ firstPositions N i
  have hS : S₁ ∪ S₃ = T₂ := by
    ext x; simp only [S₁, S₃, mem_union, mem_inter, mem_sdiff]; tauto
  have hSc : S₁.card + S₃.card = T₂.card := card_inter_add_card_sdiff _ _
  have hS₁ : S₁ ⊆ I₁ := fun x hx => by
    have := (mem_filter.mp (mem_inter.mp hx).2).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hS₃ : S₃ ⊆ I₃ := fun x hx => by
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    rw [mem_compl]; intro h
    have h₁ := (mem_filter.mp h).2
    rcases hT₂ x hx with h₂ | h₂
    · exact hx' (mem_filter.mpr ⟨mem_univ _, h₂⟩)
    · omega
  have h₁₃ : Disjoint I₁ I₃ := by rw [hI₃]; exact disjoint_sdiff
  have hgL : (19 : ℝ) * g ≤ 20 * (g - L : ℕ) := by
    exact_mod_cast (show 19 * g ≤ 20 * (g - L) by omega)
  have hNN : (N : ℝ) ≤ 4 * (N - (L + M) : ℕ) := by
    exact_mod_cast (show N ≤ 4 * (N - (L + M)) by omega)
  have htwo := hu.two_cells (I₁ := I₁) (I₂ := I₂) (I₃ := I₃) (T₁ := S₁) (T₃ := S₃)
    disjoint_sdiff hI₃ hS₁ hS₃ (by omega) (by omega)
    (by
      rw [hI₁]; refine c₃.trans ?_
      nlinarith)
    (by
      rw [hSc, hI₂]; refine c₂.trans ?_
      nlinarith)
    (by omega) (by omega)
    (by rw [hI₂]; exact hscale (h := g) (by omega) (by omega) (by omega) (by omega))
    (by rw [hI₁, hI₂]; exact hscale (h := g) (by omega) (by omega) (by omega) (by omega))
  have in₂ (f : Equiv.Perm (Fin N) → ℝ)
      (hf₁ : ∀ π ρ : Equiv.Perm (Fin N), (∀ x ∈ I₁ᶜ, ρ x = x) → f (π * ρ) = f π)
      (hf₃ : ∀ π ρ : Equiv.Perm (Fin N), (∀ x ∈ I₃ᶜ, ρ x = x) → f (π * ρ) = f π) :
      (𝔼 y, markWeight u T₂ y * f y) =
        𝔼 y : Equiv.Perm (Fin N), cellMean u S₁.card (y • I₁) * cellMean u S₃.card (y • I₃) * f y := by
    have := markWeight_mean_two h₁₃ hS₁ hS₃ u hf₁ hf₃
    rwa [hS] at this
  rw [tiltMean_eq (P₁ := fun x => cellMean w T₁.card (x • Iᶜ))
    (P₂ := fun y => cellMean u S₁.card (y • I₁) * cellMean u S₃.card (y • I₃)) F
    (fun y => in₁ (fun x => F (x, y)) fun π ρ hρ => hF.inside π ρ y hρ)
    (fun x => in₂ (fun y => F (x, y)) (fun π ρ hρ => hF.before x π ρ hρ)
      fun π ρ hρ => hF.behind x π ρ (by simpa only [I₃, compl_compl] using hρ))
    (by simpa using in₁ (fun _ => 1) fun _ _ _ => rfl)
    (by simpa using in₂ (fun _ => 1) (fun _ _ _ => rfl) fun _ _ _ => rfl)]
  have := product_density hone htwo hF₀ hV
  rwa [show tiltConstant D * τ^2 + 2 * (tiltConstant D * τ^2) = 3 * (tiltConstant D * τ^2) by ring]
    at this

end WindowFull
