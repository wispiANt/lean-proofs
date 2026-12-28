module

public import Joined.Full.Linear
public import Joined.Full.RowBound
public import Joined.Full.TiltBound
public import Joined.Short.LowerSizes

@[expose] public section

/-! The cutoff and the score of a chain only see the rows of the clip. -/

open Finset Window WindowMerge LastTools WindowTree WindowRanks WindowShort
open scoped BigOperators Pointwise

namespace WindowFull

theorem orderedPrefix_eq {m : ℕ} (e : Equiv.Perm (Fin m)) (k : ℕ) :
    orderedPrefix e k = e • firstPositions m k := by
  ext x
  rw [← inv_smul_mem_iff]
  simp only [orderedPrefix, firstPositions, mem_filter, mem_univ, true_and]
  rfl

theorem orderedPrefix_fix {m k l : ℕ} (hkl : k ≤ l) (e ρ : Equiv.Perm (Fin m))
    (hρ : ∀ i ∈ firstPositions m l, ρ i = i) : orderedPrefix (e * ρ) k = orderedPrefix e k := by
  rw [orderedPrefix_eq, orderedPrefix_eq, mul_smul, smul_eq_of_fix (A := firstPositions m l) _ hρ]
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le hkl⟩

theorem orderedPrefix_fix' {m k l : ℕ} (hkl : l ≤ k) (e ρ : Equiv.Perm (Fin m))
    (hρ : ∀ i ∈ (firstPositions m l)ᶜ, ρ i = i) :
    orderedPrefix (e * ρ) k = orderedPrefix e k := by
  rw [orderedPrefix_eq, orderedPrefix_eq, mul_smul]
  congr 1
  have h := smul_compl_of_fix (A := (firstPositions m k)ᶜ) (ρ := ρ) fun x hx => hρ x (by
    rw [mem_compl] at hx ⊢
    exact fun h => hx (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans_le hkl⟩))
  rwa [compl_compl] at h

variable {a : Parameters} {b : Split a}

/-- A function of the rows of the clip is a `ClipFunction`. -/
theorem clipFunction_of_rows (hm : b.m ≤ a.n) {M L : ℕ} {F : ChainOrders b → ℝ}
    (h : ∀ o o' : ChainOrders b, (∀ z : ℤ, -(M : ℤ) ≤ z → z ≤ L →
      (chainOfOrders o).row z = (chainOfOrders o').row z) → F o = F o') :
    ClipFunction (m := b.m) (N := b.N) b.K b.g M L F := by
  refine ⟨fun x ρ y hρ => h _ _ fun z hz hz' => ?_, fun x y ρ hρ => h _ _ fun z hz hz' => ?_,
    fun x y ρ hρ => h _ _ fun z hz hz' => ?_⟩
  · rw [chain_row_prefix hm, chain_row_prefix hm, orderedPrefix_fix (by omega) x ρ hρ]
  · rw [chain_row_prefix hm, chain_row_prefix hm, orderedPrefix_fix' (by omega) y ρ hρ]
  · rw [chain_row_prefix hm, chain_row_prefix hm, orderedPrefix_fix (by omega) y ρ hρ]

/-- The residual of the linear projection of the cutoff. -/
noncomputable def cutoffResidual (b : Split a) (D : Family a.n) (M L : ℕ) (μ : ℝ)
    (c : Fin a.n → ℝ) (o : ChainOrders b) : ℝ :=
  (familyCutoff b D M L o : ℝ) - μ - score c ((chainOfOrders o).row 0)

theorem residual_clip (hm : b.m ≤ a.n) (D : Family a.n) (M L : ℕ) (μ : ℝ) (c : Fin a.n → ℝ) :
    ClipFunction (m := b.m) (N := b.N) b.K b.g M L (cutoffResidual b D M L μ c) := by
  refine clipFunction_of_rows hm fun o o' h => ?_
  have hle (o o' : ChainOrders b) (h : ∀ z : ℤ, -(M : ℤ) ≤ z → z ≤ L →
      (chainOfOrders o).row z = (chainOfOrders o').row z) :
      familyCutoff b D M L o ≤ familyCutoff b D M L o' :=
    lastPassing_mono (lo := -(M : ℤ)) (lo' := -(M : ℤ)) (hi := L) le_rfl (by omega)
      fun z hz hp => by
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hz
        exact h z h₁.le h₂ ▸ hp
  unfold cutoffResidual
  rw [h 0 (by omega) (by omega),
    le_antisymm (hle o o' h) (hle o' o fun z h₁ h₂ => (h z h₁ h₂).symm)]

theorem row_score_split (hm : b.m ≤ a.n) (o : ChainOrders b) (c : Fin a.n → ℝ) :
    score c ((chainOfOrders o).row 0) =
      (∑ i ∈ firstPositions b.m b.K, c (insideLabel hm (o.1 i))) +
        ∑ i ∈ firstPositions b.N b.g, c (outsideLabel hm (o.2 i)) := by
  rw [chain_score hm, orderedPrefix_eq, orderedPrefix_eq, smul_eq_map, smul_eq_map, sum_map,
    sum_map, show ((b.K : ℤ) + 0).toNat = b.K by omega, show ((b.g : ℤ) - 0).toNat = b.g by omega]
  rfl

theorem sum_powersetCard_map {m n : ℕ} (ι : Fin m ↪ Fin n) (N : ℕ) (f : Row n → ℝ) :
    ∑ S ∈ (univ.map ι).powersetCard N, f S =
      ∑ S ∈ (univ : Row m).powersetCard N, f (S.map ι) := by
  rw [powersetCard_map, sum_map]; rfl

theorem wincl_map {m n : ℕ} (ι : Fin m ↪ Fin n) (w : Fin n → ℝ) (N : ℕ) (x : Fin m) :
    wincl (univ.map ι) w N {ι x} = wincl univ (fun y => w (ι y)) N {x} := by
  unfold wincl wmean es
  rw [sum_powersetCard_map, sum_powersetCard_map]
  simp only [prod_map, singleton_subset_iff, mem_map']

theorem sum_wincl_map {m n : ℕ} (ι : Fin m ↪ Fin n) (w y : Fin n → ℝ) (N : ℕ) :
    ∑ x ∈ univ.map ι, y x * wincl (univ.map ι) w N {x} =
      ∑ x, y (ι x) * wincl univ (fun y => w (ι y)) N {x} := by
  rw [sum_map]
  exact sum_congr rfl fun x _ => by rw [wincl_map]

/-- The inclusion sum of centred coefficients is controlled by the prefix scores of a uniform
order: marks behind the prefix lower its mean. -/
theorem inclusion_bound {m k r N : ℕ} {D ρ τ V : ℝ} {w c : Fin m → ℝ} (hw : WeightAt w r D ρ τ)
    (hr : 10 ≤ r) (hk : 1 ≤ k) (hm : 19 * (r * k) ≤ 20 * m) (hN : (N : ℝ) ≤ ρ * m)
    (hc : ∑ x, c x = 0)
    (hV : (𝔼 π : Equiv.Perm (Fin m), (∑ i ∈ firstPositions m k, c (π i))^2) ≤ V) :
    (k : ℝ) / (m - N) * |∑ y, c y * wincl univ w N {y}| ≤
      Real.sqrt ((Real.exp (tiltConstant D * τ^2) - 1) * V) := by
  have hρ := hw.pos
  have hρ' := hw.small
  have hrk : 10 * k ≤ r * k := Nat.mul_le_mul_right _ hr
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hN₁ : 24 * N ≤ m := by
    have : (24 : ℝ) * N ≤ m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact_mod_cast this
  let T : Row m := (firstPositions m (m - N))ᶜ
  have hT : T.card = N := by
    dsimp only [T]; rw [card_compl, Fintype.card_fin, firstPositions_card (by omega)]; omega
  let I := firstPositions m k
  have hI : I.card = k := firstPositions_card (by omega)
  have hTI : T ⊆ Iᶜ := compl_subset_compl.mpr fun x hx =>
    mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
  have hd : T ∩ I = ∅ := by
    rw [← disjoint_iff_inter_eq_empty]
    exact disjoint_left.mpr fun x hx hx' => mem_compl.mp (hTI hx) hx'
  have hscale : (k : ℝ) / (m + 1 - k : ℕ) ≤ 12 / r := by
    have hden : (0 : ℝ) < (m + 1 - k : ℕ) := by exact_mod_cast (show 0 < m + 1 - k by omega)
    rw [div_le_div_iff₀ hden hr₀]
    exact_mod_cast (show k * r ≤ 12 * (m + 1 - k) by rw [mul_comm k r]; omega)
  have hone := hw.one_cell I (j := N)
    (hN.trans (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (by omega) (by omega)
    (by rwa [hI]) (by omega)
  let F (π : Equiv.Perm (Fin m)) := ∑ i ∈ I, c (π i)
  have hmean (f : Equiv.Perm (Fin m) → ℝ)
      (hf : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ I, ρ x = x) → f (π * ρ) = f π) :
      (𝔼 x, markWeight w T x * f x) = 𝔼 x, cellMean w N (x • Iᶜ) * f x := by
    have := markWeight_mean hTI w hf
    rwa [hT] at this
  have h₁ := hmean F fun π ρ hρ => sum_congr rfl fun i hi => by
    rw [Equiv.Perm.mul_apply, hρ i hi]
  have h₂ : (𝔼 x, markWeight w T x) = 𝔼 x : Equiv.Perm (Fin m), cellMean w N (x • Iᶜ) := by
    simpa using hmean (fun _ => 1) fun _ _ _ => rfl
  have h₃ := tilt_positions hw.weight_pos hc T I (by omega)
  rw [hd, hT, hI] at h₃
  have hF₀ : (𝔼 π, F π) = 0 := by
    have := prefix_mean_zero (n := m) (k := k) (by omega) hc
    refine Eq.trans (expect_congr rfl fun π _ => ?_) this
    unfold score
    rw [orderedPrefix_eq, smul_eq_map, sum_map]; rfl
  set E := 𝔼 x : Equiv.Perm (Fin m), cellMean w N (x • Iᶜ)
  obtain ⟨p₁, s₁⟩ := hone
  have h₄ := density_centred (Λ := fun x : Equiv.Perm (Fin m) => cellMean w N (x • Iᶜ) / E)
    (F := F) (v := Real.exp (tiltConstant D * τ^2) - 1) (V := V)
    (by rw [← expect_div]; exact div_self p₁.ne')
    (by
      simp only [div_pow]
      rw [← expect_div, div_le_iff₀ (by positivity)]
      linarith) hF₀ hV
  have h₅ : (𝔼 x : Equiv.Perm (Fin m), cellMean w N (x • Iᶜ) / E * F x) =
      (𝔼 x, markWeight w T x * F x) / 𝔼 x, markWeight w T x := by
    rw [h₁, h₂, expect_div]
    exact expect_congr rfl fun x _ => by ring
  rw [h₅, h₃] at h₄
  have hmN : (0 : ℝ) < m - N := by
    have : (24 : ℝ) * N ≤ m := by exact_mod_cast hN₁
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  refine le_trans (le_of_eq ?_) h₄
  rw [abs_mul]
  congr 1
  rw [card_empty, Nat.cast_zero, zero_div, sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

end WindowFull
