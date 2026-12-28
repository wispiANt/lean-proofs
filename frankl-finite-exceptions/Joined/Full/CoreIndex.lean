module

public import Joined.Full.Reject
public import Joined.Full.RowsMean
public import Joined.Full.SingleRow
public import Joined.Full.TreeBound

@[expose] public section

/-! 25.3(b) and (c) for one index: the tree bound and the average over the rows together. -/

open Finset Window WindowMerge LastTools WindowTree WindowRanks WindowShort
open scoped BigOperators Pointwise

namespace WindowFull

/-- The sum of the tilted failures in the tree bound, at `J = 8`. -/
noncomputable def failureBudget (C c T₀ : ℝ) (B₀ q : ℕ) (τ₀ δ : ℝ) : ℝ :=
  80 * (δ/(q : ℝ)^(8-1)) + ((C*B₀+18*(B₀ : ℝ)^2)*B₀+2) * δ^(1+min c 1) +
    (τ₀ * Real.sqrt δ) *
      (B₀ * (Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2)) * Real.exp (B₀*T₀^2/2)) + 2)

/-- The curvature terms of the tree bound. -/
noncomputable def curvatureBudget (M L K q : ℕ) (h : ℝ) : ℝ :=
  let C₀ := 120*(1+(1/260 : ℝ))*(M : ℝ)^2
  let base := (1+(1/260 : ℝ))*((q : ℝ)+1)*((M : ℝ)+L)^2
  let charge := 2*C₀
  let D₀ := (230*(M : ℝ)^2/K)*((q : ℝ)+1)^2
  let D₁ := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*K)
  (max D₀ D₁)*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))

/-- The smallness of the missing density that the tree needs. -/
def SmallMissing (κ κ' δ₀ T₀ h δ : ℝ) : Prop :=
  δ ≤ 1 ∧ δ ≤ δ₀ ∧ δ^(κ/2) ≤ 1/2 ∧ Real.exp (T₀^2/2) * δ^(κ/4) ≤ 1/4 ∧
    Real.exp (T₀^2/2) * δ^(κ'/4) ≤ 1/4 ∧ (δ^(κ'/4))^(2/h : ℝ) ≤ 1/2

/-- The size conditions of the tree at the clip `4 q L`. -/
structure Rooms (a : Parameters) (K M L q k₀ : ℕ) (h : ℝ) : Prop where
  rows : q * q ≤ a.r
  K_le : K ≤ a.d
  m_le : (Split.pure a K).m ≤ a.n
  u_nonneg : 0 ≤ a.u
  L_pos : 1 ≤ L
  clip : 4 * q * L ≤ M
  clipK : 8 * M ≤ K
  clipg : 8 * M ≤ (Split.pure a K).g
  large : 8000 ≤ K
  k₀_le : k₀ ≤ K - L
  k₀_le' : k₀ ≤ (Split.pure a K).g + L
  outside : 19 * (a.r * (Split.pure a K).g) ≤ 20 * (Split.pure a K).N
  z_le : 8 * a.r / q + 1 ≤ a.t
  merge : let C := 2300000/(K : ℝ)
    let U := 2 + ((4 * q * L : ℕ) : ℝ) + L
    completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
      completedMergerMeanError C h * U ≤ 1/100

set_option maxHeartbeats 1600000 in
theorem core_index (q : ℕ) (hq : 8000 < q) :
    ∃ (C c κ κ' δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < κ' ∧ 0 < δ₀ ∧
    ∀ {a : Parameters} {K M L : ℕ} {D : Family a.n} {μ : ℝ} {c₀ : Fin a.n → ℝ} {h : ℝ} {B₀ : ℕ},
      Rooms a K M L q k₀ h → Admissible a D → Shifted D → 2 < h → h < 256/127 →
      2 ≤ (κ/2) * B₀ →
      let b := Split.pure a K
      let P := initialSegment a.n b.m
      let z := 8 * a.r / q + 1
      CenteredOnParts b c₀ →
      ∀ {w : Fin a.n → ℝ} {N₁ N₂ : ℕ} {D₀ τ R V T₀ : ℝ}, 0 < D₀ →
      N₁ ≤ a.t - z → N₂ ≤ a.t + a.u.toNat - z →
      PartTilt P a.r w N₁ D₀ τ → PartTilt Pᶜ a.r w N₂ D₀ τ →
      24 * (((N₁ : ℝ) + a.r) / b.m) ≤ 1 → 24 * (((N₂ : ℝ) + a.r) / b.N) ≤ 1 →
      (𝔼 o : ChainOrders b, cutoffResidual b D M L μ c₀ o) = 0 →
      (𝔼 o : ChainOrders b, (cutoffResidual b D M L μ c₀ o)^2) ≤ R →
      (∀ hm : b.m ≤ a.n, (𝔼 π : Equiv.Perm (Fin b.m),
        (∑ i ∈ firstPositions b.m b.K, c₀ (insideLabel hm (π i)))^2) ≤ V ∧
        (𝔼 π : Equiv.Perm (Fin b.N),
          (∑ i ∈ firstPositions b.N b.g, c₀ (outsideLabel hm (π i)))^2) ≤ V) →
      let G := tiltConstant D₀ * τ^2
      Real.sqrt (G + G) ≤ T₀ → SmallMissing κ κ' δ₀ T₀ h (b.reject D L) →
      μ - (∑ x, signedCoeff b.m c₀ x * partInclusion b w N₁ N₂ x) / a.r ≤
        ((8 : ℕ) : ℝ) / q + (curvatureBudget (4 * q * L) L K q h +
          2 * ((4 * q * L : ℕ) : ℝ) * failureBudget C c T₀ B₀ q (Real.sqrt (G + G)) (b.reject D L)) +
        rowsError b a.t (a.t + a.u.toNat) N₁ N₂ G R V := by
  obtain ⟨C, c, κ, κ', δ₀, k₀, hC, hc, hκ, hκ', hδ₀, htree⟩ :=
    cyclic_tree_bound 8 q le_rfl (by omega)
  refine ⟨C, c, κ, κ', δ₀, k₀, hC, hc, hκ, hκ', hδ₀, ?_⟩
  intro a K M L D μ c₀ h B₀ hR hF hshift hh hh' hB₀ b P z hcen w N₁ N₂ D₀ τ R V T₀ hD₀ hN₁ hN₂
    hw₁ hw₂ hρ₁ hρ₂ hres₀ hres hV G hG hδ
  obtain ⟨hrow, hKd, hm, hu, hL, hclip, hMK, hMg, hlarge, hk₀, hk₀', hout, hz, hmerge⟩ := hR
  have hqq : 8000 * q ≤ q * q := Nat.mul_le_mul_right _ hq.le
  have hr : 0 < a.r := by omega
  have em : b.m = a.t + a.r * K := rfl
  have hbK : b.K = K := rfl
  have hgd : b.K + b.g = a.d := Nat.add_sub_cancel' hKd
  have hmN : b.m + b.N = a.n := Nat.add_sub_cancel' hm
  have eN : b.N + a.t + a.u.toNat = a.r * b.g := by
    have h₁ : ((a.u.toNat : ℕ) : ℤ) = (a.r : ℤ) * a.d - a.n := Int.toNat_of_nonneg hu
    have h₂ : (a.r : ℤ) * a.d = a.r * b.K + a.r * b.g := by
      rw [← hgd]; push_cast; ring
    have h₃ : (b.m : ℤ) = a.t + a.r * b.K := by rw [em, hbK]; push_cast; ring
    have h₄ : (b.m : ℤ) + b.N = a.n := by exact_mod_cast hmN
    have : ((b.N + a.t + a.u.toNat : ℕ) : ℤ) = ((a.r * b.g : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  change 8 * M ≤ b.g at hMg
  change 19 * (a.r * b.g) ≤ 20 * b.N at hout
  have hqL : 8000 * L ≤ q * L := Nat.mul_le_mul_right _ hq.le
  have h4 : 4 * q * L = 4 * (q * L) := by ring
  have hrK : 8000 * K ≤ a.r * K := Nat.mul_le_mul_right _ (by omega)
  have hrg : 8000 * b.g ≤ a.r * b.g := Nat.mul_le_mul_right _ (by omega)
  have hz₂ : 2 ≤ z := by
    have : 1 ≤ 8 * a.r / q := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    omega
  change z ≤ a.t at hz
  -- the slots
  let A : Row b.m := firstPositions b.m (a.t - z)
  let H : Row b.m := firstPositions b.m N₁
  have hA : A.card = a.t - z := firstPositions_card (by omega)
  have hH : H.card = N₁ := firstPositions_card (by omega)
  have hHA : H ⊆ A := fun x hx => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hx).2.trans_le hN₁⟩
  let slots := a.t + a.u.toNat - z
  let label : Fin slots ↪ Fin b.N := Fin.castLEEmb (by omega)
  have hlab : (univ.map label).card = slots := by simp
  let σ := insideLabel (b := b) hm
  let τ' := outsideLabel (b := b) hm
  let E : CompletedOrderData (b.m - A.card) (b.N - (univ.map label).card) a.n :=
    { inside := realizedFreeEmbedding A 1 σ
      outside := realizedFreeEmbedding (univ.map label) 1 τ'
      family := D, K := K, g := b.g, L := L, M := 4 * q * L, J := 8, q := q }
  obtain ⟨t, s, -, hts, ht, hs, f₁, f₂, f₃, f₄, f₅, f₆⟩ :=
    actual_designated_top_groups (q := q) (r := a.r) (by omega) hrow
  have ht₀ := shape_rows_pos t
  have hs₀ := shape_rows_pos s
  have hm₀ : 0 < b.m := by omega
  have hN₀ : 0 < b.N := by omega
  have wI : WeightAt (fun y => w (insideLabel hm y)) a.r D₀ (((N₁ : ℝ) + a.r) / b.m) τ :=
    partTilt_weightAt (map_insideLabel_univ hm) hD₀ hr hm₀ hρ₁ hw₁
  have wO : WeightAt (fun y => w (outsideLabel hm y)) a.r D₀ (((N₂ : ℝ) + a.r) / b.N) τ :=
    partTilt_weightAt (map_outsideLabel_univ hm) hD₀ hr hN₀ hρ₂ hw₂
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hm₀' : (0 : ℝ) < b.m := by exact_mod_cast hm₀
  have hN₀' : (0 : ℝ) < b.N := by exact_mod_cast hN₀
  have d₁ : (N₁ : ℝ) + a.r = ((N₁ : ℝ) + a.r) / b.m * b.m := by field_simp
  have d₂ : (N₂ : ℝ) + a.r = ((N₂ : ℝ) + a.r) / b.N * b.N := by field_simp
  have hG₀ : 0 ≤ G := mul_nonneg (tiltConstant_pos hD₀).le (sq_nonneg _)
  have hNg : b.N ≤ a.r * b.g := by omega
  have hdens : NodeDensity H label N₂ (fun y => w (insideLabel hm y))
      (fun y => w (outsideLabel hm y)) t s a.r K b.g L G G :=
    node_density H label hN₂ hts ht hs (by omega) (by omega) (by omega) (by omega)
      (by omega) hout hNg hD₀ wI.pos wO.pos wI.small wO.small
      (by rw [hH]; linarith) d₂.le wI.lower wO.lower wI.osc wO.osc wI.square wO.square
  have hrej := reject_eq (b := b) hm hgd D (L := L) (by omega)
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hδ
  have hsep (x) (hx : x ∈ univ.map σ) (y) (hy : y ∈ univ.map τ') : x < y := by
    obtain ⟨x, _, rfl⟩ := mem_map.mp hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hy
    change x.val < b.m + y.val
    have := x.isLt; omega
  have T := htree A H hHA label N₂ σ τ' (fun x y h => h)
    (fun x y h => by change b.m + x.val < b.m + y.val; exact Nat.add_lt_add_left h _)
    (disjoint_left.mpr fun x hx hy => lt_irrefl _ (hsep x hx x hy)) hsep
    (by
      dsimp only [σ, τ']
      rw [map_insideLabel_univ, map_outsideLabel_univ, union_compl]) E hF hshift
    (by change b.m = a.r * K + a.t; omega) eN (z := z) (by omega)
    (by dsimp only [slots]; omega) hout (by change 20 ≤ b.g; omega) hz₂ rfl hgd t s hts hr ht hs
    hL rfl (by change 20 * L ≤ 4 * q * L; omega) (by change 2 ≤ q; omega)
    (by change 8 * (4 * q * L) ≤ K; omega) (by change 8 * (4 * q * L) ≤ b.g; omega)
    (by change 8 ≤ a.r * b.g; omega) hlarge f₁ f₂ f₃ f₄ f₅ f₆ rfl rfl
    (by change 20 * L ≤ K; omega) (by change 20 * L ≤ b.g; omega)
    (by change (K - L) + (K - L) ≤ b.m; omega)
    (by change (b.g + L) + (b.g + L) ≤ b.N; omega) hk₀
    hk₀'
    (fun y => w (insideLabel hm y)) (fun y => w (outsideLabel hm y)) wI.weight_pos wO.weight_pos
    G G T₀ hG₀ hG₀ hdens B₀ hB₀ h hh hh' hmerge hG
  have T' := T (by rw [← hrej] at g₁; exact g₁) (by rw [← hrej] at g₂; exact g₂)
    (by rw [← hrej] at g₃; exact g₃) (by rw [← hrej] at g₄; exact g₄)
    (by rw [← hrej] at g₅; exact g₅) (by rw [← hrej] at g₆; exact g₆)
  let row (j : ℕ) : ℝ := ∑ p, markedForestWeight H (designatedMarkedSlots label N₂)
      (fun y => w (insideLabel hm y)) (fun y => w (outsideLabel hm y)) p * (𝔼 π,
        (designatedClippedCutoff (E.withOrders (realizedFreeEmbedding A p.1 (insideLabel hm))
            (realizedFreeEmbedding (univ.map label) p.2 (outsideLabel hm)))
          (fun _ : Fin 1 => designatedForestSingle
            (realizedRepeatEmbedding label p.2 (outsideLabel hm)) t s j) π : ℝ))
  have T₃ : (∑ j ∈ range a.r, row j) / (a.r : ℝ) ≤ ((8 : ℕ) : ℝ) / q +
      (curvatureBudget (4 * q * L) L K q h +
        2 * ((4 * q * L : ℕ) : ℝ) * failureBudget C c T₀ B₀ q (Real.sqrt (G + G)) (b.reject D L)) := by
    rw [← hrej]
    exact T'
  -- the rows
  have hslots : 20 * slots ≤ a.r * b.g := by dsimp only [slots]; omega
  have hsingle (j : ℕ) : (designatedForestSingle label t s j).card + L ≤ b.g := by
    have h₁ := single_card_le label hts ht hs hr j
    have h₂ : ((designatedForestSingle label t s j).card : ℝ) * a.r ≤ 3 * (slots + a.r) := by
      rwa [le_div_iff₀ hr₀] at h₁
    have h₃ : (designatedForestSingle label t s j).card * a.r ≤ 3 * (slots + a.r) := by
      exact_mod_cast h₂
    by_contra hcon
    push Not at hcon
    have h₄ : 8 * b.g ≤ 10 * (designatedForestSingle label t s j).card := by omega
    have h₅ := Nat.mul_le_mul_right a.r h₄
    have h₆ : 100 * a.r ≤ b.g * a.r := Nat.mul_le_mul_right _ (by omega)
    have h₇ : a.r * b.g = b.g * a.r := mul_comm _ _
    have h₈ : 8 * b.g * a.r = 8 * (b.g * a.r) := by ring
    have h₉ : 10 * (designatedForestSingle label t s j).card * a.r =
      10 * ((designatedForestSingle label t s j).card * a.r) := by ring
    omega
  have hbound (j : ℕ) := row_bound (b := b) hm hgd (D := D) (M := M) (L := L) A H hHA label N₂ E
    rfl rfl rfl rfl hclip (by change 4 * q * L ≤ K; omega)
    (by rw [hA, em, hbK]; omega) (by change b.g + 4 * q * L ≤ b.N - (univ.map label).card; rw [hlab]; dsimp only [slots]; omega)
    t s j (hsingle j) (w := fun y => w (insideLabel hm y)) (u := fun y => w (outsideLabel hm y))
    wI.weight_pos wO.weight_pos
  choose T₁ T₂ e₁ e₂ e₃ e₄ e₅ e₆ using hbound
  have hmk : (designatedMarkedSlots label N₂).card = N₂ := marked_slots_card label hN₂
  obtain ⟨v₁, v₂⟩ := hV hm
  have := rows_mean (b := b) (D := D) (M := M) (L := L) (tI := a.t) (tO := a.t + a.u.toNat) hm hcen
    wI wO (by omega) (by change 1 ≤ K; omega) (by omega) (by change 20 * L ≤ K; omega) (by omega)
    hMg hL (by omega) (by change 19 * (a.r * K) ≤ _; omega) hout (by rw [em, hbK]; omega) (by omega)
    (by omega) (by omega) (by linarith) (by linarith) hres₀ hres v₁ v₂ row T₁ T₂
    (fun j => (designatedForestSingle label t s j).card)
    (fun j => (designatedMarkedSlots label N₂ ∩ designatedForestSingle label t s j).card)
    (fun j _ => (e₁ j).trans hH) (fun j _ => (e₂ j).trans hmk)
    (fun j _ x hx => by
      have := e₄ j x hx
      rw [hA] at this
      change K + L ≤ _
      omega)
    (fun j _ x hx => by
      rcases e₅ j x hx with h | h
      · exact Or.inl h
      · rw [hlab] at h
        dsimp only [slots] at h
        exact Or.inr (by omega))
    (fun j _ => hsingle j) (fun j _ => e₃ j)
    (fun j _ => by
      refine (single_marks_le label hN₂ hts ht hs hr j).trans ?_
      rw [div_le_iff₀ hr₀]
      have h₁ : (b.N : ℝ) ≤ a.r * b.g := by exact_mod_cast hNg
      have h₂ := mul_le_mul_of_nonneg_left h₁ wO.pos.le
      rw [← d₂] at h₂
      linarith)
    (by
      rw [← hts]
      have hsub : designatedMarkedSlots label N₂ ⊆ univ.map label :=
        map_subset_map.mpr (subset_univ _)
      have := marks_visited label t s ht₀ hs₀ (designatedMarkedSlots label N₂) hsub
      rw [hmk] at this
      exact this)
    (fun j _ => e₆ j)
  linarith

end WindowFull
