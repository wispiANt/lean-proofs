module

public import Joined.Short.SlabNegligible

@[expose] public section

/-! §28.2, conclusion: one slab is negligible. No central limit theorem is needed: the
point lower bounds for the counts are uniform for bounded and growing `S`. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {I O : (i : ℕ) → Row (s.params i).n}

set_option maxHeartbeats 1600000 in
theorem one_slab_negligible (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : SlabTest s K S I O) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∀ᶠ i in atTop, ((I i).card : ℝ) ≤ κ * (s.params i).r * (S i)^2 ∨
      ((O i).card : ℝ) ≤ κ * (s.params i).r * (S i)^2 := by
  classical
  obtain ⟨C₀, hC₀, hsize⟩ := h.size
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  let w₁ := Real.exp (-(132 * (11 + 2 * (C + 1)) / κ)) / (8 * (C + 1) + 2)
  have hw₁ : 0 < w₁ := by positivity
  let ζ := min 1 (w₁^2 / 16)
  have hζ : 0 < ζ := by positivity
  let G := 200 * (C + 1)
  have hG : 0 < G := by positivity
  filter_upwards [hS, h.inside, h.outside, hsize, h.accept ζ hζ 5 (by norm_num),
    h.reject ζ hζ 5 (by norm_num), hs.2.1.eventually_ge_atTop ⌈100 / κ⌉₊, hP,
    slab_scales hs hc₁ hP hA hS hSH (τ := κ / 2) (G := G) (B := 5) (by positivity) (by norm_num)
      (by dsimp only [G]; linarith)]
    with i hS hI hO hsize hacc hrej hr hPi hsc
  replace hI : I i ⊆ initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m := by
    obtain ⟨p, hp⟩ := hI; rw [hp]; exact sdiff_subset
  replace hO : O i ⊆ (initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m)ᶜ := by
    obtain ⟨p, hp⟩ := hO; rw [hp]
    exact fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  let a := s.params i
  let b := Split.pure a (K i)
  let r : ℝ := (s.params i).r
  let T := S i
  obtain ⟨hm₀, hN₀, hGK, hGg, hKm, hgN, hGm, hGN, hmean⟩ := hsc
  change G * T^2 ≤ (b.K : ℝ) at hGK
  change G * T^2 ≤ (b.g : ℝ) at hGg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  change G * r * T^2 ≤ (b.m : ℝ) at hGm
  change G * r * T^2 ≤ (b.N : ℝ) at hGN
  change 1 ≤ T at hS
  have hT₀ : 0 < T := by linarith
  have hTT : T ≤ T^2 := by nlinarith
  have hrκ : 100 / κ ≤ r := (Nat.le_ceil _).trans (by
    change (⌈100 / κ⌉₊ : ℝ) ≤ ((s.params i).r : ℝ); exact_mod_cast hr)
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hrκ
  have hr₁ : 100 ≤ κ * r := by rwa [div_le_iff₀ hκ, mul_comm] at hrκ
  have hr₂ : 100 ≤ r := by nlinarith
  by_contra! hcon
  obtain ⟨hu, hv⟩ := hcon
  change κ * r * T^2 < ((I i).card : ℝ) at hu
  change κ * r * T^2 < ((O i).card : ℝ) at hv
  set u : ℝ := ((I i).card : ℝ) with hud
  set v : ℝ := ((O i).card : ℝ) with hvd
  change u + v ≤ C₀ * r * T^2 at hsize
  have hCr : C₀ * r * T^2 ≤ C * r * T^2 := by
    have := le_max_left C₀ 1
    gcongr
  have hu₀ : 0 ≤ u := Nat.cast_nonneg _
  have hv₀ : 0 ≤ v := Nat.cast_nonneg _
  have huC : u ≤ C * r * T^2 := by linarith
  have hvC : v ≤ C * r * T^2 := by linarith
  have hrT : 0 ≤ r * T^2 := by positivity
  have hCG : 2 * (C * r * T^2) ≤ G * r * T^2 := by dsimp only [G]; nlinarith
  have hCG' : C * r * T^2 ≤ G * r * T^2 := by linarith [mul_nonneg (show 0 ≤ C by linarith) hrT]
  have hCGK : 2 * (100 * (C + 1) * T^2) ≤ G * T^2 := by dsimp only [G]; linarith
  have hT2 : 0 ≤ T^2 := sq_nonneg T
  have hCT : T^2 ≤ C * T^2 := le_mul_of_one_le_left hT2 hC
  have ur : u / r ≤ u / 100 := div_le_div_of_nonneg_left hu₀ (by norm_num) hr₂
  have vr : v / r ≤ v / 100 := div_le_div_of_nonneg_left hv₀ (by norm_num) hr₂
  have hu100 : 100 * T^2 ≤ u := by
    have := mul_le_mul_of_nonneg_right hr₁ hT2; linarith
  have hv100 : 100 * T^2 ≤ v := by
    have := mul_le_mul_of_nonneg_right hr₁ hT2; linarith
  have ur₀ : 0 ≤ u / r := by positivity
  have vr₀ : 0 ≤ v / r := by positivity
  -- the number of swaps
  let k := ⌈4 * T⌉₊
  have hk₁ : 4 * T ≤ k := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ 5 * T := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * T by linarith)
    linarith
  have hkK : (k : ℝ) ≤ b.K / 2 := by
    have : 10 * T^2 ≤ G * T^2 := by
      refine mul_le_mul_of_nonneg_right ?_ hT2; dsimp only [G]; linarith
    linarith
  have hkKn : k ≤ b.K := by exact_mod_cast (show (k : ℝ) ≤ b.K by linarith [Nat.cast_nonneg (α := ℝ) b.K])
  have hkg : (k : ℝ) ≤ b.g := by
    have : 10 * T^2 ≤ G * T^2 := by
      refine mul_le_mul_of_nonneg_right ?_ hT2; dsimp only [G]; linarith
    linarith
  have hgK : b.K + b.g = a.d := Nat.add_sub_cancel' hPi.1
  have hm : b.m ≤ a.n := hPi.2.le
  let Pi := initialSegment a.n b.m
  have cP : Pi.card = b.m := card_initialSegment hm
  have cQ : Piᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, cP]; rfl
  -- the classes
  let x₀ := u / r + 6 * T - k
  let y₀ := v / r + 4 * T
  have hx₀ : u / r + T ≤ x₀ := by dsimp only [x₀]; linarith
  have hx₀' : x₀ ≤ u / r + 2 * T := by dsimp only [x₀]; linarith
  let R := Icc ⌈x₀⌉₊ ⌊x₀ + T⌋₊ ×ˢ Icc ⌈y₀⌉₊ ⌊y₀ + T⌋₊
  have hRmem (p : ℕ × ℕ) (hp : p ∈ R) : x₀ ≤ p.1 ∧ (p.1 : ℝ) ≤ x₀ + T ∧ y₀ ≤ p.2 ∧
      (p.2 : ℝ) ≤ y₀ + T := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨h₁, h₁'⟩ := mem_Icc.mp h₁
    obtain ⟨h₂, h₂'⟩ := mem_Icc.mp h₂
    exact ⟨Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by linarith)).mp h₁', Nat.ceil_le.mp h₂,
      (Nat.le_floor_iff (by dsimp only [y₀]; linarith)).mp h₂'⟩
  have hRcard : T^2 / 4 ≤ (R.card : ℝ) := by
    have h₁ := interval_count (v := x₀) (S := T) (by linarith) hS
    have h₂ := interval_count (v := y₀) (S := T) (by dsimp only [y₀]; linarith) hS
    rw [card_product, Nat.cast_mul]
    calc
      _ = T / 2 * (T / 2) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by linarith) (Nat.cast_nonneg _)
  -- the one-sided bounds
  have inside (k' : ℕ) (hk' : (k' : ℝ) ≤ 5 * T) (hk'K : k' ≤ b.K) (x : ℕ)
      (h₁ : u / r + T ≤ x) (h₂ : (x : ℝ) ≤ u / r + 10 * T) :
      w₁ / T * (b.m.choose (b.K - k') : ℝ) ≤ hyperCount b.m (I i).card (b.K - k') x := by
    have hc : ((b.K - k' : ℕ) : ℝ) = b.K - k' := Nat.cast_sub hk'K
    have h := side_lower (P := Pi) hI (k := b.K - k') (r := r) (S := T) hS hκ hκ₁ hC hrκ hu.le huC
      (by rw [hc, cP]; exact (hmean u hu₀ (by linarith) k' (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])).1)
      (by
        rw [hc]
        have : 10 * T^2 ≤ G * T^2 := by
          refine mul_le_mul_of_nonneg_right ?_ hT2; dsimp only [G]; linarith
        linarith)
      (by rw [hc, cP]; linarith [Nat.cast_nonneg (α := ℝ) k']) (by rw [cP]; linarith) h₁ h₂
    rwa [card_powersetCard, cP] at h
  have outside (k' : ℕ) (hk' : (k' : ℝ) ≤ 5 * T) (y : ℕ)
      (h₁ : v / r + T ≤ y) (h₂ : (y : ℝ) ≤ v / r + 10 * T) :
      w₁ / T * (b.N.choose (b.g + k') : ℝ) ≤ hyperCount b.N (O i).card (b.g + k') y := by
    have hc : ((b.g + k' : ℕ) : ℝ) = b.g + k' := Nat.cast_add _ _
    have hk'g : (k' : ℝ) ≤ b.g := by
      have : 10 * T^2 ≤ G * T^2 := by
        refine mul_le_mul_of_nonneg_right ?_ hT2; dsimp only [G]; linarith
      linarith
    have h := side_lower (P := Piᶜ) hO (k := b.g + k') (r := r) (S := T) hS hκ hκ₁ hC hrκ hv.le hvC
      (by rw [hc, cQ]; exact (hmean v hv₀ (by linarith) k' (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])).2.1)
      (by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) k', Nat.cast_nonneg (α := ℝ) b.g])
      (by rw [hc, cQ]; linarith) (by rw [cQ]; linarith) h₁ h₂
    rwa [card_powersetCard, cQ] at h
  -- class masses at the two ranks
  have mass (k' : ℕ) (hk' : (k' : ℝ) ≤ 5 * T) (hk'K : k' ≤ b.K) (x y : ℕ)
      (h₁ : u / r + T ≤ x) (h₂ : (x : ℝ) ≤ u / r + 10 * T)
      (h₃ : v / r + T ≤ y) (h₄ : (y : ℝ) ≤ v / r + 10 * T) :
      (w₁ / T)^2 * (b.rank (-(k' : ℤ))).card ≤ (countClass b (I i) (O i) (-(k' : ℤ)) x y).card ∧
        (b.rank (-(k' : ℤ))).Nonempty := by
    have hd : (b.K - k') + (b.g + k') = a.d := by omega
    have hj : -(k' : ℤ) = ((b.K - k' : ℕ) : ℤ) - b.K := by omega
    have hKR : ((b.K - k' : ℕ) : ℝ) = b.K - k' := Nat.cast_sub hk'K
    have hTG : 5 * T ≤ G * T^2 / 40 := by
      have : 200 * T^2 ≤ G * T^2 := by
        refine mul_le_mul_of_nonneg_right ?_ hT2; dsimp only [G]; linarith
      linarith
    have hxk : x ≤ b.K - k' := by
      have : (x : ℝ) ≤ ((b.K - k' : ℕ) : ℝ) := by
        rw [hKR]
        have h₅ : u / r ≤ C * T^2 := by rw [div_le_iff₀ hr₀]; linarith
        have h₆ : 200 * (C * T^2) ≤ G * T^2 := by dsimp only [G]; nlinarith
        linarith
      exact_mod_cast this
    have hyl : y ≤ b.g + k' := by
      have : (y : ℝ) ≤ ((b.g + k' : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        have h₅ : v / r ≤ C * T^2 := by rw [div_le_iff₀ hr₀]; linarith
        have h₆ : 200 * (C * T^2) ≤ G * T^2 := by dsimp only [G]; nlinarith
        linarith [Nat.cast_nonneg (α := ℝ) k']
      exact_mod_cast this
    rw [hj, card_countClass hm hI hO hd hxk hyl, rank_card b hm _ _ hd]
    have i₁ := inside k' hk' hk'K x h₁ h₂
    have i₂ := outside k' hk' y h₃ h₄
    constructor
    · push_cast
      calc
        _ = (w₁ / T * (b.m.choose (b.K - k') : ℝ)) * (w₁ / T * (b.N.choose (b.g + k') : ℝ)) := by
          ring
        _ ≤ _ := mul_le_mul i₁ i₂ (by positivity) (Nat.cast_nonneg _)
    · rw [← card_pos, rank_card b hm _ _ hd]
      refine Nat.mul_pos (Nat.choose_pos ?_) (Nat.choose_pos ?_)
      · exact_mod_cast (show ((b.K - k' : ℕ) : ℝ) ≤ b.m by
          rw [hKR]; linarith [Nat.cast_nonneg (α := ℝ) k', Nat.cast_nonneg (α := ℝ) b.K])
      · have hk'g : (k' : ℝ) ≤ b.g := by linarith
        exact_mod_cast (show ((b.g + k' : ℕ) : ℝ) ≤ b.N by
          rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) b.g])
  have zero_eq : -((0 : ℕ) : ℤ) = 0 := by simp
  have hinter (X : Row a.n) (p : ℕ × ℕ) (hp : p ∈ R) (e f : ℕ)
      (h₁ : (X ∩ I i).card = p.1 + e) (h₂ : (X ∩ O i).card = p.2 + f) :
      slabScore (I i) (O i) (s.params i).r X = (p.1 : ℝ) + e - p.2 - f - u / r + v / r := by
    unfold slabScore
    rw [h₁, h₂]; push_cast
    change (p.1 : ℝ) + e - (p.2 + f) - (u - v) / r = _
    ring
  have hfinal := slab_contradiction (b := b) (D := s.family i) (hs.1 i).2.2.2.2.1 hI hO (k := k) R
    (w := (w₁ / T)^2)
    (by
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      constructor
      · have e : (p.1 : ℝ) + k ≤ ((I i).card : ℝ) := by rw [← hud]; linarith
        exact_mod_cast e
      · have e : (p.2 : ℝ) + k ≤ ((O i).card : ℝ) := by
          rw [← hvd]; dsimp only [y₀] at h₄; linarith
        exact_mod_cast e)
    (by
      obtain ⟨p, hp⟩ : R.Nonempty := card_pos.mp (by
        exact_mod_cast (show (0 : ℝ) < R.card from lt_of_lt_of_le (by positivity) hRcard))
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      have := (mass 0 (by simp; linarith) (Nat.zero_le _) p.1 p.2 (by linarith) (by linarith)
        (by dsimp only [y₀] at h₃; linarith) (by dsimp only [y₀] at h₄; linarith)).2
      rwa [zero_eq] at this)
    (by
      obtain ⟨p, hp⟩ : R.Nonempty := card_pos.mp (by
        exact_mod_cast (show (0 : ℝ) < R.card from lt_of_lt_of_le (by positivity) hRcard))
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      exact (mass k hk₂ hkKn p.1 p.2 (by linarith) (by linarith)
        (by dsimp only [y₀] at h₃; linarith) (by dsimp only [y₀] at h₄; linarith)).2)
    (by
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      have := (mass 0 (by simp; linarith) (Nat.zero_le _) (p.1 + k) p.2 (by push_cast; linarith)
        (by push_cast; dsimp only [x₀] at h₂; linarith) (by dsimp only [y₀] at h₃; linarith)
        (by dsimp only [y₀] at h₄; linarith)).1
      rwa [zero_eq] at this)
    (by
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      exact (mass k hk₂ hkKn p.1 (p.2 + k) (by linarith) (by linarith)
        (by push_cast; dsimp only [y₀] at h₃; linarith)
        (by push_cast; dsimp only [y₀] at h₄; linarith)).1)
    (fun X => X ∉ s.family i ∧ ((0 : ℤ) : ℝ) + ζ * S i ≤ slabScore (I i) (O i) (s.params i).r X)
    (fun X => X ∈ s.family i ∧ slabScore (I i) (O i) (s.params i).r X ≤
      ((-(k : ℤ) : ℤ) : ℝ) - ζ * S i)
    (by
      intro p hp X hX hXD
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      obtain ⟨_, _, h₅, h₆⟩ := mem_countClass.mp hX
      refine ⟨hXD, ?_⟩
      rw [hinter X p hp k 0 h₅ (by rw [h₆, add_zero])]
      have hz : ζ * T ≤ T := mul_le_of_le_one_left hT₀.le (min_le_left _ _)
      change ((0 : ℤ) : ℝ) + ζ * T ≤ _
      dsimp only [x₀, y₀] at h₁ h₄
      push_cast; linarith)
    (by
      intro p hp X hX hXD
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRmem p hp
      obtain ⟨_, _, h₅, h₆⟩ := mem_countClass.mp hX
      refine ⟨hXD, ?_⟩
      rw [hinter X p hp 0 k (by rw [h₅, add_zero]) h₆]
      have hz : ζ * T ≤ T := mul_le_of_le_one_left hT₀.le (min_le_left _ _)
      change _ ≤ ((-(k : ℤ) : ℤ) : ℝ) - ζ * T
      dsimp only [x₀, y₀] at h₂ h₃
      push_cast; linarith)
  have q₀ := hacc 0 (by simp; linarith)
  have q₁ := hrej (-(k : ℤ)) (by
    push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact hk₂)
  have hsum := hfinal.trans (add_le_add q₀ q₁)
  have hlow : w₁^2 / 4 ≤ (R.card : ℝ) * (w₁ / T)^2 := by
    calc
      _ = T^2 / 4 * (w₁ / T)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (sq_nonneg _)
  have : ζ ≤ w₁^2 / 16 := min_le_right _ _
  have : 0 < w₁^2 := by positivity
  linarith

end WindowShort
