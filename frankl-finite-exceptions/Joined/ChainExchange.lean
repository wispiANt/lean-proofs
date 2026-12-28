module

public import Joined.ChainGeometry
public import Joined.ExchangeProjection
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

private def swapOrder {n : ℕ} (x y : Fin n) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun e := e.trans (Equiv.swap x y)
  invFun e := e.trans (Equiv.swap x y)
  left_inv e := by ext z; simp
  right_inv e := by ext z; simp

private def swapInside {a : Parameters} {b : Split a} (x y : Fin b.m) :
    Equiv.Perm (ChainOrders b) :=
  Equiv.prodCongr (swapOrder x y) (Equiv.refl _)

private def swapOutside {a : Parameters} {b : Split a} (x y : Fin b.N) :
    Equiv.Perm (ChainOrders b) :=
  Equiv.prodCongr (Equiv.refl _) (swapOrder x y)

private theorem swapInside_involutive {a : Parameters} {b : Split a} (x y : Fin b.m) :
    Function.Involutive (swapInside (b := b) x y) := by
  intro o
  apply Prod.ext
  · exact (swapOrder x y).left_inv o.1
  · rfl

private theorem swapOutside_involutive {a : Parameters} {b : Split a} (x y : Fin b.N) :
    Function.Involutive (swapOutside (b := b) x y) := by
  intro o
  apply Prod.ext
  · rfl
  · exact (swapOrder x y).left_inv o.2

private theorem mem_chainInside {a : Parameters} {b : Split a} (o : ChainOrders b) (j : ℤ)
    (x : Fin a.n) (h : x.val < b.m) :
    x ∈ (chainOfOrders o).row j ↔ ((o.1.symm ⟨x.val, h⟩).val : ℤ) < b.K + j := by
  simp [Chain.row, chainOfOrders, h]

private theorem mem_chainOutside {a : Parameters} {b : Split a} (o : ChainOrders b) (j : ℤ)
    (x : Fin a.n) (h : b.m ≤ x.val) (hn : b.m ≤ a.n) :
    x ∈ (chainOfOrders o).row j ↔
      ((o.2.symm ⟨x.val - b.m, by
        have hx := x.isLt
        change x.val - b.m < a.n - b.m
        omega⟩).val : ℤ) < b.g - j := by
  have ht : x.val - b.m < b.N := by
    have hx := x.isLt
    change x.val - b.m < a.n - b.m
    omega
  simp [Chain.row, chainOfOrders, not_lt.mpr h, ht]

private theorem swapInside_row {a : Parameters} {b : Split a} (o : ChainOrders b) (j : ℤ)
    (x y : Fin a.n) (hx : x.val < b.m) (hy : y.val < b.m) :
    (chainOfOrders (swapInside ⟨x.val,hx⟩ ⟨y.val,hy⟩ o)).row j =
      ((chainOfOrders o).row j).map (Equiv.swap x y).toEmbedding := by
  classical
  ext z
  rw [mem_map_equiv]
  change z ∈ (chainOfOrders (swapInside ⟨x.val,hx⟩ ⟨y.val,hy⟩ o)).row j ↔
    Equiv.swap x y z ∈ (chainOfOrders o).row j
  by_cases hzx : z = x
  · subst z
    rw [Equiv.swap_apply_left, mem_chainInside _ _ _ hx, mem_chainInside _ _ _ hy]
    change ((o.1.symm (Equiv.swap (⟨x.val,hx⟩ : Fin b.m) ⟨y.val,hy⟩ ⟨x.val,hx⟩)).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_left]
  by_cases hzy : z = y
  · subst z
    rw [Equiv.swap_apply_right, mem_chainInside _ _ _ hy, mem_chainInside _ _ _ hx]
    change ((o.1.symm (Equiv.swap (⟨x.val,hx⟩ : Fin b.m) ⟨y.val,hy⟩ ⟨y.val,hy⟩)).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  by_cases hz : z.val < b.m
  · rw [mem_chainInside _ _ _ hz, mem_chainInside _ _ _ hz]
    have h₁ : (⟨z.val,hz⟩ : Fin b.m) ≠ ⟨x.val,hx⟩ :=
      fun h => hzx (Fin.ext (congrArg (Fin.val : Fin b.m → ℕ) h))
    have h₂ : (⟨z.val,hz⟩ : Fin b.m) ≠ ⟨y.val,hy⟩ :=
      fun h => hzy (Fin.ext (congrArg (Fin.val : Fin b.m → ℕ) h))
    change ((o.1.symm (Equiv.swap (⟨x.val,hx⟩ : Fin b.m) ⟨y.val,hy⟩ ⟨z.val,hz⟩)).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · simp [Chain.row, chainOfOrders, hz, swapInside]

private theorem swapOutside_row {a : Parameters} {b : Split a} (o : ChainOrders b) (j : ℤ)
    (x y : Fin a.n) (hx : b.m ≤ x.val) (hy : b.m ≤ y.val) (hn : b.m ≤ a.n) :
    let x' : Fin b.N := ⟨x.val-b.m, by
      have h := x.isLt
      change x.val - b.m < a.n - b.m
      omega⟩
    let y' : Fin b.N := ⟨y.val-b.m, by
      have h := y.isLt
      change y.val - b.m < a.n - b.m
      omega⟩
    (chainOfOrders (swapOutside x' y' o)).row j =
      ((chainOfOrders o).row j).map (Equiv.swap x y).toEmbedding := by
  intro x' y'
  classical
  ext z
  rw [mem_map_equiv]
  change z ∈ (chainOfOrders (swapOutside x' y' o)).row j ↔
    Equiv.swap x y z ∈ (chainOfOrders o).row j
  by_cases hzx : z = x
  · subst z
    rw [Equiv.swap_apply_left, mem_chainOutside _ _ _ hx hn, mem_chainOutside _ _ _ hy hn]
    change ((o.2.symm (Equiv.swap x' y' x')).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_left]
  by_cases hzy : z = y
  · subst z
    rw [Equiv.swap_apply_right, mem_chainOutside _ _ _ hy hn, mem_chainOutside _ _ _ hx hn]
    change ((o.2.symm (Equiv.swap x' y' y')).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  by_cases hz : z.val < b.m
  · simp [Chain.row, chainOfOrders, hz, swapOutside]
  · have hz' := Nat.le_of_not_gt hz
    rw [mem_chainOutside _ _ _ hz' hn, mem_chainOutside _ _ _ hz' hn]
    let z' : Fin b.N := ⟨z.val-b.m, by
      have h := z.isLt
      change z.val - b.m < a.n - b.m
      omega⟩
    have h₁ : z' ≠ x' := by
      intro h
      have hv : z.val - b.m = x.val - b.m := congrArg Fin.val h
      exact hzx (Fin.ext (by omega))
    have h₂ : z' ≠ y' := by
      intro h
      have hv : z.val - b.m = y.val - b.m := congrArg Fin.val h
      exact hzy (Fin.ext (by omega))
    change ((o.2.symm (Equiv.swap x' y' z')).val : ℤ) < _ ↔ _
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem swap_eq_rightShift {n : ℕ} (X : Row n) {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) (hne : x ≠ y) :
    X.map (Equiv.swap x y).toEmbedding = rightShift X x y := by
  ext z
  rw [mem_map_equiv]
  by_cases hzx : z = x
  · subst z
    simp [rightShift, hy, hne]
  by_cases hzy : z = y
  · subst z
    simp [rightShift, hx]
  simp [rightShift, hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem swap_eq_self_of_same {n : ℕ} (X : Row n) {x y : Fin n}
    (h : x ∈ X ↔ y ∈ X) :
    X.map (Equiv.swap x y).toEmbedding = X := by
  ext z
  rw [mem_map_equiv]
  by_cases hzx : z = x
  · subst z
    simpa using h.symm
  by_cases hzy : z = y
  · subst z
    simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem meanCutoff_mono_of_orientation {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (x y : Fin a.n) (hxy : x < y) (o o' : ChainOrders b)
    (hswap : ∀ j, (chainOfOrders o').row j =
      ((chainOfOrders o).row j).map (Equiv.swap x y).toEmbedding)
    (hstep : ∀ j, x ∈ (chainOfOrders o).row j → y ∈ (chainOfOrders o).row j) :
    meanCutoff M f (chainOfOrders o') ≤ meanCutoff M f (chainOfOrders o) := by
  unfold meanCutoff
  apply add_le_add_right
  apply sum_le_sum
  intro i hi
  let j : ℤ := (i : ℤ) + 1 - M
  have hi' := mem_range.mp hi
  have hsize : (chainOfOrders o').row j ∈ slice a.n a.d := by
    obtain ⟨hm,hK,h₁,h₂,h₃,h₄,-⟩ := hf
    apply chain_row_mem_slice _ hm hK j <;> dsimp [j] <;> omega
  change f j ((chainOfOrders o').row j) ≤ f j ((chainOfOrders o).row j)
  let X := (chainOfOrders o).row j
  let Y := (chainOfOrders o').row j
  change f j Y ≤ f j X
  have he : Y = X.map (Equiv.swap x y).toEmbedding := hswap j
  have hxe : x ∈ Y ↔ y ∈ X := by rw [he, mem_map_equiv]; simp
  have hye : y ∈ Y ↔ x ∈ X := by rw [he, mem_map_equiv]; simp
  by_cases hx : x ∈ X
  · have hy := hstep j hx
    have hEq := swap_eq_self_of_same X (show x ∈ X ↔ y ∈ X from iff_of_true hx hy)
    rw [he, hEq]
  by_cases hy : y ∈ X
  · have hx' := hxe.mpr hy
    have hy' := fun h => hx (hye.mp h)
    have hb : Y.map (Equiv.swap x y).toEmbedding = X := by
      rw [he]
      ext z
      simp [mem_map_equiv]
    rw [swap_eq_rightShift Y hx' hy' hxy.ne] at hb
    rw [← hb]
    exact (hf.2.2.2.2.2.2.2.2.1 j).2 Y hsize x hx' y hy' hxy
  · have hEq := swap_eq_self_of_same X (show x ∈ X ↔ y ∈ X from iff_of_false hx hy)
    rw [he, hEq]

/-- A permutation can place two distinct labels at any two distinct
positions. The second transposition fixes the already assigned label. -/
private theorem order_two_positions {n : ℕ} {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ e : Equiv.Perm (Fin n), e.symm y = a ∧ e.symm x = b := by
  let p := Equiv.swap a y
  have hpy : p a = y := Equiv.swap_apply_left a y
  let q := Equiv.swap (p b) x
  have hq : q y = y := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hab (p.injective (hpy.trans h))
    · exact hxy.symm
  refine ⟨p.trans q, ?_, ?_⟩
  · apply (p.trans q).injective
    simpa only [Equiv.apply_symm_apply, Equiv.trans_apply, hpy, hq]
  · apply (p.trans q).injective
    simp [q]

private def coeffBit {n : ℕ} (x y z : Fin n) : ℝ :=
  (if z = y then 1 else 0) - (if z = x then 1 else 0)

private def rowBit {n : ℕ} (X : Row n) (x y : Fin n) : ℤ :=
  (if y ∈ X then 1 else 0) - (if x ∈ X then 1 else 0)

private theorem score_coeffBit {n : ℕ} (X : Row n) (x y : Fin n) :
    score (coeffBit x y) X = (rowBit X x y : ℝ) := by
  simp [score, coeffBit, rowBit, sum_sub_distrib, sum_ite_eq', eq_comm]

private theorem fixed_exchange_coefficient_order {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (μ : ℝ) (c : Fin a.n → ℝ) (hp : CutoffProjection b M f μ c)
    (x y : Fin a.n) (hxy : x < y) (hpart : x.val < b.m ↔ y.val < b.m)
    (σ : Equiv.Perm (ChainOrders b)) (hσ : Function.Involutive σ)
    (hrow : ∀ o j, (chainOfOrders (σ o)).row j =
      ((chainOfOrders o).row j).map (Equiv.swap x y).toEmbedding)
    (h₀ : ∃ o : ChainOrders b, y ∈ (chainOfOrders o).row 0 ∧ x ∉ (chainOfOrders o).row 0)
    (hstep : ∀ (o : ChainOrders b), y ∈ (chainOfOrders o).row 0 → x ∉ (chainOfOrders o).row 0 →
      ∀ j, x ∈ (chainOfOrders o).row j → y ∈ (chainOfOrders o).row j) :
    c x ≤ c y := by
  let bit (o : ChainOrders b) := rowBit ((chainOfOrders o).row 0) x y
  have hcent : CenteredOnParts b (coeffBit x y) := by
    unfold CenteredOnParts
    simp only [coeffBit, sum_sub_distrib, sum_ite_eq', eq_comm]
    have he : x ∈ initialSegment a.n b.m ↔ y ∈ initialSegment a.n b.m := by
      simpa only [mem_initialSegment] using hpart
    by_cases hx : x ∈ initialSegment a.n b.m
    · simp [hx, he.mp hx]
    · have hy : y ∉ initialSegment a.n b.m := fun hy => hx (he.mpr hy)
      simp [hx, hy]
  have horth := hp.2.2 (coeffBit x y) hcent
  simp only [score_coeffBit, expectation] at horth
  have hsum : (∑ o, (meanCutoff M f (chainOfOrders o) - μ -
      score c ((chainOfOrders o).row 0)) * (bit o : ℝ)) = 0 :=
    (div_eq_zero_iff.mp horth).resolve_right (by
      simp only [card_univ, Nat.cast_ne_zero]
      exact Fintype.card_ne_zero)
  have hb (o : ChainOrders b) : bit o = -1 ∨ bit o = 0 ∨ bit o = 1 := by
    unfold bit rowBit
    split_ifs <;> norm_num
  have hb₁ (o : ChainOrders b) : bit o = 1 ↔
      y ∈ (chainOfOrders o).row 0 ∧ x ∉ (chainOfOrders o).row 0 := by
    unfold bit rowBit
    split_ifs <;> simp_all
  have hneg (o : ChainOrders b) : bit (σ o) = -bit o := by
    simp only [bit, rowBit, hrow, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  have hmono (o : ChainOrders b) (ho : bit o = 1) :
      meanCutoff M f (chainOfOrders (σ o)) ≤ meanCutoff M f (chainOfOrders o) :=
    meanCutoff_mono_of_orientation M L f hf x y hxy o (σ o) (hrow o)
      (hstep o ((hb₁ o).mp ho).1 ((hb₁ o).mp ho).2)
  have hlinear (o : ChainOrders b) (ho : bit o = 1) :
      score c ((chainOfOrders o).row 0) - score c ((chainOfOrders (σ o)).row 0) = c y - c x := by
    obtain ⟨hy,hx⟩ := (hb₁ o).mp ho
    let X := (chainOfOrders o).row 0
    have hr : (chainOfOrders (σ o)).row 0 = rightShift X y x := by
      rw [hrow, Equiv.swap_comm]
      exact swap_eq_rightShift X hy hx hxy.ne.symm
    rw [hr]
    change (∑ z ∈ X, c z) - (∑ z ∈ insert x (X.erase y), c z) = c y - c x
    rw [sum_insert (fun h => hx (mem_erase.mp h).2), ← sum_erase_add _ _ hy]
    ring
  obtain ⟨o,ho⟩ := h₀
  exact sub_nonneg.mp (coefficient_order_from_exchange σ hσ bit hb hneg
    (fun o => meanCutoff M f (chainOfOrders o)) (fun o => score c ((chainOfOrders o).row 0))
    (c y - c x) μ hsum ⟨o,(hb₁ o).mpr ho⟩ hmono hlinear)

/-- Section 24.1, monotonicity on both parts for the exact orthogonal
cutoff projection. The exchange is performed on the chain orders. -/
theorem cutoff_coefficients_monotone {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (hk₀ : 0 < b.K) (hk₁ : b.K < b.m) (hg₀ : 0 < b.g) (hg₁ : b.g < b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hp : CutoffProjection b M f μ c) :
    ∀ x y, x ≤ y → (x.val < b.m ↔ y.val < b.m) → c x ≤ c y := by
  intro x y hxy hpart
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  have hm := hf.1
  by_cases hx : x.val < b.m
  · have hy := hpart.mp hx
    let x' : Fin b.m := ⟨x.val,hx⟩
    let y' : Fin b.m := ⟨y.val,hy⟩
    have hxy' : x' ≠ y' := fun h => hxy.ne (Fin.ext (congrArg (Fin.val : Fin b.m → ℕ) h))
    refine fixed_exchange_coefficient_order M L f hf μ c hp x y hxy hpart
      (swapInside x' y') (swapInside_involutive x' y') (fun o j => swapInside_row o j x y hx hy) ?_ ?_
    · let a' : Fin b.m := ⟨0, hk₀.trans hk₁⟩
      let b' : Fin b.m := ⟨b.K, hk₁⟩
      have hne : a' ≠ b' := fun h => hk₀.ne' (congrArg Fin.val h).symm
      obtain ⟨e,ha,hb⟩ := order_two_positions (x := x') (y := y') hne hxy'
      let o : ChainOrders b := (e,Equiv.refl _)
      refine ⟨o, ?_, ?_⟩
      · rw [mem_chainInside _ _ _ hy]
        change ((e.symm y').val : ℤ) < (b.K : ℤ) + 0
        rw [ha]
        exact_mod_cast (show 0 < b.K + 0 by simpa using hk₀)
      · rw [mem_chainInside _ _ _ hx]
        change ¬ ((e.symm x').val : ℤ) < (b.K : ℤ) + 0
        rw [hb]
        simp [b']
    · intro o hy₀ hx₀ j hxj
      rw [mem_chainInside _ _ _ hy] at hy₀ ⊢
      rw [mem_chainInside _ _ _ hx] at hx₀ hxj
      omega
  · have hx₀ := Nat.le_of_not_gt hx
    have hy₀ := Nat.le_of_not_gt (fun h => hx (hpart.mpr h))
    let x' : Fin b.N := ⟨x.val-b.m, by
      have h := x.isLt
      change x.val - b.m < a.n - b.m
      omega⟩
    let y' : Fin b.N := ⟨y.val-b.m, by
      have h := y.isLt
      change y.val - b.m < a.n - b.m
      omega⟩
    have hxy' : x' ≠ y' := by
      intro h
      have hval : x.val - b.m = y.val - b.m := congrArg Fin.val h
      exact hxy.ne (Fin.ext (by omega))
    refine fixed_exchange_coefficient_order M L f hf μ c hp x y hxy hpart
      (swapOutside x' y') (swapOutside_involutive x' y')
      (fun o j => swapOutside_row o j x y hx₀ hy₀ hm) ?_ ?_
    · let a' : Fin b.N := ⟨0, hg₀.trans hg₁⟩
      let b' : Fin b.N := ⟨b.g, hg₁⟩
      have hne : a' ≠ b' := fun h => hg₀.ne' (congrArg Fin.val h).symm
      obtain ⟨e,ha,hb⟩ := order_two_positions (x := x') (y := y') hne hxy'
      let o : ChainOrders b := (Equiv.refl _,e)
      refine ⟨o, ?_, ?_⟩
      · rw [mem_chainOutside _ _ _ hy₀ hm]
        change ((e.symm y').val : ℤ) < (b.g : ℤ) - 0
        rw [ha, sub_zero]
        exact_mod_cast hg₀
      · rw [mem_chainOutside _ _ _ hx₀ hm]
        change ¬ ((e.symm x').val : ℤ) < (b.g : ℤ) - 0
        rw [hb]
        simp [b']
    · intro o hyz hxz j hxj
      rw [mem_chainOutside _ _ _ hy₀ hm] at hyz ⊢
      rw [mem_chainOutside _ _ _ hx₀ hm] at hxz hxj
      omega

end WindowRanks
