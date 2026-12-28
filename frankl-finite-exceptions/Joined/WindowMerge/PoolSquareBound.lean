module

public import Joined.WindowMerge.PoolConditional
public import Joined.WindowMerge.PoolHoeffding
public import Joined.WindowMerge.PoolSecondMoment
public import Joined.WindowMerge.PoolUniform

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def leftPosition : Fin K ↪ PoolPositions K I O :=
  ⟨fun j => Sum.inl (Sum.inl j), Sum.inl_injective.comp Sum.inl_injective⟩

def rightPosition : Fin K ↪ PoolPositions K I O :=
  ⟨fun j => Sum.inr (Sum.inl j), Sum.inr_injective.comp Sum.inl_injective⟩

private def markedPositions (s : Finset ℕ) : Finset (PoolPositions K I O) :=
  (slotSet K s).map leftPosition ∪ (slotSet K s).map rightPosition

omit [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] in
private theorem markedPositions_disjoint (s : Finset ℕ) :
    Disjoint ((slotSet K s).map (leftPosition (I := I) (O := O)))
      ((slotSet K s).map (rightPosition (I := I) (O := O))) := by
  apply Finset.disjoint_left.mpr
  intro z hz hZ
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp hZ
  exact Sum.inr_ne_inl he

omit [Fintype I] [Fintype O] in
private theorem markedPositions_card (s : Finset ℕ) (hs : s ⊆ Finset.range K) :
    (markedPositions (K := K) (I := I) (O := O) s).card = 2*s.card := by
  have hc : (slotSet K s).card = s.card := by
    rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), slotSet_map hs]
  rw [markedPositions, Finset.card_union_of_disjoint (markedPositions_disjoint s),
    Finset.card_map, Finset.card_map, hc, two_mul]

/-- The orientation second moment is bounded by the exponential moment of
the uniformly selected marked labels, with the reference ordering averaged out. -/
theorem pool_density_second_moment {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)] (v : Fin M → ℝ) (c : ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range K) (hv : ∀ i, 2*c^2*(v i)^2 ≤ 1) :
    poolExpect (K := K) (I := I) (O := O) (fun _ : Finset (Fin M) => 1)
      (fun p => (∏ j ∈ s, (1 + c * poolSlot v j p))^2) ≤
        Real.exp (8 * s.card * c^2 * ((∑ i, (v i)^2) / M)) := by
  rw [pool_density_square_mean _ _ _ hs]
  let P := PoolPositions K I O ≃ Fin M
  let F (U : Finset (Fin M)) := Real.exp (∑ i ∈ U, 2*c^2*(v i)^2)
  let T : Finset (PoolPositions K I O) := markedPositions s
  have hcard : T.card = 2*s.card := markedPositions_card s hs
  have hsum (p : P) : F (T.image p) =
      Real.exp (2*c^2 * (∑ i ∈ slotSet K s,
        ((v (p (Sum.inl (Sum.inl i))))^2 + (v (p (Sum.inr (Sum.inl i))))^2))) := by
    unfold F T
    rw [Finset.sum_image (fun _ _ _ _ he => p.injective he), Finset.mul_sum,
      markedPositions, Finset.sum_union (markedPositions_disjoint s),
      Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [leftPosition, rightPosition, Function.Embedding.coeFn_mk]
    ring
  have hD :
      (∑ p : P, (∏ j ∈ s, (1 + (c * poolSlot v j p)^2))) / (Fintype.card P : ℝ) ≤
        (∑ p : P, F (T.image p)) / (Fintype.card P : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [hsum]
    exact pool_square_product_exp v c s hs p
  let e : PoolPositions K I O ≃ Fin M := Classical.choice inferInstance
  have hK : 2*s.card ≤ M := by
    rw [← hcard, ← Fintype.card_fin M, ← Fintype.card_congr e]
    exact Finset.card_le_univ T
  have h := ordered_image_uniform T F
  rw [hcard] at h
  change (∑ p : P, F (T.image p)) / (Fintype.card P : ℝ) =
    Window.expectation (Window.slice M (2*s.card)) F at h
  rw [h] at hD
  have hW := pool_sample_exp_bound M (2*s.card) hM hK (fun i => 2*c^2*(v i)^2)
    (fun i => ⟨by positivity, hv i⟩)
  change (∑ p : P, (1 : ℝ) * ∏ j ∈ s, (1 + (c * poolSlot v j p)^2)) /
    (Fintype.card P : ℝ) ≤ _
  simp only [one_mul]
  apply hD.trans (hW.trans_eq ?_)
  congr 1
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring

/-- The distribution on the retained counts, with the discarded mass added at zero. -/
def resetCountMass (l : ℝ) (n : Fin (⌊l+l⌋₊+1)) : ℝ :=
  if n.val = 0 then 1 - ∑ j : Fin (⌊l+l⌋₊+1), if j.val = 0 then 0 else poissonMass l j.val
  else poissonMass l n.val

theorem reset_count_mass_sum (l : ℝ) : (∑ n, resetCountMass l n) = 1 := by
  let zeroCount : Fin (⌊l+l⌋₊+1) := ⟨0, Nat.zero_lt_succ _⟩
  let pos (n : Fin (⌊l+l⌋₊+1)) := if n.val = 0 then (0 : ℝ) else poissonMass l n.val
  have hp (n : Fin (⌊l+l⌋₊+1)) :
      resetCountMass l n = (if n = zeroCount then 1 - ∑ j, pos j else 0) + pos n := by
    by_cases hn : n.val = 0
    · have h : n = zeroCount := Fin.ext hn
      simp [resetCountMass, pos, h, zeroCount]
    · have h : n ≠ zeroCount := fun he => hn (congrArg Fin.val he)
      simp only [resetCountMass, pos, hn, h, ite_false, zero_add]
  simp_rw [hp, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single zeroCount]
  · simp
  · intro n _ hn
    simp [hn]
  · simp

theorem reset_count_mass_nonneg (l : ℝ) (hl : 0 ≤ l) (n : Fin (⌊l+l⌋₊+1)) :
    0 ≤ resetCountMass l n := by
  have hm (j : ℕ) : 0 ≤ poissonMass l j := by unfold poissonMass; positivity
  have hfull : (∑ j : Fin (⌊l+l⌋₊+1), poissonMass l j.val) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hp := poisson_surviving_mass l hl 0
    have ht := (poisson_shifted_tail l hl 0).1
    simp only [two_mul, Nat.sub_zero, Nat.cast_zero, add_zero] at hp ht
    linarith
  unfold resetCountMass
  split
  · apply sub_nonneg.mpr
    apply le_trans (Finset.sum_le_sum _) hfull
    intro j _
    split <;> first | exact hm _ | exact le_rfl
  · exact hm _

/-- On extending the reference law by the reset Poisson marks, condition on
the selected set. The second moment of its density is bounded uniformly in
the count by the marked-score exponential bound. -/
theorem poisson_pool_density_L2 {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (c l : ℝ) (hl : 0 ≤ l) (hK : ⌊l+l⌋₊ ≤ K)
    (hv : ∀ i, 2*c^2*(v i)^2 ≤ 1) :
    let P := PoolPositions K I O ≃ Fin M
    let D := Fin (⌊l+l⌋₊+1) × P
    let w (z : D) := resetCountMass l z.1 / (Fintype.card P : ℝ)
    let f (z : D) := ∏ j ∈ Finset.range z.1.val, (1 + c * poolSlot v j z.2)
    let mass (U : Finset (Fin M)) := ∑ z, if referencePool z.2 = U then w z else 0
    let num (U : Finset (Fin M)) := ∑ z, if referencePool z.2 = U then w z * f z else 0
    (∑ U, mass U * (num U / mass U)^2) ≤
      Real.exp (16*l*c^2 * ((∑ i, (v i)^2) / M)) := by
  dsimp only
  let P := PoolPositions K I O ≃ Fin M
  let C := Fin (⌊l+l⌋₊+1)
  let f (z : C × P) := ∏ j ∈ Finset.range z.1.val, (1 + c * poolSlot v j z.2)
  let w (z : C × P) := resetCountMass l z.1 / (Fintype.card P : ℝ)
  have hw (z : C × P) : 0 ≤ w z := div_nonneg (reset_count_mass_nonneg l hl _) (Nat.cast_nonneg _)
  refine (conditional_density_square (fun z : C × P => referencePool z.2) w f hw).trans ?_
  rw [Fintype.sum_prod_type]
  let bound := Real.exp (16*l*c^2 * ((∑ i, (v i)^2) / M))
  have hterm (n : C) :
      (∑ p : P, w (n,p) * (f (n,p))^2) ≤ resetCountMass l n * bound := by
    have hn : n.val ≤ ⌊l+l⌋₊ := Nat.le_of_lt_succ n.isLt
    have hslots : Finset.range n.val ⊆ Finset.range K := Finset.range_subset_range.mpr (hn.trans hK)
    have hexp := pool_density_second_moment (K := K) (I := I) (O := O) hM v c _ hslots hv
    rw [Finset.card_range] at hexp
    have hval : (n.val : ℝ) ≤ 2*l := by simpa [two_mul] using (Nat.le_floor_iff (show 0 ≤ l+l by positivity)).1 hn
    have hb : Real.exp (8*(n.val : ℝ)*c^2 * ((∑ i, (v i)^2) / M)) ≤ bound := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hval]) (sq_nonneg c)) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hexp.trans hb) (reset_count_mass_nonneg l hl n)
    change resetCountMass l n *
      ((∑ p : P, (1 : ℝ) * (f (n,p))^2) / (Fintype.card P : ℝ)) ≤ _ at h1
    simp only [one_mul] at h1
    simp only [w, ← Finset.mul_sum]
    convert h1 using 1
    ring
  calc
    _ ≤ ∑ n : C, resetCountMass l n * bound := Finset.sum_le_sum (fun n _ => hterm n)
    _ = bound := by rw [← Finset.sum_mul, reset_count_mass_sum, one_mul]


/-- Testing the reset count law is exactly testing the truncated Poisson law
with its excess mass assigned to the zero-count outcome. -/
theorem reset_count_expectation (l : ℝ) (g : ℕ → ℝ) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n * g n.val) =
      g 0 + ∑ n ∈ Finset.range (⌊l+l⌋₊+1), poissonMass l n * (g n-g 0) := by
  let C := Fin (⌊l+l⌋₊+1)
  let z : C := ⟨0, Nat.zero_lt_succ _⟩
  let p (n : C) := if n.val = 0 then (0 : ℝ) else poissonMass l n.val
  let S := ∑ n, p n
  have h (n : C) : resetCountMass l n = (if n = z then 1-S else 0) + p n := by
    by_cases hn : n.val = 0
    · have he : n = z := Fin.ext hn
      rw [resetCountMass, if_pos hn, if_pos he]
      change 1-S = 1-S + p n
      simp only [p, hn, ite_true, add_zero]
    · have he : n ≠ z := fun h' => hn (congrArg Fin.val h')
      simp only [resetCountMass, p, hn, he, ite_false, zero_add]
  have hz : (∑ n : C, (if n = z then 1-S else 0) * g n.val) = (1-S)*g 0 := by
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro n _ hn
      simp [hn]
    · simp
  have hpos (n : C) : poissonMass l n.val * (g n.val-g 0) = p n * (g n.val-g 0) := by
    by_cases hn : n.val = 0 <;> simp only [p, hn, ite_true, ite_false, sub_self, mul_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [h, add_mul, Finset.sum_add_distrib, hpos]
  rw [hz]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (1-S)*g 0 + (∑ n : C, p n * g n.val) =
    g 0 + ((∑ n : C, p n * g n.val) - S*g 0)
  ring

/-- The finite density experiment in the L² bound is the same tilted pool
law used for normalization, drift, and total variation comparison. -/
theorem poisson_pool_joint_expectation {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (l t : ℝ) (f : Finset α → ℝ) :
    let P := PoolPositions K I O ≃ α
    let D := Fin (⌊l+l⌋₊+1) × P
    (∑ z : D, (resetCountMass l z.1 / (Fintype.card P : ℝ)) *
      (f (referencePool z.2) * ∏ j ∈ Finset.range z.1.val, (1 + t/l * poolSlot v j z.2))) =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  dsimp only
  let P := PoolPositions K I O ≃ α
  let E := poolExpect (K := K) (I := I) (O := O) f
  let g (n : ℕ) := E (∏ j ∈ Finset.range n, (1 + (t/l) • poolSlot v j))
  rw [Fintype.sum_prod_type]
  have h (n : Fin (⌊l+l⌋₊+1)) :
      (∑ p : P, (resetCountMass l n / (Fintype.card P : ℝ)) *
        (f (referencePool p) * ∏ j ∈ Finset.range n.val, (1 + t/l * poolSlot v j p))) =
        resetCountMass l n * g n.val := by
    change _ = resetCountMass l n *
      ((∑ p : P, f (referencePool p) * ((∏ j ∈ Finset.range n.val, (1 + (t/l) • poolSlot v j)) p)) /
        (Fintype.card P : ℝ))
    simp only [Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl (fun n _ => h n), reset_count_expectation]
  simp [g, E, tiltedPoolExpect]

/-- Substitute the manuscript's normalized variance and Poisson scale into
the finite exponential second-moment coefficient. -/
theorem pool_second_moment_scale (M : ℕ) (hM : 0 < M) (V d a l κ s : ℝ)
    (hd : 0 < d) (ha : 0 < a) (hκ : 0 < κ) (hl : l = κ*a*d)
    (hV : d*V = (M : ℝ)-1) :
    16*l*(-s*d/l)^2*(V/M) ≤ (16/κ)*s^2/a := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hl' : 0 < l := by rw [hl]; positivity
  have hV' : V/M ≤ 1/d := by
    have h := (div_le_iff₀ hM').2 (show V ≤ 1/d*M from by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd, mul_comm, hV]
      linarith)
    exact h
  calc
    _ ≤ 16*l*(-s*d/l)^2*(1/d) := mul_le_mul_of_nonneg_left hV' (by positivity)
    _ = _ := by
      rw [hl]
      field_simp

end

end WindowMerge
