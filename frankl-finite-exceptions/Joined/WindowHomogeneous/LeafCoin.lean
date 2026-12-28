module

public import Joined.WindowHomogeneous.FixedFail
public import Joined.WindowHomogeneous.PoolSwap
public import Joined.WindowHomogeneous.SectionSixteen

@[expose] public section

/-! The leaf test as a finite coin over right closed tests, and the pool law of one row at the rate
of the tree compared with the row law of section 16. -/

open MeasureTheory WindowMerge Set Filter Topology Window.Location
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

section pool
variable {N K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

theorem pool_sum_coin {C : Type*} [Fintype C] (v : Fin N → ℝ) (l t : ℝ) (α : C → ℝ)
    (f : C → Finset (Fin N) → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t (fun U => ∑ q, α q*f q U) =
      ∑ q, α q*tiltedPoolExpect (K := K) (I := I) (O := O) v l t (f q) := by
  have hE (h : (PoolPositions K I O ≃ Fin N) → ℝ) :
      poolExpect (K := K) (I := I) (O := O) (fun U => ∑ q, α q*f q U) h =
        ∑ q, α q*poolExpect (K := K) (I := I) (O := O) (f q) h := by
    change (∑ p, (∑ q, α q*f q (referencePool p))*h p)/_ = ∑ q, α q*((∑ p, _)/_)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_div_assoc',Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold tiltedPoolExpect
  simp only [hE,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n _ => by ring
end pool

section row
variable {N d : ℕ} {v : Fin N → ℝ} {τ H z : ℝ}

/-- The mean of a function of the pool of one row, at the rate of the tree. -/
def rowE (N d : ℕ) (v : Fin N → ℝ) (z : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  tiltedPoolExpect (K := pairsOf d 1) (I := InRest d 1) (O := OutRest N d 1) v (nodeRate d 1)
    (-z*d) f

theorem rowE_prob (E : Finset (Fin N) → Prop) [DecidablePred E] :
    poolProb d 1 v z E = rowE N d v z fun S => if E S then 1 else 0 := by
  unfold poolProb rowE
  congr 1; funext S; split_ifs <;> rfl

theorem rowE_row (hd : 200 ≤ d) (hsz : 5*d ≤ 3*N) (f : Finset (Fin N) → ℝ) (hN : 2*d ≤ N) :
    rowE N d v z f = rowMean d (N-2*d) v (nodeRate d 1) z f := by
  unfold rowE rowMean
  have := pairsOf_mul d 1
  refine tilted_reindex v (nodeRate d 1) (-z*d) f (by rw [nodeRate_floor]; omega)
    (by rw [nodeRate_floor]; omega) ?_ ?_ <;>
  · simp only [Fintype.card_sum,Fintype.card_fin]; omega

theorem rowE_congr (hd : 200 ≤ d) (hsz : 5*d ≤ 3*N) (hN : 2*d ≤ N) {f g : Finset (Fin N) → ℝ}
    (h : ∀ U : Finset (Fin N), U.card = d → f U = g U) : rowE N d v z f = rowE N d v z g := by
  haveI : NeZero d := ⟨by omega⟩
  have hl : ⌊nodeRate d 1+nodeRate d 1⌋₊ ≤ d := by rw [nodeRate_floor]; omega
  rw [rowE_row hd hsz f hN,rowE_row hd hsz g hN,rowMean_repr v _ z hl,rowMean_repr v _ z hl]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2; funext p; rw [h _ (card_pool p)]

theorem rowE_mono (w : ScoreWin N d v τ H) (hz : |z| ≤ H) {f g : Finset (Fin N) → ℝ}
    (h : ∀ U, f U ≤ g U) : rowE N d v z f ≤ rowE N d v z g := by
  have hl : 0 < nodeRate d 1 := by
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  unfold rowE
  rw [← sub_nonneg,← pool_sub]
  exact pool_nonneg hl (win_clip w one_pos (by simpa using hz)) fun U => sub_nonneg.mpr (h U)

/-- The error of the change of rate. -/
def leafErr (d : ℕ) : ℝ := Real.exp (-nodeRate d 1/12)+Real.exp (-rowRate d/12)

theorem rowE_compare (w : ScoreWin N d v τ H) (hτ : 0 < τ) (hd : 200 ≤ d) (hsz : 5*d ≤ 3*N)
    (hN : 2*d ≤ N) (hz : |z| ≤ H) {f : Finset (Fin N) → ℝ} (hf : ∀ U, |f U| ≤ 1) :
    |rowE N d v z f-rowMean d (N-2*d) v (rowRate d) z f| ≤ leafErr d := by
  haveI : NeZero d := ⟨by omega⟩
  have hd₀ : (0:ℝ) < d := by exact_mod_cast w.d_pos
  have hσ : 0 < 2*τ := by linarith
  have hsm : |2*τ*(-z*d)| ≤ (d:ℝ)/720 := by
    rw [abs_mul (2*τ),abs_mul (-z),abs_neg,abs_of_pos hσ,abs_of_pos hd₀]
    have k₁ : τ*|z| ≤ τ*H := mul_le_mul_of_nonneg_left hz hτ.le
    have k₂ : 2*(τ*|z|) ≤ 1/720 := by linarith [w.small]
    calc 2*τ*(|z| * d) = 2*(τ*|z|)*d := by ring
      _ ≤ 1/720*d := by gcongr
      _ = _ := by ring
  have h := tilted_pool_compare_signed (K := d) (I := Fin 0) (O := Fin (N-2*d))
    (fun i => v i/(2*τ)) (nodeRate d 1) (rowRate d) (2*τ*(-z*d))
    (by unfold nodeRate; positivity) rowRate_pos
    (hsm.trans (by unfold nodeRate; push_cast; linarith))
    (hsm.trans (by unfold rowRate; linarith)) (by rw [nodeRate_floor]; omega) rowRate_floor
    f hf (rescaled_score_range v _ hσ fun i j => by
      linarith [abs_sub (v i) (v j),w.bound i,w.bound j])
  rw [tilted_pool_rescale v _ hσ,tilted_pool_rescale v _ hσ] at h
  rw [rowE_row hd hsz f hN]
  exact h

theorem CoinTest.pass_row {P : Finset (Fin N) → Prop} (c : CoinTest N v P)
    [∀ q, DecidablePred (c.F q)] :
    c.pass d 1 z = rowE N d v z fun S => ∑ q, c.α q*(if c.F q S then 1 else 0) := by
  unfold rowE
  rw [pool_sum_coin]
  exact Finset.sum_congr rfl fun q _ => by rw [rowE_prob]; rfl

theorem CoinTest.miss_row {P : Finset (Fin N) → Prop} (c : CoinTest N v P)
    [∀ q, DecidablePred fun S => ¬(c.F q S ↔ 0 ≤ ∑ i ∈ S, v i)] :
    c.miss d 1 z = rowE N d v z fun S =>
      ∑ q, c.α q*(if ¬(c.F q S ↔ 0 ≤ ∑ i ∈ S, v i) then 1 else 0) := by
  unfold rowE
  rw [pool_sum_coin]
  exact Finset.sum_congr rfl fun q _ => by rw [rowE_prob]; rfl
end row

/-- The pool is a union of `m` disjoint rows of `supp f₀`: the certificate below the first
groups. -/
def rowsPass (s : HomogeneousSequence) (η δ : ℝ) (i m : ℕ) (U : Finset (Fin (s.N i))) : Prop :=
  ∃ R : Fin m → Finset (Fin (s.N i)), RowPartition (s.d i) m U R ∧ ∀ j, 0 < leaf s η δ i (R j)

variable {s : HomogeneousSequence} {i : ℕ} {η δ : ℝ}

theorem rowsPass_one {U : Finset (Fin (s.N i))} (hU : U.card = s.d i)
    (h : 0 < leafRow s η δ i U) : rowsPass s η δ i 1 U := by
  refine ⟨fun _ => U,⟨fun _ => hU,fun i j hij => absurd (Subsingleton.elim i j) hij,by simp⟩,
    fun _ => ?_⟩
  rwa [← leafRow_eq hU]

/-- The leaf test as a coin. -/
theorem leaf_coin (h : Good s i) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1) :
    ∃ c : CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1), ∀ (U : Finset (Fin (s.N i)))
      (E : Prop) [Decidable E] [∀ q, Decidable (c.F q U)] , U.card = s.d i →
        (∑ q, c.α q*(if c.F q U then 1 else 0)) = leafRow s η δ i U ∧
        (∑ q, c.α q*(if ¬(c.F q U ↔ E) then 1 else 0)) =
          |leafRow s η δ i U-if E then 1 else 0| := by
  classical
  have T := leafRow_test h hη hηδ hδ
  obtain ⟨S,w,hw,h₁,h₂,-⟩ := finite_threshold_coin (leafRow s η δ i) fun U => ⟨T.low U,T.high U⟩
  let c : CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1) :=
    { C := S
      fC := inferInstance
      α := fun t => w t
      nonneg := fun t => hw _ t.2
      sum := by
        rw [← h₁]; exact (Finset.sum_coe_sort S w)
      F := fun t U => U.card = s.d i ∧ 0 < leafRow s η δ i U ∧ t.1 ≤ leafRow s η δ i U
      shift := by
        intro t U x y hx hy hxy hU
        have k := leafRow_shift (η := η) (δ := δ) h U hU.1 x hx y hy hxy
        refine ⟨?_,hU.2.1.trans_le k,hU.2.2.trans k⟩
        rw [Finset.card_insert_of_notMem fun h => hy (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hx,hU.1]
        have := h.d_pos; omega
      cert := fun t U hU => rowsPass_one hU.1 hU.2.1 }
  refine ⟨c,fun U E _ _ hU => ?_⟩
  have k₁ : (∑ q, c.α q*(if c.F q U then 1 else 0)) = leafRow s η δ i U := by
    rcases (T.low U).eq_or_lt with h₀ | h₀
    · refine (Finset.sum_eq_zero fun q _ => ?_).trans h₀
      rw [if_neg fun k => k.2.1.ne h₀,mul_zero]
    · rw [← h₂ U,← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e : c.F q U ↔ q.1 ≤ leafRow s η δ i U := ⟨fun k => k.2.2,fun k => ⟨hU,h₀,k⟩⟩
      by_cases hq : q.1 ≤ leafRow s η δ i U
      · rw [if_pos (e.mpr hq),if_pos hq,mul_one]
      · rw [if_neg (mt e.mp hq),if_neg hq,mul_zero]
  refine ⟨k₁,?_⟩
  by_cases hE : E
  · have : (∑ q, c.α q*(if ¬(c.F q U ↔ E) then (1:ℝ) else 0)) =
        ∑ q, c.α q-∑ q, c.α q*(if c.F q U then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : c.F q U <;> simp [hq,hE]
    rw [this,k₁,c.sum,if_pos hE,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (T.high U))]
  · rw [if_neg hE,sub_zero,abs_of_nonneg (T.low U),← k₁]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : c.F q U <;> simp [hq,hE]

end
end WindowHomogeneous
