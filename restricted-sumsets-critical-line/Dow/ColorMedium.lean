module

public import Dow.Count
public import Dow.ColorBounds
public import Dow.Period

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma small_block {s : Finset (ZMod p)} {e : ZMod p → ℕ} {m r : ℕ}
    (hr : 0 < r) (ht : ∑ i ∈ s, e i ≤ m * r) :
    ∃ T ⊆ s, #s < (40008 * r + 1) * (#T + 1) ∧ 40008 * ∑ i ∈ T, e i ≤ m := by
  let q := #s / (40008 * r + 1)
  obtain ⟨T, hT, hc, he⟩ := smallest_pool s e q (Nat.div_le_self _ _)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [hc, mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have hq : 40008 * r * #T ≤ #(s \ T) := by
    rw [card_sdiff_of_subset hT, hc]
    have h := Nat.mul_div_le #s (40008 * r + 1)
    change (40008 * r + 1) * q ≤ #s at h
    rw [add_mul, one_mul] at h
    omega
  apply Nat.le_of_mul_le_mul_right _ hr
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image e hn
  calc
    _ ≤ 40008 * (#T * e i) * r := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
        simpa using sum_le_sum hmax))
    _ = (40008 * r * #T) * e i := by ring
    _ ≤ #(s \ T) * e i := Nat.mul_le_mul_right _ hq
    _ ≤ ∑ j ∈ s \ T, e j := by simpa using sum_le_sum (fun j hj => he j hj i hi)
    _ ≤ _ := (sum_le_sum_of_subset sdiff_subset).trans ht

private lemma medium_class {X s : Finset (ZMod p)} {r U : ℕ} {v : ZMod p → ZMod p}
    {e : ZMod p → ℕ} (hr : 0 < r) (hx : 2 * #X ≤ p)
    (hd : DistinctSums v s) (ht : ∑ i ∈ s, e i ≤ #X * r)
    (he : ∀ i ∈ s, 0 < e i ∧ e i ≤ U ∧ loss X (v i) ≤ 10002 * e i) :
    #s < (40008 * r + 1) * (Nat.log 2 (1 + 80016 * (Nat.log 2 p * U)) + 1) := by
  obtain ⟨T,hT,hc,htot⟩ := small_block hr ht
  refine hc.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp
  let w := 10002 * ∑ i ∈ T, e i
  have hw : 0 < w := Nat.mul_pos (by decide)
    (sum_pos (fun i hi => (he i (hT hi)).1) hn)
  have hw' : 4 * w ≤ #X := by unfold w; omega
  have hcard := card_nearPeriods X hw hw' (by omega)
  have hpow : 2 ^ #T ≤ #(nearPeriods X w) := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun A => ∑ j ∈ A, v j) ?_
      (fun A ha B hb => hd A ((mem_powerset.mp ha).trans hT) B ((mem_powerset.mp hb).trans hT))
    intro A hA
    apply mem_nearPeriods.mpr
    refine (loss_sum X A v).trans ((sum_le_sum_of_subset (mem_powerset.mp hA)).trans ?_)
    unfold w
    rw [mul_sum]
    exact sum_le_sum fun i hi => (he i (hT hi)).2.2
  have ht' : ∑ i ∈ T, e i ≤ Nat.log 2 p * U := by
    calc
      _ ≤ #T * U := by simpa using sum_le_sum (fun i hi => (he i (hT hi)).2.1)
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card hT).trans (by
        simpa [ZMod.card] using hd.card_le_log))
  exact Nat.le_log_of_pow_le (by decide) (hpow.trans (hcard.trans (by unfold w; omega)))

/-- For polynomial-in-logarithm multiplicity caps, the count costs only a double logarithm. -/
theorem medium_card {X Y D : Finset (ZMod p)} {r h U : ℕ}
    (hd : Degree X Y D r) (hg : p ≤ #X + #Y + h) (hr : 0 < r) (hx : 2 * #X ≤ p)
    (he : ∀ j ∈ D, h < 10000 * #(fiber X Y j)) (hu : ∀ j ∈ D, #(fiber X Y j) ≤ U) :
    #D ≤ 100 * r + 21000 * r *
      ((40008 * r + 1) * (Nat.log 2 (1 + 80016 * (Nat.log 2 p * U)) + 1)) := by
  have hg' : Fintype.card (ZMod p) ≤ #X + #Y + h := by simpa [ZMod.card]
  obtain ⟨P, hp, hpc, a, ha, c, hc⟩ := transport_colors hd hg'
    (q := 100*r) (k := 21000*r) (by omega) (by omega)
    (fun j hj _ => exceptional_arith hr (he j hj))
  have hc' (d : Fin (21000*r)) :
      #((D \ P).filter fun i => c i = d) ≤
        (40008 * r + 1) * (Nat.log 2 (1 + 80016 * (Nat.log 2 p * U)) + 1) := by
    refine (medium_class hr hx (hc d)
      (hd.mono ((filter_subset _ _).trans sdiff_subset)).sum_le ?_).le
    intro i hi
    have hi' := (mem_filter.mp hi).1
    have hD := (mem_sdiff.mp hi').1
    have h₁ := he i hD
    refine ⟨by omega, hu i hD, (loss_sub hg' i (a i)).trans ?_⟩
    have h₂ := (ha i hi').2
    omega
  have ht := sum_le_sum (s := univ) (fun d _ => hc' d)
  rw [sum_card_fiberwise_eq_card_filter] at ht
  simp only [mem_univ, filter_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_sdiff_of_subset hp] at ht
  omega

end Dow
