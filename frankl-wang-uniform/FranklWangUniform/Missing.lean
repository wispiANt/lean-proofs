module

public import FranklWangUniform.HigherRank
public import FranklWangUniform.BaseCount

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section
variable {p : EndpointParameters}

namespace TailData
variable (T : TailData p)

theorem complement_density (Q : Finset (Fin p.n)) (hQ : Q.card = p.q)
    (j : ℕ) (hj : j ≤ p.q) :
    T.badDensity Q (p.q-j) = 1 - density Q j (T.legalComplements Q) := by
  have e : (T.legalComplements Q ∩ Q.powersetCard j).card =
      (Q.powersetCard (p.q-j) ∩ T.legal).card := by
    refine card_bij' (fun A _ => Q \ A) (fun B _ => Q \ B) ?_ ?_ ?_ ?_
    · intro A h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [card_sdiff_of_subset hs,hQ,hc]⟩,(mem_filter.mp ha).2⟩
    · intro B h
      obtain ⟨hb,hl⟩ := mem_inter.mp h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by
        rwa [Finset.sdiff_sdiff_eq_self hs]⟩,mem_powersetCard.mpr ⟨sdiff_subset,by
        rw [card_sdiff_of_subset hs,hQ,hc]; omega⟩⟩
    · intro A h
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp h).2).1
    · intro B h
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp h).1).1
  have c := card_sdiff_add_card_inter (Q.powersetCard (p.q-j)) T.legal
  rw [card_powersetCard,hQ,Nat.choose_symm hj] at c
  have hpos : (0 : ℚ) < p.q.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [badDensity,density,e,hQ,Nat.choose_symm hj,eq_sub_iff_add_eq,← add_div,
      div_eq_iff hpos.ne',one_mul]
  exact_mod_cast c

/-- Accumulated contribution up to rank i, using the complementary
index for the penalty so that a new summand starts at zero. -/
def partialPhi (x : Finset (Fin p.n)) (i : ℕ) : ℚ :=
  let Q := T.tail \ x
  let g := T.badDensity Q
  2 * g i - density Q (p.l+1) (localCliques T x) +
    ∑ j ∈ Ico (p.q-i+1) p.d, penalty p j * (g i - g (p.q-j))

theorem partialPhi_end (x) (hx : x ∈ T.single) :
    T.partialPhi x p.d = T.phi (T.tail \ x) := by
  have he : p.q-p.d = p.l := by simp [EndpointParameters.q]
  have hl : p.l ≤ p.q := by unfold EndpointParameters.q; omega
  have e := T.complement_density _ (T.active_card hx) p.l hl
  rw [show p.q-p.l = p.d by simp [EndpointParameters.q]] at e
  unfold partialPhi phi
  dsimp only
  rw [he,e]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Ico.mp hj).2
  rw [T.complement_density _ (T.active_card hx) j (by unfold EndpointParameters.q; omega)]
  ring

theorem partialPhi_step (x : Finset (Fin p.n)) (i : ℕ) (hi : p.l+1 ≤ i) (hd : i < p.d) :
    T.partialPhi x (i+1) - T.partialPhi x i =
    (T.badDensity (T.tail \ x) (i+1) - T.badDensity (T.tail \ x) i) *
      ((↑(p.n-2-(i+1) : ℕ) : ℚ) / (↑(p.q-(i+1) : ℕ) : ℚ)) := by
  let r := p.q-(i+1)
  have hq : p.q = p.d+p.l := rfl
  have hl := p.one_le_l
  have hr : 1 ≤ r := by unfold r; omega
  have he : r+1 = p.q-i := by unfold r; omega
  have hrd : r+1 < p.d := by omega
  have hsum : (∑ j ∈ Ico (r+1) p.d, penalty p j) =
      (↑(p.d-1 : ℕ) : ℚ) / r - 1 := by
    let f (j : ℕ) : ℚ := -((p.d-1 : ℕ) : ℚ) / ((j-1 : ℕ) : ℚ)
    calc
      _ = ∑ j ∈ Ico (r+1) p.d, (f (j+1) - f j) := by
        apply sum_congr rfl
        intro j hj
        have := (mem_Ico.mp hj).1
        have h0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have h1 : ((j-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j-1 ≠ 0)
        simp only [penalty, f, Nat.add_sub_cancel]
        rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at h1 ⊢
        field_simp
        ring
      _ = f p.d - f (r+1) := by
        rw [sum_Ico_eq_sub _ hrd.le,sum_range_sub,sum_range_sub]
        ring
      _ = _ := by
        have hd' : ((p.d-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p.d-1 ≠ 0)
        simp only [f,Nat.add_sub_cancel,neg_div,div_self hd']
        ring
  have ratio : (↑(p.n-2-(i+1) : ℕ) : ℚ) / (r : ℚ) =
      1 + (↑(p.d-1 : ℕ) : ℚ) / r := by
    have h : p.n-2-(i+1) = r+(p.d-1) := by unfold EndpointParameters.n r; omega
    have hp : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [h,Nat.cast_add,add_div,div_self hp]
  unfold partialPhi
  dsimp only
  rw [← he,ratio]
  change _ + (∑ j ∈ Ico (r+1) p.d, _) - _ = _
  have shift (g : ℕ → ℚ) :
      (∑ j ∈ Ico (r+1+1) p.d, penalty p j * (g i - g (p.q-j))) =
      ∑ j ∈ Ico (r+1) p.d, penalty p j * (g i - g (p.q-j)) := by
    rw [sum_eq_sum_Ico_succ_bot hrd,show p.q-(r+1) = i by omega,sub_self,mul_zero,zero_add]
  rw [shift (T.badDensity (T.tail \ x))]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hsum]
  ring

/-- The slack is nonnegative at the base rank and cannot decrease.
Keeping its zero case throughout avoids a separate equality argument. -/
def slack (i : ℕ) : ℚ :=
  T.badDensity T.tail i * ((p.n-2).choose (p.d-1) : ℚ) -
    ∑ x ∈ T.single, T.partialPhi x i

theorem slack_base :
    0 ≤ T.slack (p.l+1) ∧ (T.slack (p.l+1) = 0 → T.BasePartition) := by
  have ha (x) (hx : x ∈ T.single) :
      T.partialPhi x (p.l+1) =
        2 * (localForbidden T x).card / (p.q.choose (p.l+1) : ℚ) -
          density (T.tail \ x) (p.l+1) (localCliques T x) := by
    have h : p.q-(p.l+1)+1 = p.d := by unfold EndpointParameters.q; have := p.two_le_d; omega
    simp only [partialPhi,h,Ico_self,sum_empty,add_zero,badDensity,T.active_card hx,
      localForbidden,mul_div_assoc]
  have he : T.badDensity T.tail (p.l+1) * ((p.n-2).choose (p.d-1) : ℚ) =
      ((p.n-2).choose (p.d-1) : ℚ) * (T.forbidden (p.l+1)).card /
        ((p.n-2).choose (p.l+1) : ℚ) := by
    rw [badDensity,T.tail_card,forbidden]
    ring
  rw [slack,he,sum_congr rfl ha,sub_nonneg,sub_eq_zero,eq_comm]
  exact normalized_base_overlap_with_eq T

theorem slack_control (i : ℕ) (hi : p.l+1 ≤ i) (hd : i ≤ p.d) :
    0 ≤ T.slack i ∧ (T.slack i = 0 → T.BasePartition) := by
  induction i, hi using Nat.le_induction with
  | base => exact T.slack_base
  | succ i hi ih =>
    have h := T.normalized_failure i hi hd
    rw [sum_mul] at h
    have e (x) (_ : x ∈ T.single) := T.partialPhi_step x i hi hd
    rw [← sum_congr rfl e, sum_sub_distrib, sub_mul] at h
    have hle : T.slack i ≤ T.slack (i+1) := by unfold slack; linarith only [h]
    obtain ⟨hn,hz⟩ := ih (by omega)
    exact ⟨hn.trans hle,fun he => hz (le_antisymm (hle.trans_eq he) hn)⟩

theorem slack_end :
    T.slack p.d = (p.d : ℚ) / p.q *
      ((T.forbidden p.d).card - (p.q : ℚ) / p.d * ∑ x ∈ T.single, T.phi (T.tail \ x)) := by
  have hd := p.two_le_d
  have hl := p.one_le_l
  have hq : p.q = p.d+p.l := rfl
  have hn : p.n-2 = p.q + p.d - 1 := by unfold EndpointParameters.n; omega
  have hd' : (0 : ℚ) < p.d := by exact_mod_cast (by omega : 0 < p.d)
  have hq' : (0 : ℚ) < p.q := by exact_mod_cast (by omega : 0 < p.q)
  have hc : (0 : ℚ) < (p.n-2).choose p.d := by
    exact_mod_cast Nat.choose_pos (by omega : p.d ≤ p.n-2)
  have he := Nat.choose_succ_right_eq (p.n-2) (p.d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p.d),show p.n-2-(p.d-1) = p.q by omega] at he
  have e : ((p.n-2).choose p.d : ℚ) * p.d = ((p.n-2).choose (p.d-1) : ℚ) * p.q := by
    exact_mod_cast he
  rw [slack,sum_congr rfl T.partialPhi_end,badDensity,T.tail_card,forbidden,mul_sub]
  congr 1
  · field_simp
    linear_combination -((T.tail.powersetCard p.d \ T.legal).card : ℚ) * e
  · field_simp

end TailData

theorem missingSetCount : MissingSetCount := by
  intro p T
  have h := T.slack_control p.d p.l_lt_d le_rfl
  rw [T.slack_end] at h
  have hp : 0 < (p.d : ℚ) / p.q := by
    have hd := p.two_le_d
    have hq : 0 < p.q := by unfold EndpointParameters.q; omega
    have h : 0 < p.d := by omega
    positivity
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h.1 hp),
    fun he => h.2 (by rw [he,sub_self,mul_zero])⟩

end
end FranklWangUniform
