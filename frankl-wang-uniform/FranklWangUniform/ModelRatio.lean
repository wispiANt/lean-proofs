module

public import FranklWangUniform.RatioTransfer
public import FranklWangUniform.TraceCounts
public import FranklWangUniform.Pairwise

@[expose] public section

namespace FranklWangUniform
open Finset

theorem trace_identity {n k a b : ℕ} (hk : k ≤ n) (hw : a+b ≤ n) :
    (if a ≤ k then (n-(a+b)).choose (k-a) else 0) * n.descFactorial (a+b) =
    n.choose k * k.descFactorial a * (n-k).descFactorial b := by
  by_cases ha : a ≤ k
  swap
  · rw [ite_eq_right ha,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < a)]
    simp
  rw [ite_eq_left ha]
  by_cases hb : b ≤ n-k
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-(a+b) < k-a),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n-k < b),zero_mul,mul_zero]
  have e := Nat.choose_mul_factorial_mul_factorial (by omega : k-a ≤ n-(a+b))
  rw [show n-(a+b)-(k-a) = n-k-b by omega] at e
  apply Nat.mul_right_cancel (show 0 < (k-a).factorial * (n-k-b).factorial from
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  calc
    _ = ((n-(a+b)).choose (k-a) * (k-a).factorial * (n-k-b).factorial) *
        n.descFactorial (a+b) := by ring
    _ = n.factorial := by rw [e,Nat.factorial_mul_descFactorial hw]
    _ = n.choose k * ((k-a).factorial * k.descFactorial a) *
        ((n-k-b).factorial * (n-k).descFactorial b) := by
      rw [Nat.factorial_mul_descFactorial ha,Nat.factorial_mul_descFactorial hb,
        Nat.choose_mul_factorial_mul_factorial hk]
    _ = _ := by ring

variable {n k t i : ℕ} {W : Finset (Fin n)}

theorem omitted_count (hk : k ≤ n) (b : ℕ) (hb : b ≤ W.card) :
    ((layer n k).filter fun A => (W \ A).card = b).card * n.descFactorial W.card =
      W.card.choose b * (n.choose k * k.descFactorial (W.card-b) * (n-k).descFactorial b) := by
  have h := trace_identity (a := W.card-b) (b := b) hk (by
    rw [Nat.sub_add_cancel hb]; simpa using card_le_univ W)
  rw [Nat.sub_add_cancel hb] at h
  rw [card_eq_sum_card_fiberwise (f := fun A => W \ A) (t := W.powersetCard b)
    (fun A ha => mem_powersetCard.mpr ⟨sdiff_subset,(mem_filter.mp ha).2⟩),sum_mul,
    ← card_powersetCard,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro E he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  have eq : (((layer n k).filter fun A => (W \ A).card = b).filter fun A => W \ A = E) =
      (layer n k).filter fun A => A ∩ W = W \ E := by
    ext A
    simp only [mem_filter]
    have iff : W \ A = E ↔ A ∩ W = W \ E := by
      constructor
      · intro he
        rw [← he]
        ext; simp; tauto
      · intro he
        rw [← Finset.sdiff_sdiff_eq_self hs,← he]
        ext; simp
    rw [← iff]
    grind
  rw [eq,trace_count sdiff_subset,card_sdiff_of_subset hs,hc]
  exact h

theorem threshold_count (hw : W.card = t+2*i) (hk : k ≤ n) :
    ((layer n k).filter fun A => t+i ≤ (A ∩ W).card).card * n.descFactorial (t+2*i) =
    ∑ b ∈ range (i+1), (t+2*i).choose b *
      (n.choose k * k.descFactorial (t+2*i-b) * (n-k).descFactorial b) := by
  have he (A : Finset (Fin n)) : (W \ A).card + (A ∩ W).card = t+2*i := by
    rw [← hw,inter_comm,card_sdiff_add_card_inter]
  rw [card_eq_sum_card_fiberwise (f := fun A => W \ A |>.card) (t := range (i+1))
    (fun A ha => mem_range.mpr (by dsimp; have := (mem_filter.mp ha).2; have := he A; omega)),sum_mul]
  apply sum_congr rfl
  intro b hb
  have h := mem_range.mp hb
  have eq : (((layer n k).filter fun A => t+i ≤ (A ∩ W).card).filter fun A => (W \ A).card = b) =
      (layer n k).filter fun A => (W \ A).card = b := by
    ext A
    simp only [mem_filter]
    have := he A
    grind
  rw [eq,← hw]
  exact omitted_count hk b (by omega)

theorem threshold_ratio {l d : ℕ} (hw : W.card = t+2*i)
    (hn : n = d+l+t-1) (hk : k = l+t-1) (hi : i < l) (hd : l ≤ d) :
    density univ k ((layer n k).filter fun A => t+i ≤ (A ∩ W).card) =
      (k.descFactorial t : ℚ) / (n.descFactorial t : ℚ) * modelRatio t i l d := by
  let C := (layer n k).filter fun A => t+i ≤ (A ∩ W).card
  have hc : C ⊆ univ.powersetCard k := filter_subset _ _
  have e := threshold_count hw (show k ≤ n by omega)
  have eq (b) (hb : b ∈ range (i+1)) :
      k.descFactorial (t+2*i-b) = (l-1).descFactorial (2*i-b) * k.descFactorial t := by
    have := mem_range.mp hb
    rw [← Nat.descFactorial_mul_descFactorial (n := k) (by omega : t ≤ t+2*i-b),
      show k-t = l-1 by omega,show t+2*i-b-t = 2*i-b by omega]
  have h : C.card * ((d+l-1).descFactorial (2*i) * n.descFactorial t) =
      n.choose k * k.descFactorial t * ∑ b ∈ range (i+1), (t+2*i).choose b *
        (l-1).descFactorial (2*i-b) * d.descFactorial b := by
    rw [← show n-t = d+l-1 by omega,← show t+2*i-t = 2*i by omega,
      Nat.descFactorial_mul_descFactorial (by omega : t ≤ t+2*i)]
    refine e.trans ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [show n-k = d by omega,eq b hb,Nat.add_sub_cancel_left]
    ring
  have hl : (l : ℚ)-1 = ↑(l-1 : ℕ) := by rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
  have hd' : (d : ℚ)+l-1 = ↑(d+l-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d+l),Nat.cast_add,Nat.cast_one]
  have pos₁ : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have pos₂ : (0 : ℚ) < n.descFactorial t := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : t ≤ n)
  have pos₃ : (0 : ℚ) < (d+l-1).descFactorial (2*i) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2*i ≤ d+l-1)
  change density univ k C = _
  rw [density,inter_eq_left.mpr hc,card_univ,Fintype.card_fin,modelRatio,hl,hd']
  simp_rw [falling_nat]
  rw [div_mul_div_comm,div_eq_div_iff pos₁.ne' (mul_pos pos₂ pos₃).ne',mul_comm (↑(n.descFactorial t) : ℚ),
    mul_comm _ (↑(n.choose k) : ℚ),← mul_assoc (↑(n.choose k) : ℚ)]
  exact_mod_cast h

theorem initial_size (n a : ℕ) (ha : a ≤ n) :
    ((univ : Finset (Fin n)).filter fun v => v.val < a).card = a := by
  refine Eq.trans ?_ (card_range a)
  refine card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    exact mem_range.mpr (mem_filter.mp hv).2
  · intro _ _ _ _ he
    exact Fin.ext he
  · intro b hb
    have h := mem_range.mp hb
    exact ⟨⟨b,h.trans_le ha⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem eligible_ratio (p : EndpointParameters) (ht : t = 2 ∨ t = 3) (hi : i < p.l)
    (hb : i*(p.d-p.l+t-1) ≤ (t-1)*p.l) :
    pairwiseModelDensity p.d p.l t i ≤
        ((p.l + t - 1).descFactorial t : ℚ) / ((p.q + t - 1).descFactorial t : ℚ) *
          (1 + (if t = 2 then 1 / 4 else 9 / 10) * p.l / (p.l + 2 : ℚ)) := by
  have h := p.l_lt_d
  unfold pairwiseModelDensity
  dsimp only
  rw [threshold_ratio (l := p.l) (d := p.d)
    (initial_size (p.d+p.l+t-1) (t+2*i) (by omega)) rfl rfl hi h.le]
  exact mul_le_mul_of_nonneg_left (modelRatio_bound (p := p) ht hi hb) (by positivity)

end FranklWangUniform
