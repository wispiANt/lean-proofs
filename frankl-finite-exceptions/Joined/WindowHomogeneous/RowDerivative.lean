module

public import Joined.WindowHomogeneous.RowLaw

@[expose] public section

/-! The derivative of `s ↦ E_sφ(V)` is `-E_sφ'(V)-(κ₃/2)E_sφ''(V)`, up to small errors. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} [NeZero d]

theorem rowMean_hasDerivAt (v : Fin N → ℝ) (l : ℝ) (hl : 0 < l) (hK : ⌊l+l⌋₊ < d)
    (φ : ℝ → ℝ) (s : ℝ) :
    HasDerivAt (fun s => rowMean d m v l s (fun U => φ (∑ i ∈ U, v i)))
      (-(d*∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*freshMean d m v (-s*d/l) φ n)) s := by
  have hc : HasDerivAt (fun s : ℝ => -s*d/l) (-(d/l)) s := by
    have := ((hasDerivAt_id s).neg.mul_const (d:ℝ)).div_const l
    refine this.congr_deriv ?_
    ring
  have hg (n : ℕ) (hn : n < d) : HasDerivAt
      (fun s : ℝ => countMean d m v (-s*d/l) (n+1) φ)
      ((n+1)*freshMean d m v (-s*d/l) φ n*(-(d/l))) s :=
    HasDerivAt.comp s (h := fun s : ℝ => -s*d/l)
      (h₂ := fun c => countMean d m v c (n+1) φ)
      (hasDerivAt_weight (v := v) row_slots hn φ (-s*d/l)) hc
  have hr : (fun s => rowMean d m v l s (fun U => φ (∑ i ∈ U, v i))) = fun s =>
      countMean d m v 0 0 φ+∑ n ∈ range ⌊l+l⌋₊,
        poissonMass l (n+1)*(countMean d m v (-s*d/l) (n+1) φ-countMean d m v 0 0 φ) := by
    funext s
    have h₀ : countMean d m v (-s*d/l) 0 φ = countMean d m v 0 0 φ := by
      unfold countMean pairWeight; simp
    rw [rowMean_eq v l s hK.le φ,
      reset_count_expectation l fun n => countMean d m v (-s*d/l) n φ,sum_range_succ',h₀]
    simp
  rw [hr]
  have h₁ := (HasDerivAt.fun_sum (u := range ⌊l+l⌋₊) fun n hn =>
    ((hg n (by have := mem_range.mp hn; omega)).sub_const (countMean d m v 0 0 φ)).const_mul
      (poissonMass l (n+1))).const_add (countMean d m v 0 0 φ)
  refine h₁.congr_deriv ?_
  rw [mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h₂ := poisson_step l n
  have h₃ : poissonMass l (n+1)*((n+1)*freshMean d m v (-s*d/l) φ n*(-(d/l))) =
      (((n:ℝ)+1)*poissonMass l (n+1))*(freshMean d m v (-s*d/l) φ n*(-(d/l))) := by ring
  rw [h₃,h₂]
  field_simp

variable [Nonempty (RowPos d m ≃ Fin N)]

theorem reset_total (l : ℝ) : ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n = 1 :=
  reset_count_mass_sum l

/-- Truncation of the counts costs `O(e^{-l/6})`. -/
theorem truncation (l : ℝ) (hl : 0 ≤ l) (a : ℕ → ℝ) {A : ℝ}
    (ha : ∀ n ≤ ⌊l+l⌋₊, |a n| ≤ A) :
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*a n)-∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*a n| ≤
      3/2*Real.exp (-l/6)*A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have h₀ := poisson_surviving_mass l hl 0
  have h₁ := poisson_surviving_mass l hl 1
  have t₀ := (poisson_shifted_tail l hl 0).1
  have t₁ := (poisson_shifted_tail l hl 1).2
  simp only [two_mul,Nat.sub_zero,Nat.add_sub_cancel] at h₀ h₁
  simp only [two_mul] at t₀ t₁
  rw [sum_range_succ] at h₀
  have hm : 0 ≤ poissonMass l ⌊l+l⌋₊ := by unfold poissonMass; positivity
  set S := ∑ n ∈ range ⌊l+l⌋₊, poissonMass l n with hS
  have hid : (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*a n)-
      ∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*a n =
      (1-S-poissonMass l ⌊l+l⌋₊)*a 0+poissonMass l ⌊l+l⌋₊*a ⌊l+l⌋₊ := by
    rw [reset_count_expectation,sum_range_succ]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    rw [← hS]; ring
  have hp : 0 ≤ 1-S-poissonMass l ⌊l+l⌋₊ := by linarith
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hm]
  have h₂ := mul_le_mul_of_nonneg_left (ha 0 (Nat.zero_le _)) hp
  have h₃ := mul_le_mul_of_nonneg_left (ha _ le_rfl) hm
  have h₄ : (1-S)*A ≤ 3/2*Real.exp (-l/6)*A := by
    refine mul_le_mul_of_nonneg_right ?_ hA
    norm_num at t₁ h₁ ⊢; linarith
  linarith

variable {v : Fin N → ℝ} {τ B l s : ℝ} {φ ψ₀ ψ₁ χ₁ χ₂ χ₃ : ℝ → ℝ}

theorem freshMean_abs_le (hv : ∀ x, |v x| ≤ τ) (hN : 0 < N) {c : ℝ} (hc : 16*(|c| *τ) ≤ 1)
    (hτ₁ : τ ≤ 1) (hB : 0 ≤ B) (hL : Local φ ψ₀ ψ₁ χ₁ χ₂ B τ) (hχ : ∀ u, χ₁ u ≤ 1) {n : ℕ}
    (hn : n < d) : |freshMean d m v c φ n| ≤ 5*B*τ^2 := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv ⟨0,hN⟩)
  have hw (p : RowPos d m ≃ Fin N) : 0 < pairWeight v (slotL d m) (slotR d m) c n p :=
    pairWeight_pos hv (by nlinarith [mul_nonneg (abs_nonneg c) hτ]) p
  unfold freshMean
  rw [fresh_antisymm row_slots hn φ]
  refine abs_arrMean_le.trans ?_
  have h₁ := countMean_one (m := m) v c hn.le
  calc _ ≤ arrMean (fun p : RowPos d m ≃ Fin N => 5*B*τ^2*
        (pairWeight v (slotL d m) (slotR d m) c n p*1)) := by
        refine arrMean_mono fun p => ?_
        rw [abs_mul,abs_of_pos (hw p),mul_one,mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hw p).le
        set x := v (p (slotL d m n)) with hx
        set y := v (p (slotR d m n)) with hy
        set u := rowScore v ((rowSlots d m).erase (slotL d m n)) p
        have hx₁ : |x| ≤ τ := hv _
        have hy₁ : |y| ≤ τ := hv _
        have key {z : ℝ} (hz : |z| ≤ τ) : |φ (z+u)-φ u| ≤ 5/2*B*τ := by
          have h := hL.t₀ u z hz
          have h₂ := (hL.b₀ u).trans (mul_le_of_le_one_right hB (hχ u))
          have h₃ := (hL.b₁ u).trans (mul_le_of_le_one_right hB (hχ u))
          have h₄ : B*(τ*z^2)*χ₁ u ≤ B*τ := by
            have h₀ : z^2 ≤ τ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
            have : τ*z^2 ≤ τ := by nlinarith [mul_nonneg hτ hτ]
            exact (mul_le_of_le_one_right (by positivity) (hχ u)).trans
              (mul_le_mul_of_nonneg_left this hB)
          have h₅ : |z*ψ₀ u| ≤ τ*B := by
            rw [abs_mul]; exact mul_le_mul hz h₂ (abs_nonneg _) hτ
          have h₆ : |z^2/2*ψ₁ u| ≤ τ/2*B := by
            rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^2/2)]
            refine mul_le_mul ?_ h₃ (abs_nonneg _) (by positivity)
            have : z^2 ≤ τ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
            nlinarith
          have h₇ : φ (z+u)-φ u = (φ (z+u)-φ u-z*ψ₀ u-z^2/2*ψ₁ u)+z*ψ₀ u+z^2/2*ψ₁ u := by ring
          rw [h₇]
          refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
          linarith
        have h₂ : |φ (x+u)-φ (y+u)| ≤ 5*B*τ := by
          have : φ (x+u)-φ (y+u) = (φ (x+u)-φ u)-(φ (y+u)-φ u) := by ring
          rw [this]
          exact (abs_sub _ _).trans (by linarith [key hx₁,key hy₁])
        have h₃ : |pairGap v (slotL d m) (slotR d m) n p/2| ≤ τ := by
          change |(x-y)/2| ≤ τ
          rw [abs_div,abs_two]; linarith [abs_sub x y]
        rw [abs_mul]
        calc _ ≤ τ*(5*B*τ) := mul_le_mul h₃ h₂ (abs_nonneg _) hτ
          _ = _ := by ring
    _ = 5*B*τ^2 := by
        rw [arrMean_mul]
        change 5*B*τ^2*countMean d m v c n (fun _ => 1) = _
        rw [h₁,mul_one]

/-- `d/ds E_sφ(V) = -E_sφ'(V)-(κ₃/2)E_sφ''(V)+error`, the core of 16.1 and 16.2. -/
theorem rowMean_step (hv : ∀ x, |v x| ≤ τ) (hτ₁ : τ ≤ 1) (hN : 1 < N) (hl : 0 < l)
    (hK : ⌊l+l⌋₊ < d) (hc : 16*(|-s*d/l| *τ) ≤ 1) (hv₀ : ∑ x, v x = 0)
    (hv₂ : (d:ℝ)*∑ x, (v x)^2 = (N:ℝ)-1) (hB : 0 ≤ B) (hL : Local φ ψ₀ ψ₁ χ₁ χ₂ B τ)
    (hχ : ∀ u, χ₁ u ≤ 1) (hχ₃ : ∀ u u', |u'-u| ≤ τ → χ₂ u ≤ χ₃ u') :
    |-(d*∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*freshMean d m v (-s*d/l) φ n)+
        (rowMean d m v l s (fun U => ψ₀ (∑ i ∈ U, v i))+
          d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))*rowMean d m v l s (fun U => ψ₁ (∑ i ∈ U, v i)))| ≤
      B*(54*d/N*(16*|-s*d/l|+6)*τ+14*(τ^2+1/d))*
          rowMean d m v l s (fun U => χ₃ (∑ i ∈ U, v i))+
        8*B*d*τ^2*Real.exp (-l/6) := by
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hd₀ : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv ⟨0,by omega⟩)
  set c := -s*d/l with hcdef
  set κ := d*(∑ x, (v x)^3)/(2*((N:ℝ)-1)) with hκ
  set Θ := B*(54*d/N*(16*|c|+6)*τ+14*(τ^2+1/d)) with hΘ
  have hΘ₀ : 0 ≤ Θ := by have := abs_nonneg c; positivity
  have step (n : ℕ) (hn : n < d) :
      |d*freshMean d m v c φ n-(countMean d m v c n ψ₀+κ*countMean d m v c n ψ₁)| ≤
        Θ*countMean d m v c n χ₃ := by
    have h := fresh_step (Q := RowPos d m) (v := v) (c := c) (d := (d:ℝ)) (K := d) (n := n)
      row_slots hn (by rw [card_rowSlots]; omega) hv hc hτ₁ hd₀
      (by rwa [Fintype.card_fin]) hv₀ (by rwa [Fintype.card_fin]) hB hL
    rw [Fintype.card_fin,card_rowSlots] at h
    refine h.trans (mul_le_mul_of_nonneg_left (arrMean_mono fun p => ?_) hΘ₀)
    refine mul_le_mul_of_nonneg_left (hχ₃ _ _ ?_) (pairWeight_pos hv
      (by nlinarith [mul_nonneg (abs_nonneg c) hτ]) p).le
    have h₁ : rowScore v (rowSlots d m) p = v (p (slotL d m n))+
        rowScore v ((rowSlots d m).erase (slotL d m n)) p :=
      (add_sum_erase _ (fun t => v (p t)) (row_slots.memα n hn)).symm
    rw [h₁,add_sub_cancel_right]
    exact hv _
  have hsum : |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*(d*freshMean d m v c φ n))-
      (rowMean d m v l s (fun U => ψ₀ (∑ i ∈ U, v i))+
        κ*rowMean d m v l s (fun U => ψ₁ (∑ i ∈ U, v i)))| ≤
      Θ*rowMean d m v l s (fun U => χ₃ (∑ i ∈ U, v i)) := by
    rw [rowMean_eq v l s hK.le,rowMean_eq v l s hK.le,rowMean_eq v l s hK.le,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    have hr := reset_count_mass_nonneg l hl.le n
    have h₁ := step n (by have := n.isLt; omega)
    have h₂ : resetCountMass l n*(d*freshMean d m v c φ n)-
        (resetCountMass l n*countMean d m v c n ψ₀+
          κ*(resetCountMass l n*countMean d m v c n ψ₁)) = resetCountMass l n*
        (d*freshMean d m v c φ n-(countMean d m v c n ψ₀+κ*countMean d m v c n ψ₁)) := by ring
    rw [h₂,abs_mul,abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left h₁ hr).trans (le_of_eq (by ring))
  have ht := truncation l hl.le (fun n => d*freshMean d m v c φ n) (A := d*(5*B*τ^2))
    fun n hn => by
      rw [abs_mul,abs_of_pos hd₀]
      exact mul_le_mul_of_nonneg_left (freshMean_abs_le hv (by omega) hc hτ₁ hB hL hχ
        (by omega)) hd₀.le
  have he : d*∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*freshMean d m v c φ n =
      ∑ n ∈ range ⌊l+l⌋₊, poissonMass l n*(d*freshMean d m v c φ n) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [he]
  have h₁ := abs_le.mp hsum
  have h₂ := abs_le.mp ht
  have h₃ : 3/2*Real.exp (-l/6)*(d*(5*B*τ^2)) ≤ 8*B*d*τ^2*Real.exp (-l/6) := by
    have : 0 ≤ Real.exp (-l/6)*(d*(B*τ^2)) := by positivity
    linarith
  rw [abs_le]
  constructor <;> linarith

end WindowHomogeneous
