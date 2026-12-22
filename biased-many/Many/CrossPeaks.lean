module

-- Adapted from erdos-frankl-cross EF.CrossPeaks (Apache-2.0). Local dependencies and above-half scope.
public import Many.Peaks

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {r n t l a j : ℕ}

theorem single_pos (hq : 0 < q) : 0 < single q r n t a := by
  unfold single
  have := S_pos hq (t+r*a) a
  positivity

theorem eq_score (hr : 3 ≤ r) (hn : t ≤ n) (ha : r*a ≤ n-t) :
    score q r n t (n-t-r*a) = single q r n t a ^ r := by
  have h : 0 < r := by omega
  simp only [score,single,show n-t-(n-t-r*a) = r*a by omega,
    show n-(n-t-r*a) = t+r*a by omega,Nat.mul_div_cancel_left _ h,
    Nat.mul_mod_right,Nat.sub_zero,pow_zero,mul_one,mul_pow,← pow_mul,Nat.mul_comm r (n-t-r*a)]

theorem score_val (hr : 3 ≤ r) (hn : t ≤ n) (hj : j ≤ r)
    (he : l+r*(a+1) = n-t+j) :
    ((1+q)^r)^r * score q r n t l =
      ((1+q)^r)^(n-t-r*a) * val q r t a j := by
  rw [Nat.mul_add,Nat.mul_one] at he
  have ha : r*a ≤ n-t := by omega
  have eq : n-l = t+r*(a+1)-j := by rw [Nat.mul_add,Nat.mul_one];omega
  have e : score q r n t l =
      ((1+q)^r)^l * S q (n-l) a ^ j * S q (n-l) (a+1) ^ (r-j) := by
    by_cases hz : j = 0
    · subst j
      rw [show l = n-t-r*(a+1) by rw [Nat.mul_add,Nat.mul_one];omega,
        eq_score hr hn (by rw [Nat.mul_add,Nat.mul_one];omega)]
      simp only [single,mul_pow,← pow_mul,Nat.mul_comm r (n-t-r*(a+1)),
        show n-(n-t-r*(a+1)) = t+r*(a+1) by rw [Nat.mul_add,Nat.mul_one];omega,
        pow_zero,mul_one,Nat.sub_zero]
    have h : r-j < r := by omega
    simp only [score,show n-t-l = r-j+r*a by omega,Nat.add_mul_div_left _ _ (by omega : 0 < r),
      Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
      show r-(r-j) = j by omega,pow_mul]
  rw [e,eq]
  simp only [val,← mul_assoc,← pow_add,show r+l = n-t-r*a+j by omega]

theorem eq_le_best (hr : 3 ≤ r) (hn : t ≤ n) (ha : a ≤ (n-t)/r) :
    single q r n t a ^ r ≤ best (n-t) (score q r n t) := by
  have h : r*a ≤ n-t := by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp ha
  rw [← eq_score hr hn h]
  exact below (Nat.sub_le _ _)

theorem exceptional (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r)
    (hl : l ∈ peaks (n-t) (score q r n t))
    (he : l+r*(a+1) = n-t+j) (hp : 0 < j) (hj : j < r) :
    l = 0 ∧ a = (n-t)/r ∧ 0 < diff q r t a := by
  have hq : 0 < q := hw.1
  obtain ⟨le,mx⟩ := peak_iff.mp hl
  have ha : r*(a+1) = r*a+r := by ring
  have cmp (b i : ℕ) (hi : i ≤ r) (hb : b+r*(a+1) = n-t+i) :
      val q r t a i ≤ val q r t a j := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((1+q)^r)^(n-t-r*a))
    rw [← score_val hr hn hi hb,← score_val hr hn hj.le he]
    exact mul_le_mul_of_nonneg_left ((below (by omega)).trans mx) (by positivity)
  have hnxt := cmp (l+1) (j+1) hj (by omega)
  have prev : val q r t a j < val q r t a (j-1) :=
    lt_of_not_ge fun h => hnxt.not_gt (interior hq hw hr ht hp hj h)
  have hz : l = 0 := by
    by_contra h
    exact prev.not_ge (cmp (l-1) (j-1) (by omega) (by omega))
  have hdiv : a = (n-t)/r := by
    apply Nat.div_eq_of_lt_le (by rw [Nat.mul_comm];omega) (by rw [Nat.mul_comm];omega) |>.symm
  have hlast := cmp (n-t-r*a) r le_rfl (by omega)
  have hh := prev.trans_le (endpoints hq hw hr ht (Nat.sub_le j 1 |>.trans hj.le))
  have h0 := (lt_max_iff.mp hh).resolve_right hlast.not_gt
  have e := hlast.trans_lt h0
  simp only [val,Nat.sub_zero,pow_zero,mul_one,one_mul,Nat.sub_self,
    show t+r*(a+1)-r = t+r*a by omega] at e
  rw [← mul_pow] at e
  have hlt := lt_of_pow_lt_pow_left₀ r (by have := S_pos hq (t+r*(a+1)) (a+1); positivity) e
  rw [show t+r*(a+1) = t+r*a+r by ring] at hlt
  have pos := sub_pos.mpr hlt
  rw [gap_formula hr] at pos
  exact ⟨hz,hdiv,pos_of_mul_pos_left pos (by positivity)⟩
end EF.Weighted
