module

public import FrameRows

@[expose] public section

/-! At index zero the ordinary coefficient is exactly one plus the
average of the geometric increments of the tail. This average decreases
with the trial count. The lower trial count alone gives an upper bound,
without separating two terms with opposite dependence on the rank. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace Box
variable {r L n : ℕ} {x : Box} {C : Clock r} {R dh m : ℝ → ℝ} {v y : ℝ}

private lemma increment (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (n:ℝ) * (y * (1-y)^n) ≤ Binomial.tail n 0 y := by
  have hd (k : ℕ) : Binomial.tail k 0 y = 1-(1-y)^k := by
    simp [Binomial.tail,Binomial.prob]
  rw [hd]
  have hp := hy.1
  have hq := sub_nonneg.mpr hy.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (1-y)^(n+1) ≤ (1-y)^n :=
      pow_le_pow_of_le_one hq (sub_le_self _ hp) (Nat.le_succ _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp)
      (Nat.cast_nonneg (α := ℝ) (n+1))).trans ?_
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith

lemma tail_average (hy : y ∈ Icc (0:ℝ) 1) (hL : 1 ≤ L) (hl : L ≤ n) :
    Binomial.tail n 0 y / n ≤ Binomial.tail L 0 y / L := by
  induction n, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine le_trans ?_ ih
    rw [Binomial.tail_step (by omega),div_le_div_iff₀ (by positivity) hp,
      Nat.cast_add,Nat.cast_one]
    simp only [Binomial.prob,pow_zero,Nat.sub_zero,Nat.choose_zero_right,
      Nat.cast_one,one_mul,mul_one]
    linarith only [increment hy n]

lemma M_zero (hr : 1 ≤ r-1) :
    singleM C m 0 v =
      scaleB C m 1 v * (1 + Binomial.tail (r-1) 0 (eta C v) / (↑(r-1:ℕ):ℝ)) := by
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have he : (r:ℝ) = (↑(r-1:ℕ):ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_add_cancel]
  rw [singleM,he]
  congr 1
  simp only [Binomial.tail,Binomial.prob,Nat.zero_add,Finset.sum_range_one,Nat.choose_zero_right,
    Nat.sub_zero,pow_zero,Nat.cast_one,mul_one,one_mul,← pow_succ',
    Nat.sub_add_cancel hr]
  field_simp
  ring

def diagZero (x : Box) (L prec : ℕ) :=
  x.bhi.mul ((Fr.nat 1).add ((Fr.tailHi L 0 prec x.hi).div (Fr.nat L)))

lemma diagZero_ok (e : x.Covers C R dh m v) (hL : 1 ≤ L) (hl : L ≤ r-1) (prec : ℕ) :
    singleM C m 0 v ≤ (x.diagZero L prec).val := by
  have hy : eta C v ∈ Icc (0:ℝ) 1 := ⟨x.lo.nn.trans e.y.1,e.y.2.trans e.top⟩
  have h := Fr.tailHi_ok prec (show 0 < L by omega) le_rfl hy.1 e.y.2 e.top
  rw [M_zero (hL.trans hl),diagZero,Fr.vmul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (x.blo.nn.trans e.scale.1))
    (mul_le_mul_of_nonneg_right e.scale.2 (Fr.nn _))
  rw [Fr.vadd,Fr.vdiv,Fr.vnat,Fr.vnat,Nat.cast_one]
  exact add_le_add le_rfl ((tail_average hy hL hl).trans
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))

end Box

namespace TransferCell
variable {r L H prec : ℕ} {C : Clock r} {R dh m : ℝ → ℝ} {u : Prices}
    {c : TransferCell} {w : Zero.Row}

theorem sharp_zero (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (pos : 0 < w.a) (ord : w.a ≤ w.b) (top : w.b < 1) (nn : 0 ≤ w.T)
    (lo : w.d ≤ c.dlo.val) (hi : c.dhi.val ≤ w.D)
    (hm : (c.band.box.diagZero L prec).val ≤ w.M)
    (ht : w.T ≤ (c.band.box.tZero H prec).val)
    (h : ∀ v ∈ Ioo w.a w.b, c.Covers C R dh m u v) :
    Zero.Covers C dh m w := by
  refine ⟨pos,ord,top,nn,?_⟩
  intro v hv
  have e := h v hv
  exact ⟨⟨lo.trans e.density.1,e.density.2.trans hi⟩,
    (Box.diagZero_ok e.band.cell hL hl prec).trans hm,
    ht.trans (Box.tZero_ok e.band.cell hu prec)⟩
end TransferCell
end TwoColours.Cells
