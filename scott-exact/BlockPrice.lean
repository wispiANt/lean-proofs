module

public import ClockExp
public import FiniteBlock

@[expose] public section

/-! Uniform price checks at the upper trial count. -/
open Real
namespace TwoColours.Cells
open Reduced

namespace Price

def entropy (H steps scale : ℕ) (odds g N L fee : Fr) : Bool :=
  (Fr.nat H).le N && ((Fr.nat H).mul odds).le N &&
    (Fr.nat 1).le L &&
    (Fr.nat 1).le (L.mul (Fr.expLo steps scale ((Fr.nat 1).add (N.mul g)) L)) &&
    (((Fr.nat 1).sub g).mul (N.div L)).le fee

variable {n H steps scale : ℕ} {ρ τ R : ℝ} {odds g N L fee : Fr}

theorem entropy_ok (hn : n ≤ H) (ho : ρ ≤ odds.val)
    (hg : g.val ≤ 1-τ) (hf : fee.val ≤ R)
    (ok : entropy H steps scale odds g N L fee = true) :
    Price n ρ τ R := by
  simp only [entropy,Bool.and_eq_true,Fr.vle,Fr.vmul,Fr.vdiv,Fr.vsub,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨hN,hρ⟩,hL⟩,he⟩,hc⟩ := ok
  have hl := zero_lt_one.trans_le hL
  have h : 1 ≤ L.val * exp (1+N.val*g.val-L.val) := by
    have := Fr.expLo_ok steps scale ((Fr.nat 1).add (N.mul g)) L
    rw [Fr.vadd,Fr.vnat,Nat.cast_one,Fr.vmul] at this
    exact he.trans (mul_le_mul_of_nonneg_left this hl.le)
  rw [← neg_sub L.val,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul,
    ← le_log_iff_exp_le hl] at h
  have hp := div_nonneg N.nn hl.le
  have hn' : (n:ℝ) ≤ H := by exact_mod_cast hn
  refine ⟨g.val,N.val/L.val,g.nn,hg,hp,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp).trans (hc.trans hf),
    Or.inr ⟨N.val,L.val,hn'.trans hN,?_,hL,by linarith,le_rfl⟩⟩
  exact (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hn' odds.nn).trans hρ)

def interpolate (l u A B g : Fr) :=
  (u.sub l).div (((u.sub g).div A).add ((g.sub l).div B))

def band (l u A B g fee : Fr) :=
  l.le g && g.le u && !(u.le l) && !(A.le (Fr.nat 0)) && !(B.le (Fr.nat 0)) &&
    (((Fr.nat 1).sub g).mul (interpolate l u A B g)).le fee

private lemma strict {x y : Fr} (h : (!x.le y) = true) : y.val < x.val := by
  rw [← not_le,← Fr.vle]
  cases e : x.le y <;> simp [e] at h ⊢

theorem band_ok {l u A B : Fr} (hn : n ≤ H) (hH : 0 < H) (ho : 0 < ρ)
    (hg : g.val ≤ 1-τ) (hf : fee.val ≤ R)
    (ha : FreeBound H ρ l.val A.val) (hb : FreeBound H ρ u.val B.val)
    (ok : band l u A B g fee = true) :
    Price n ρ τ R := by
  simp only [band,Bool.and_eq_true,Fr.vle,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨⟨hl,hu⟩,hl'⟩,hA⟩,hB⟩,hc⟩ := ok
  refine ⟨g.val,_,g.nn,hg,(interpolate l u A B g).nn,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Fr.nn _)).trans (hc.trans hf),
    Or.inl ⟨H,hn,?_⟩⟩
  simp only [interpolate,Fr.vsub,Fr.vdiv,Fr.vadd,
    max_eq_right (sub_nonneg.mpr (hl.trans hu)),max_eq_right (sub_nonneg.mpr hl),
    max_eq_right (sub_nonneg.mpr hu)]
  exact ha.interpolate hb hH ho l.nn hl hu (strict hl')
    (by simpa using strict hA) (by simpa using strict hB)

end Price
end TwoColours.Cells

namespace TwoColours.Cells.Price
open Reduced

/-- Test the entropy checker at a slack of order 1/r. -/
theorem near_center {n : ℕ} {ρ τ : ℝ} (hn : n ≤ 65534) (ho : ρ ≤ 1)
    (ht : τ ≤ 65533/65534) : Price n ρ τ (20829321/1000) := by
  refine entropy_ok (steps := 36) (scale := 2^88) (N := Fr.nat 65534)
    (L := Fr.frac 314619 100000) (odds := Fr.nat 1) (g := Fr.frac 1 65534)
    (fee := Fr.frac 20829321 1000) hn (by simpa using ho)
    (by norm_num [Fr.frac]; linarith) (by norm_num [Fr.frac]) ?_
  decide +kernel

end TwoColours.Cells.Price
