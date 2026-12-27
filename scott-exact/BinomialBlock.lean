module

public import PowerFloor
public import SixEnvelope

@[expose] public section

/-! Uniform enclosures for binomial masses on a rectangle of trial counts
and probabilities. Evaluate each tail only at the upper right corner. -/
open Set Finset
namespace TwoColours.Binomial

lemma tail_step {n j : ℕ} (hj : j < n) (y : ℝ) :
    tail (n+1) j y = tail n j y + y*prob n j y := by
  induction j with
  | zero =>
    simp [tail,prob,pow_succ]
    ring
  | succ j ih =>
    have h : prob (n+1) (j+1) y = y*prob n j y + (1-y)*prob n (j+1) y := by
      unfold prob
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,
        show n-j = n-(j+1)+1 by omega,pow_succ y,pow_succ (1-y)]
      ring
    specialize ih (by omega)
    unfold tail at ih ⊢
    rw [sum_range_succ,sum_range_succ (f := fun i => prob n i y) (n := j+1)]
    linarith

lemma tail_block {n N j : ℕ} {y z : ℝ} (hj : j < n) (hn : n ≤ N)
    (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    tail n j y ≤ tail N j z := by
  refine (Six.tail_mono hj (show y ∈ Icc (0:ℝ) 1 from ⟨hy,hyz.trans hz⟩)
    ⟨hy.trans hyz,hz⟩ hyz).trans ?_
  induction N, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ N h ih =>
    rw [tail_step (hj.trans_le h)]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg (hy.trans hyz) (nn _ _ ⟨hy.trans hyz,hz⟩)))

end TwoColours.Binomial

namespace TwoColours.Reduced.Fr

/-- Upper power on [0,1]. A zero reciprocal estimate falls back to one. -/
def upperPow (x : Fr) (m scale : ℕ) :=
  let y := x.inv.powFloor m scale
  if y.le (nat 0) then nat 1 else y.inv

theorem upperPow_ok {x : Fr} (hx : x.val ≤ 1) (m scale : ℕ) :
    x.val^m ≤ (x.upperPow m scale).val := by
  unfold upperPow
  dsimp only
  split
  · simpa only [vnat,Nat.cast_one] using pow_le_one₀ x.nn hx (n := m)
  next h =>
    simp only [vle,vnat,Nat.cast_zero,not_le] at h
    have hc := powFloor_le x.inv m scale
    rw [vinv,inv_pow] at hc
    rw [vinv]
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le h hc

def chooseFr (n j : ℕ) := nat (n.descFactorial j / j.factorial)

@[simp] lemma chooseFr_val (n j : ℕ) : (chooseFr n j).val = n.choose j := by
  rw [chooseFr,vnat,← Nat.choose_eq_descFactorial_div_factorial]

def massHi (n N j scale : ℕ) (lo hi : Fr) :=
  ((hi.pow j).mul (((nat 1).sub lo).upperPow (n-j) scale)).mul (chooseFr N j)

lemma massHi_ok {lo hi : Fr} {n m N : ℕ} {y : ℝ} (j scale : ℕ) (hn : n ≤ m)
    (hN : m ≤ N) (hl : lo.val ≤ y) (hu : y ≤ hi.val) (hh : y ≤ 1) :
    Binomial.prob m j y ≤ (massHi n N j scale lo hi).val := by
  have h0 := lo.nn.trans hl
  have h1 := sub_nonneg.mpr hh
  have hc : ((nat 1).sub lo).val = 1-lo.val := by
    simp [max_eq_right (sub_nonneg.mpr (hl.trans hh))]
  have hd := upperPow_ok (show ((nat 1).sub lo).val ≤ 1 by rw [hc]; linarith [lo.nn]) (n-j) scale
  rw [hc] at hd
  simp only [massHi,vmul,vpow,chooseFr_val,Binomial.prob]
  refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ h0 hu _) ?_ (by positivity)
    (pow_nonneg hi.nn _)) (by exact_mod_cast Nat.choose_le_choose j hN)
    (by positivity) (mul_nonneg (pow_nonneg hi.nn _) (Fr.nn _))
  exact (pow_le_pow_of_le_one h1 (sub_le_self _ h0) (Nat.sub_le_sub_right hn j)).trans
    ((pow_le_pow_left₀ h1 (sub_le_sub_left hl _) _).trans hd)

def massLo (n j scale : ℕ) (hi : Fr) :=
  ((hi.pow j).mul (((nat 1).sub hi).powFloor (n-j) scale)).mul (chooseFr n j)

lemma massLo_ok {hi : Fr} (hh : hi.val ≤ 1) (n j scale : ℕ) :
    (massLo n j scale hi).val ≤ Binomial.prob n j hi.val := by
  have he : ((nat 1).sub hi).val = 1-hi.val := by simp [max_eq_right (sub_nonneg.mpr hh)]
  have hb := powFloor_le ((nat 1).sub hi) (n-j) scale
  rw [he] at hb
  simp only [massLo,vmul,vpow,chooseFr_val,Binomial.prob]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg hi.nn _))
    (by positivity)

def cdfLo (n scale : ℕ) (hi : Fr) : ℕ → Fr
  | 0 => nat 0
  | j+1 => ((cdfLo n scale hi j).add (massLo n j scale hi)).roundDown scale

lemma cdfLo_ok {hi : Fr} (hh : hi.val ≤ 1) (n scale j : ℕ) :
    (cdfLo n scale hi j).val ≤ ∑ i ∈ range j, Binomial.prob n i hi.val := by
  induction j with
  | zero => simp [cdfLo]
  | succ j ih =>
    rw [cdfLo,sum_range_succ]
    apply (roundDown_le _ _).trans
    rw [vadd]
    exact add_le_add ih (massLo_ok hh _ _ _)

def tailHi (N j scale : ℕ) (hi : Fr) := (nat 1).sub (cdfLo N scale hi (j+1))

lemma tailHi_ok {n N j : ℕ} {y : ℝ} {hi : Fr} (scale : ℕ) (hj : j < n) (hn : n ≤ N)
    (hy : 0 ≤ y) (hyh : y ≤ hi.val) (hh : hi.val ≤ 1) :
    Binomial.tail n j y ≤ (tailHi N j scale hi).val := by
  apply (Binomial.tail_block hj hn hy hyh hh).trans
  rw [tailHi,vsub,vnat,Nat.cast_one,Binomial.tail]
  exact le_max_of_le_right (sub_le_sub_left (cdfLo_ok hh _ _ _) _)

end TwoColours.Reduced.Fr

namespace TwoColours.Reduced.Fr
/-- One kernel test across the full finite range with at least 28 trials. -/
theorem tail_pilot {n : ℕ} (hl : 28 ≤ n) (hu : n ≤ 65534)
    {y : ℝ} (hy : 0 ≤ y) (hh : y ≤ 5/65534) :
    Binomial.tail n 27 y ≤ 1/10000000000 := by
  let hi := (nat 5).div (nat 65534)
  have he : hi.val = 5/65534 := by norm_num [hi]
  refine (tailHi_ok (2^96) (by omega : 27 < n) hu hy (hh.trans_eq he.symm)
    (by rw [he]; norm_num)).trans ?_
  have hc : (tailHi 65534 27 (2^96) hi).le ((nat 1).div (nat 10000000000)) := by
    decide +kernel
  simpa only [vle,vdiv,vnat,Nat.cast_one,Nat.cast_ofNat] using hc

end TwoColours.Reduced.Fr
