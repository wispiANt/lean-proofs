module

public import Asymptotic
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! We use finite Euler approximants to log Γ. A vanishing cubic correction
controls the boundary term in the telescoping estimate for the fourth derivative. -/
noncomputable section
namespace Barvinok.Shape
open Real Real.BohrMollerup Finset Filter Set
open scoped Topology

def F (n : ℕ) (t : ℝ) := logGammaSeq (1+t) n - logGammaSeq 1 n - t^3/(6*(n+1:ℝ)^2)
def F₁ (n : ℕ) (t : ℝ) := log n - ∑ i ∈ range (n+1), 1/(1+t+(i:ℝ)) - t^2/(2*(n+1:ℝ)^2)
def F₂ (n : ℕ) (t : ℝ) := (∑ i ∈ range (n+1), 1/(1+t+(i:ℝ))^2) - t/(n+1:ℝ)^2
def F₃ (n : ℕ) (t : ℝ) := (∑ i ∈ range (n+1), -2/(1+t+(i:ℝ))^3) - 1/(n+1:ℝ)^2
def F₄ (n : ℕ) (t : ℝ) := ∑ i ∈ range (n+1), 6/(1+t+(i:ℝ))^4

variable (n : ℕ) {t : ℝ}

theorem d₁ (ht : 0 ≤ t) : HasDerivAt (F n) (F₁ n t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => log (1+u+i)) (1/(1+t+i)) t := by
    simpa using (((hasDerivAt_id' t).const_add 1).add_const (i:ℝ)).log (by positivity)
  unfold F F₁ logGammaSeq
  have a := ((((hasDerivAt_id' t).const_add 1).mul_const (log n)).add_const (log (Nat.factorial n))).sub
    (HasDerivAt.fun_sum (u := Finset.range (n+1)) fun i _ => h i)
  convert! (a.sub_const (logGammaSeq 1 n)).sub (((hasDerivAt_id' t).pow 3).div_const (6*(n+1:ℝ)^2)) using 1
  field_simp
  norm_num
  ring

theorem d₂ (ht : 0 ≤ t) : HasDerivAt (F₁ n) (F₂ n t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => 1/(1+u+i)) (-(1/(1+t+i)^2)) t := by
    simpa [neg_div, Pi.inv_def] using (((hasDerivAt_id' t).const_add 1).add_const (i:ℝ)).inv (by positivity)
  unfold F₁ F₂
  have a := (HasDerivAt.fun_sum (u := Finset.range (n+1)) fun i _ => h i).const_sub (log n)
  convert! a.sub (((hasDerivAt_id' t).pow 2).div_const (2*(n+1:ℝ)^2)) using 1
  simp only [sum_neg_distrib, neg_neg]
  field_simp
  ring

theorem d₃ (ht : 0 ≤ t) : HasDerivAt (F₂ n) (F₃ n t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => 1/(1+u+i)^2) (-2/(1+t+i)^3) t := by
    convert! (hasDerivAt_const t (1:ℝ)).div ((((hasDerivAt_id' t).const_add 1).add_const (i:ℝ)).pow 2)
      (by change (1+t+(i:ℝ))^2 ≠ 0; positivity) using 1
    norm_num
    field_simp
  exact (HasDerivAt.fun_sum (u := Finset.range (n+1)) fun i _ => h i).sub
    ((hasDerivAt_id' t).div_const _)

theorem d₄ (ht : 0 ≤ t) : HasDerivAt (F₃ n) (F₄ n t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => -2/(1+u+i)^3) (6/(1+t+i)^4) t := by
    convert! (hasDerivAt_const t (-2:ℝ)).div ((((hasDerivAt_id' t).const_add 1).add_const (i:ℝ)).pow 3)
      (by change (1+t+(i:ℝ))^3 ≠ 0; positivity) using 1
    norm_num
    field_simp
    ring
  exact (HasDerivAt.fun_sum (u := Finset.range (n+1)) fun i _ => h i).sub_const _

end Barvinok.Shape

namespace Barvinok.Shape
open Real Real.BohrMollerup Finset Filter Set
open scoped Topology
variable (n : ℕ) {t : ℝ}

private theorem telescoping_term {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    2 * (-2/a^3) + (a-m) * (6/a^4) ≤
      2*m/(a+1)^3 - 2*(m-1)/a^3 := by
  field_simp
  nlinarith [show 0 ≤ m*(6*a^2+8*a+3) by positivity]

theorem shape_bound (ht : 0 ≤ t) : 2 * F₃ n t + t * F₄ n t ≤ 0 := by
  let g (i : ℕ) := 2*i/(1+t+i)^3
  have hs (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
      2 * (-2/(1+t+i)^3) + t * (6/(1+t+i)^4) ≤ g (i+1) - g i := by
    have h := telescoping_term (a := 1+t+i) (m := i+1) (by positivity) (by positivity)
    rw [show 1+t+i-(i+1:ℝ) = t by ring, add_sub_cancel_right, add_assoc (1+t)] at h
    simpa only [g, Nat.cast_add, Nat.cast_one] using h
  have h := sum_le_sum hs
  rw [sum_range_sub, sum_add_distrib, ← mul_sum, ← mul_sum,
    show g 0 = 0 by simp [g], sub_zero] at h
  have e : g (n+1) ≤ 2 / (n+1:ℝ)^2 := by
    unfold g
    push_cast
    field_simp
    nlinarith [show 0 ≤ (1+t+(n+1:ℝ))^3 - (n+1:ℝ)^3 from
      sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) 3)]
  unfold F₃ F₄
  rw [show 2 / (n+1:ℝ)^2 = 2*(1/(n+1:ℝ)^2) by ring] at e
  linarith

def remainder (n : ℕ) (t : ℝ) :=
  t^3 * F₃ n t - t^2 * F₂ n t + 2*t * F₁ n t - 2 * F n t

theorem remainder_deriv (ht : 0 ≤ t) :
    HasDerivAt (remainder n) (t^2 * (2 * F₃ n t + t * F₄ n t)) t := by
  have h := hasDerivAt_id' t
  convert! ((((h.pow 3).mul (d₄ n ht)).sub ((h.pow 2).mul (d₃ n ht))).add
    ((h.const_mul 2).mul (d₂ n ht))).sub ((d₁ n ht).const_mul 2) using 1
  simp only [Pi.pow_apply]
  ring

theorem remainder_nonpos (ht : 0 ≤ t) : remainder n t ≤ 0 := by
  have h : AntitoneOn (remainder n) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x hx => (remainder_deriv n hx).continuousAt.continuousWithinAt)
      (fun x hx => (remainder_deriv n (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (shape_bound n (interior_subset hx)))
  have e : remainder n 0 = 0 := by simp [remainder,F]
  exact (h (le_refl (0:ℝ)) ht ht).trans_eq e
end Barvinok.Shape

namespace Barvinok.Shape
open Real Real.BohrMollerup Finset Filter Set
open scoped Topology
variable (n : ℕ) {t : ℝ}

def H (n : ℕ) (t : ℝ) := F₁ n t - F n t / t
def H₁ (n : ℕ) (t : ℝ) := F₂ n t - (F₁ n t * t - F n t)/t^2

theorem dH (ht : 0 < t) : HasDerivAt (H n) (H₁ n t) t := by
  convert! (d₂ n ht.le).sub ((d₁ n ht.le).div (hasDerivAt_id' t) ht.ne') using 1
  simp [H₁]

theorem dH₁ (ht : 0 < t) : HasDerivAt (H₁ n) (remainder n t / t^3) t := by
  have h := hasDerivAt_id' t
  convert! (d₃ n ht.le).sub ((((d₂ n ht.le).mul h).sub (d₁ n ht.le)).div
    (h.pow 2) (by change t^2 ≠ 0; positivity)) using 1
  simp only [remainder, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem concave_H : ConcaveOn ℝ (Ioi 0) (H n) :=
  concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
    (fun _ hx => (dH n hx).continuousAt.continuousWithinAt)
    (fun _ hx => (dH n (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (dH₁ n (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => div_nonpos_of_nonpos_of_nonneg
      (remainder_nonpos n (le_of_lt (mem_Ioi.mp (interior_subset hx))))
      (pow_nonneg (le_of_lt (mem_Ioi.mp (interior_subset hx))) _))

def perWeight (f : ℝ → ℝ) (x u : ℝ) := (x/u) * f (u/x)
def delta (f : ℝ → ℝ) (x y : ℝ) := (perWeight f x 1 - perWeight f x (1-y))/y

theorem dPW {u : ℝ} (hu : 0 < u) (ht : 0 < t) :
    HasDerivAt (fun z => perWeight (F n) z u) (-H n (u/t)/t) t := by
  have h := (hasDerivAt_const t u).div (hasDerivAt_id' t) ht.ne'
  convert! ((hasDerivAt_id' t).div_const u).mul
    ((d₁ n (div_pos hu ht).le).comp t h) using 1
  simp only [H, Function.comp_apply]
  field_simp
  ring

theorem dDelta {y : ℝ} (hy : y < 1) (ht : 0 < t) :
    HasDerivAt (fun z => delta (F n) z y)
      ((-H n (1/t)/t - -H n ((1-y)/t)/t)/y) t :=
  ((dPW n one_pos ht).sub (dPW n (sub_pos.mpr hy) ht)).div_const y

end Barvinok.Shape

namespace Barvinok.Shape
open Real Real.BohrMollerup Finset Filter Set
open scoped Topology
variable (n : ℕ) {x y t : ℝ}

theorem delta_anti (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    AntitoneOn (fun z => delta (F n) z y - delta (F n) z x) (Ioi 0) := by
  have h (z : ℝ) (hz : 0 < z) := (dDelta n hy hz).sub (dDelta n (hxy.trans_lt hy) hz)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h z (interior_subset hz)).hasDerivWithinAt) ?_
  intro z hz
  have hz' : 0 < z := interior_subset hz
  have hy' := hx.trans_le hxy
  have e := (concave_H n).2
    (show (1-y)/z ∈ Ioi (0:ℝ) from div_pos (sub_pos.mpr hy) hz')
    (show 1/z ∈ Ioi (0:ℝ) from div_pos one_pos hz')
    (div_pos hx hy').le (sub_nonneg.mpr ((div_le_one hy').mpr hxy))
    (by ring)
  simp only [smul_eq_mul] at e
  rw [show x/y * ((1-y)/z) + (1-x/y) * (1/z) = (1-x)/z by field_simp; ring] at e
  field_simp at e ⊢
  linarith

theorem limit_F (ht : 0 ≤ t) :
    Tendsto (fun n => F n t) atTop (𝓝 (log (Gamma (1+t)))) := by
  have h : Tendsto (fun n : ℕ => t^3 / (6*(n+1:ℝ)^2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply Tendsto.const_mul_atTop (by norm_num)
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa [F] using ((tendsto_log_gamma (show 0 < 1+t by linarith)).sub
    (tendsto_log_gamma one_pos)).sub h

def LG (t : ℝ) := log (Gamma (1+t))

theorem limit_delta (hx : 0 < x) (hy : y < 1) :
    Tendsto (fun n => delta (F n) x y) atTop (𝓝 (delta LG x y)) :=
  (((limit_F (div_pos one_pos hx).le).const_mul (x/1)).sub
    ((limit_F (div_pos (sub_pos.mpr hy) hx).le).const_mul (x/(1-y)))).div_const y

theorem pair_delta (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    delta LG x x + delta LG y y ≤ delta LG x y + delta LG y x := by
  apply le_of_tendsto_of_tendsto
    ((limit_delta hx hx').add (limit_delta hy hy'))
    ((limit_delta hx hy').add (limit_delta hy hx'))
  filter_upwards with m
  rcases le_total x y with h | h
  · linarith [delta_anti m hx h hy' hx hy h]
  · linarith [delta_anti m hy h hx' hy hx h]
end Barvinok.Shape
