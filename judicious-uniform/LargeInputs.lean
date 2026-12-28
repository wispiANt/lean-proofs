module

public import Quadratic
public import LargeSlope

@[expose] public section

open Set TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b L : ℝ} {C : Clock r}

def edge (r : ℕ) (a b L : ℝ) := a+b/(r*L)

def slopes (C : Clock r) (a b L v : ℝ) :=
  let x := v*coeff r a b v/(1-v)
  if v < a then (r+x)/2 else if v < edge r a b L then x else
    x - (↑(r-1:ℕ):ℝ) + (↑(r-1:ℕ):ℝ)*v^(r-1)/C.β v

def rates (C : Clock r) (a b L : ℝ) : Rates where
  H := tilt0 r a b
  R := price C
  cut := a
  z := fun j p => if j ≤ 1 then 1-edge r a b L else 1-C.h p
  dh := fun v => if v < edge r a b L then 0 else 1
  dη := fun v => if v < edge r a b L then -(1-eta C v)/(1-v) else 0
  dY := fun v => -(coeff r a b v * potential r b (tilt0 r a b) v)/(1-v)

namespace Split
variable (s : Split a b) (hL : 32 ≤ L) (hr : L^2 = r)
include s hL hr

lemma endpoint : edge r a b L ≤ 67/100 := by
  have h : 1024 ≤ (r:ℝ) := by nlinarith
  have hl : 300 ≤ (r:ℝ)*L := by nlinarith
  have hx : b/(r*L) ≤ 1/300 := (div_le_iff₀ (by linarith : 0 < (r:ℝ)*L)).mpr
    (by linarith [s.sum,s.ha])
  unfold edge
  linarith [s.top]

omit hr in
lemma coeff_eta (hrk : 100 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1)
    (hh : C.h p = edge r a b L) : coeff r a b p * eta C p ≤ 9/10 := by
  have he := eta_flat C a b hL (by omega) s.hb s.sum hp hh
  have hl := one_div_le_one_div_of_le (by norm_num) hL
  have hb := s.hb
  have hq := sub_pos.mpr hp.2
  rcases le_total p a with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),mul_div_assoc] at he
    have hx := div_nonneg (sub_nonneg.mpr h) hb.le
    have hz := amortize hrk hx s.lo (le_trans he (add_le_add le_rfl hl))
    rw [show 1+(a-p)/b = (1-p)/b by field_simp; linarith [s.sum]] at hz
    suffices eq : coeff r a b p = r/(1+(a/b-1)*((1-p)/b)^r) by rwa [eq]
    have ht := div_pos s.ha hb
    have hd : 0 < (b/(1-p))^r+a/b-1 := by linarith [s.lo,pow_pos (div_pos hb hq) r]
    have ha : 0 < a/b-1 := by linarith [s.lo]
    unfold coeff tilt0
    dsimp only
    rw [show (1-p)/b = (b/(1-p))⁻¹ by rw [inv_div],inv_pow]
    have key (x t : ℝ) (hx : 0 < x) (ht : 0 < t) (hd : 0 < x+t-1) (ha : 0 < t-1) :
        r * (x / ((x+t-1)/t))/t = r/(1+(t-1)*x⁻¹) := by
      field_simp
      ring
    exact key _ _ (pow_pos (div_pos hb hq) r) ht hd ha
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_div,zero_add] at he
    have hη : 0 ≤ eta C p := div_nonneg (sub_nonneg.mpr (C.above _ hp)) hq.le
    exact (mul_le_mul_of_nonneg_right (s.coeff_bounds r hp).2 hη).trans
      (he.trans (hl.trans (by norm_num)))

theorem scalar (hc : C.τ = budget r a b)
    (hh : ∀ v ∈ Ioo (0:ℝ) 1, C.h v = max (edge r a b L) v)
    (sm : (rates C a b L).Smooth C b)
    (mass : Mass C (fun v => C.β v*slopes C a b L v/v))
    (hi : ∀ j < r-1, ∀ p ∈ Ioo (0:ℝ) 1,
      IntegrableOn (rate C (rates C a b L) b j p) (Icc 0 p)) : UnequalScalar r a b := by
  let D := rates C a b L
  have hl : 0 < L := by linarith
  have hb := s.hb
  have ha : a ≤ edge r a b L := le_add_of_nonneg_right (by positivity)
  have rk : 1024 ≤ r := by exact_mod_cast (show (1024:ℝ) ≤ r by nlinarith)
  have hflat : Flat C D a b L := by
    refine s.flat hL hr hc rfl rfl hh ?_
    intro p hp h k _ _
    have he : C.h p = edge r a b L := by
      rw [hh p hp] at h ⊢
      exact max_eq_left ((lt_max_iff.mp h).resolve_right (lt_irrefl p)).le
    simp [D,rates,he]
  have ht {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) := s.tilt_ok (D := D) hc rfl hp
  refine Profile.scalar (C := C) (D := D) (L := L) (m := slopes C a b L)
    ⟨hflat,s.endpoint hL hr,hh,sm,mass,?_,fun p hp => (ht hp).2.2,hi,?_,?_⟩
  · exact fun p hp => ⟨(ht hp).1,(ht hp).2.1,price_nn C hp,price_ceiling (by omega) hp⟩
  · intro v hv hv0
    change v < edge r a b L at hv0
    have hq := sub_pos.mpr hv.2
    have hn := (s.coeff_bounds r hv).1
    refine ⟨ite_eq_left hv0,?_,?_,(s.ratio_est (D := D) hc rfl hv).2.1,
      coeff r a b v,⟨hn,s.coeff_eta hL (by omega) hv ((hh v hv).trans (max_eq_left hv0.le))⟩,?_⟩
    · simp only [D,rates,ite_eq_left hv0]
      field_simp
    · unfold slopes
      dsimp only
      rw [ite_eq_left hv0]
      split
      · have := hv.1
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)
      next h =>
        have hv' := le_of_not_gt h
        have h1 := s.coeff_lower r hv hv'
        have h2 := mul_le_mul_of_nonneg_left (s.tilt_ge r hv hv') (by positivity : 0 ≤ (r:ℝ)*b)
        rw [le_div_iff₀ hq]
        nlinarith only [h1,h2,mul_le_mul_of_nonneg_left
          (show 1-v ≤ b by linarith [s.sum]) (Nat.cast_nonneg r),
          mul_nonneg (Nat.cast_nonneg r) hb.le]
    · change -(1-v)* (-(coeff r a b v * potential r b D.H v)/(1-v)) = _
      field_simp
  · intro v hv hv0
    change edge r a b L ≤ v at hv0
    have hn := not_lt.mpr hv0
    have hv' := ha.trans hv0
    have hq := sub_pos.mpr hv.2
    refine ⟨ite_eq_right hn,ite_eq_right hn,?_,?_,?_⟩
    · simp only [slopes,ite_eq_right (not_lt.mpr hv'),ite_eq_right hn]
      have h := s.high_slope hL hr hv hv0
      rw [mul_add,mul_sub,mul_div_cancel₀ _ hq.ne']
      have h0 := hv.1
      have h1 : 0 < C.β v := one_div_pos.mpr (C.bpos hv)
      exact le_trans (by linarith only [h]) (le_add_of_nonneg_right (by positivity))
    · simp only [D,rates,price,hh v hv,max_eq_right hv0,lt_self_iff_false,↓reduceIte]
    · intro p hp
      exact (s.tilt_le r ⟨hv.1.trans hp.1,hp.2⟩).trans
        (le_mul_of_one_le_right (by linarith [s.lo]) (s.tilt_ge r hv hv'))

end Split
end AllColours.Large

namespace AllColours
open Large

def ClockInputs (r : ℕ) (a b : ℝ) : Prop :=
  let L := Real.sqrt r
  ∃ C : Clock r, C.τ = budget r a b ∧
    (∀ v ∈ Ioo (0:ℝ) 1, C.h v = max (edge r a b L) v) ∧
    (rates C a b L).Smooth C b ∧
    Mass C (fun v => C.β v*slopes C a b L v/v) ∧
    ∀ j < r-1, ∀ p ∈ Ioo (0:ℝ) 1, IntegrableOn (rate C (rates C a b L) b j p) (Icc 0 p)

theorem of_clock_inputs
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 65536 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b)
    (large : ∀ r : ℕ, 65536 ≤ r → ∀ a b : ℝ, Large.Split a b → ClockInputs r a b) : Statement := by
  apply of_unequal_scalar equal
  intro r hr a b ha hb hab lo hi
  have s : Large.Split a b := ⟨ha,hb,hab,lo,hi⟩
  rcases lt_or_ge r 65536 with h|h
  · exact bounded r hr h a b s
  obtain ⟨C,hc,hh,sm,hm,hint⟩ := large r h a b s
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hl : 32 ≤ Real.sqrt r := by
    have hr' : (65536:ℝ) ≤ r := by exact_mod_cast h
    nlinarith [Real.sqrt_nonneg (r:ℝ)]
  exact s.scalar hl he hc hh sm hm hint

end AllColours
