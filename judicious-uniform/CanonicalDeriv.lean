module

public import LargeInputs

@[expose] public section

open Set Real Filter Topology TwoColours
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b p : ℝ}

def den (r : ℕ) (a b p : ℝ) := ((b/(1-p))^r+a/b-1)/(a/b)
def Y (r : ℕ) (a b : ℝ) := potential r b (tilt0 r a b)

namespace Split
variable (s : Split a b)
include s

lemma den_pos (r : ℕ) (hp : p < 1) : 0 < den r a b p :=
  div_pos (by linarith [s.lo,pow_pos (div_pos s.hb (sub_pos.mpr hp)) r]) (div_pos s.ha s.hb)

lemma Y_eq (r : ℕ) (hp : p < 1) : Y r a b p = 1/den r a b p := by
  have hb := s.hb
  have hq := sub_pos.mpr hp
  unfold Y potential multiplier tilt0
  dsimp only
  change (b/(1-p))^r / den r a b p / _ * _ = _
  rw [div_pow]
  field_simp

lemma den_der (r : ℕ) (hp : p < 1) :
    HasDerivAt (den r a b) (coeff r a b p * den r a b p / (1-p)) p := by
  have hq := sub_pos.mpr hp
  have hb := s.hb
  have ht := div_pos s.ha s.hb
  have h := (hasDerivAt_id' p).const_sub 1
  have hw : HasDerivAt (fun v => b/(1-v)) ((b/(1-p))/(1-p)) p := by
    refine ((hasDerivAt_const p b).div h hq.ne').congr_deriv ?_
    field_simp
    ring
  have he : HasDerivAt (fun v => (b/(1-v))^r) (r*(b/(1-p))^r/(1-p)) p := by
    refine (hw.pow r).congr_deriv ?_
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  refine ((((he.add_const (a/b)).sub_const 1).div_const (a/b))).congr_deriv ?_
  change _ = ((r:ℝ)*((b/(1-p))^r/den r a b p)/(a/b))*den r a b p/(1-p)
  have hd := s.den_pos r hp
  field_simp

lemma Y_der (r : ℕ) (hp : p < 1) :
    HasDerivAt (Y r a b) (-(coeff r a b p * Y r a b p)/(1-p)) p := by
  have hd := s.den_pos r hp
  have hq := sub_pos.mpr hp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun v => (den r a b v)⁻¹)
  · refine ((s.den_der r hp).inv hd.ne').congr_deriv ?_
    rw [s.Y_eq r hp]
    field_simp
  · filter_upwards [gt_mem_nhds hp] with v hv
    rw [s.Y_eq r hv,one_div]

lemma Y_anti (r : ℕ) : AntitoneOn (Y r a b) (Ico 0 1) := by
  intro x hx y hy h
  rw [s.Y_eq r hx.2,s.Y_eq r hy.2]
  apply one_div_le_one_div_of_le (s.den_pos r hx.2)
  have h1 := div_le_div_of_nonneg_left s.hb.le (sub_pos.mpr hy.2) (sub_le_sub_left h 1)
  exact div_le_div_of_nonneg_right (sub_le_sub (add_le_add_left
    (pow_le_pow_left₀ (div_pos s.hb (sub_pos.mpr hx.2)).le h1 r) _) le_rfl) (div_pos s.ha s.hb).le

end Split
end AllColours.Large
