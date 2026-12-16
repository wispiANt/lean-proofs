module

public import Duchi.Templates

@[expose] public section

noncomputable section
namespace Duchi
open scoped RealInnerProductSpace

def cycle (s t : ℝ) : Fin 4 → Plane :=
  ![vec 1 0, vec t s, vec 0 1, vec (-s) t]
def overlaps (s t : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1,t,0,s],![t,1,s,0],![0,s,1,t],![s,0,t,1]]
def cycleCert (s t : ℝ) : Bounds :=
  ⟨![t,t^2,t,t^2,t^3,t^2,t],![t*s,t^2*s,t*s,0,t^2*s,t*s],t^2*s⟩

variable {s t : ℝ}
lemma vecUnit {x y : ℝ} (h : x*x+y*y = 1) : ‖vec x y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,dot,h,one_pow]

lemma cycleUnit (e : t^2 = 1-s^2) (i : Fin 4) : ‖cycle s t i‖ = 1 := by
  fin_cases i <;> simp [cycle] <;> apply vecUnit <;> nlinarith

lemma cycleDot (sp : 0 < s) (tp : 0 < t) (e : t^2 = 1-s^2) (i j : Fin 4) :
    |⟪cycle s t i,cycle s t j⟫| = overlaps s t i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle,overlaps,dot,abs_of_pos sp,abs_of_pos tp,
      show t*t+s*s = 1 by nlinarith, show s*s+t*t = 1 by nlinarith,
      show -(s*t)+t*s = 0 by ring, show -(t*s)+s*t = 0 by ring] <;>
    left <;> apply vecUnit <;> nlinarith

set_option maxHeartbeats 3000000 in
lemma cycleTemplate (sp : 0 < s) (tp : 0 < t) (st : s ≤ t) (e : t^2 = 1-s^2) :
    Template (cycle s t) (fun _ => 1) (cycleCert s t) where
  unit := cycleUnit e
  wt _ := ⟨zero_le_one,le_rfl⟩
  pp i := by fin_cases i <;> simp [cycleCert] <;> positivity
  tp i := by fin_cases i <;> simp [cycleCert] <;> positivity
  dp := by unfold cycleCert; simp; positivity
  two i j h := by
    have sq := pow_le_pow_left₀ sp.le st 2
    have cu := pow_le_pow_left₀ sp.le st 3
    simp only [Two,Q,cycleDot sp tp e,one_mul,mul_one]
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      (norm_num [overlaps,cycleCert]; (repeat' constructor) <;> first | positivity | linarith)
  three i j k h g r := by
    have q := mul_le_mul_of_nonneg_left st (mul_pos sp tp).le
    simp only [Three,Q,cycleDot sp tp e,one_mul,mul_one]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (h rfl).elim | exact (g rfl).elim | exact (r rfl).elim |
        (norm_num [overlaps,cycleCert]; (repeat' constructor) <;> first | positivity | linarith)
  four := by
    simp only [Q,cycleDot sp tp e]
    norm_num [overlaps,cycleCert]
    exact le_of_eq (by ring)

end Duchi
