module
public import Critical.SteinComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

variable {v C a : ℝ}

theorem signed_error (s : Scale n u q h z) (l : v ≤ V q) (hv : 0 < v) (hh : |h| ≤ 1)
    (hp : 0 < h) (hz : |z| ≤ B) (c : 0 ≤ C) (f : Bound B C) (ha : |a| = 1) :
    a*(F n q u-target q h z)*(1+h*constant q z) ≤ 2*h^2*C*budget v := by
  have b : coord n u h q = -z := by rw [coord,← s.offset]; ring
  have m : Monotone (coord n u h) := fun _ _ le =>
    mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) le_rfl) hp.le
  have left := compare_interval s l hv hh hz c f ha (by norm_num : |(0:ℝ)| ≤ 1)
    le_rfl s.hq.1.le s.hq.2.le (fun x hx => ratio_bound _ ((m hx.2.le).trans
      (b.le.trans ((neg_le_abs _).trans hz))))
  have right := compare_interval s l hv hh hz c f ha (by norm_num : |(1:ℝ)| ≤ 1)
    s.hq.1.le s.hq.2.le le_rfl (fun x hx => ratio_right _
      ((neg_le_neg ((le_abs_self _).trans hz)).trans (b.ge.trans (m hx.1.le))))
  have v' := sub_pos.mpr s.hv
  have zero : F n 0 u = 1 := by
    simpa [F] using beta_split (q := 0) (by linarith [s.hu] : 0 < u+1) v'
  have one : F n 1 u = 0 := by simp [F,betaTail,v'.ne']
  have jump : flux n u h (proofFn q h z 0 C a) q = flux n u h (proofFn q h z 1 C a) q := by
    rw [flux,flux,b,proofFn,proofFn,sub_zero (target q h z),mul_assoc a,mul_assoc a,join]
  rw [Scale.flux_zero,zero,jump,rate] at left
  rw [s.flux_one,one,rate] at right
  have y : 0 ≤ h^2*C*budget v := by unfold budget; positivity
  linarith only [left,right,y]

theorem uniform_scaled (B : ℝ) (hv : 0 < v) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {n : ℕ} {u q h z : ℝ}, Scale n u q h z → v ≤ V q → 0 < h → h ≤ ε → |z| ≤ B →
        |F n q u - target q h z| ≤ C*h^2 := by
  obtain ⟨⟨D,d,w⟩,⟨C,c,f⟩⟩ := Growth.bounds B
  have r : 0 < budget v := by unfold budget; positivity
  refine ⟨4*C*budget v+1,min 1 (1/(2*(D+1))),by positivity,by positivity,?_⟩
  intro n u q h z s l hp he hz
  have hh : |h| ≤ 1 := (abs_of_pos hp).le.trans (he.trans (min_le_left _ _))
  have m : 0 ≤ ratio 0 B := div_nonneg (sub_nonneg.mpr (Phi_mem _).1.le) (phi_pos _).le
  have u' : |constant q z| ≤ D := by
    have b := w ⟨q,h,z,0,0,0,s.hq,hh,hz,by simpa using m,by norm_num⟩
    simpa only [pow_zero,mul_one] using b
  have k : 1/2 ≤ 1+h*constant q z := by
    have e := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp u').1 hp.le]
  have y : |F n q u-target q h z| * (1+h*constant q z) ≤ 2*h^2*C*budget v := by
    rcases le_total 0 (F n q u-target q h z) with t|t
    · rw [abs_of_nonneg t]
      simpa only [one_mul] using signed_error s l hv hh hp hz c f (abs_one (α := ℝ))
    rw [abs_of_nonpos t]
    simpa only [neg_one_mul] using signed_error s l hv hh hp hz c f (by norm_num : |(-1:ℝ)| = 1)
  linarith only [y,mul_le_mul_of_nonneg_left k (abs_nonneg (F n q u-target q h z)),sq_nonneg h]
end Critical.Edge
