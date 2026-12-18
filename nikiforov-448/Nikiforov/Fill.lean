module

public import Nikiforov.Entries
public import Nikiforov.Lower
public import Nikiforov.Radius

public section
open Finset SimpleGraph Nikiforov.Balanced
open scoped Classical
namespace Nikiforov.Completion
variable {n r : ℕ} {q : ℝ}

theorem rounding_parameter (hr : 3 ≤ r) (hn : r ≤ n) {j : ℝ} (he : j+3 = r) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1/(j+4)^2 ∧ w*(n:ℝ)^2 = if r=n then 0 else 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases h : r=n
  · exact ⟨0,le_rfl,by positivity,by simp [h]⟩
  have hl : (r:ℝ)+1 ≤ n := by exact_mod_cast (show r+1 ≤ n by omega)
  refine ⟨1/(n:ℝ)^2,by positivity,?_,by rw [ite_eq_right h,div_mul_cancel₀ _ (by positivity)]⟩
  have hj : 0 ≤ j := by linarith [show (3:ℝ) ≤ r by exact_mod_cast hr]
  have : j+4 ≤ n := by linarith
  gcongr

theorem dense (hr : 3 ≤ r) (hn : r ≤ n) (hq : 0 < q) (hu : q < 1)
    {G : SimpleGraph (Fin n)} {c : Fin n → Fin r} (h : G < complete c)
    (ht : energy (2+q) (turanGraph n r) ≤ energy (2+q) G)
    (hz : ∀ i, 0 < sizes c i) {k : Fin r} (hk : 0 < lam (sizes c) k) :
    total (fun i => sizes c i/lam (sizes c) k) ≤ base r+1/5 := by
  let j := (r:ℝ)-3
  let b := (j+2)/(j+3)
  let d := 5*(j+2)/(6*j+17)
  have hj : 0 ≤ j := sub_nonneg.mpr (by exact_mod_cast hr)
  have he : j+3 = r := sub_add_cancel _ _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨w,hw,hw',hw''⟩ := rounding_parameter hr hn he
  have hd : 0 < d := by unfold d; positivity
  have hd' : base r+1/5 = 1/d := by
    rw [base,← he,show j+3-1 = j+2 by ring]
    unfold d
    field_simp
    ring
  rw [total,← sum_div,sum_sizes,hd',div_le_div_iff₀ hk hd,one_mul]
  by_contra! hl
  have H := (lower hr hn hj he (show b = _ from rfl) hq hu hw hw' hw'').trans ht
  have U := upper hn hn' hq h hz hk hd hl.le (hw''.trans_le (by split <;> norm_num))
  exact (mul_lt_mul_of_pos_left (Density.real_gap hj hw hw' (show b = _ from rfl)
    (show d = _ from rfl) hq hu) (Real.rpow_pos_of_pos hn' (2+q))).not_ge (H.trans U)

theorem fill (hr : 3 ≤ r) (hn : r ≤ n) {p : ℝ} (hp : 2 < p) (hl : p < 3) :
    CompletionStep n r p := by
  let q := p-2
  have hq : 0 < q := sub_pos.mpr hp
  have hu : q < 1 := by unfold q; linarith
  rw [show p = 2+q by unfold q; ring]
  intro G c hc h ht
  have hz (a) : 0 < sizes c a := by
    obtain ⟨i,rfl⟩ := hc a
    exact size_pos c i
  obtain ⟨k,hk⟩ := positive (by omega) hz
  obtain ⟨j,hj⟩ := normalize hr hz hk
  exact strict_of_entry h hq hu hk (entries c hk (fun i => (mul_div_cancel₀ _ hk.ne').symm)
    hj (dense hr hn hq hu h ht hz hk) hq hu)

end Nikiforov.Completion
