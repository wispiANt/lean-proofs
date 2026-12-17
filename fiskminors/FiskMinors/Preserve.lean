module
public import FiskMinors.Roots
public import FiskMinors.Ratio
public import FiskMinors.Lift
public import FiskMinors.Catalan
@[expose] public noncomputable section
open Polynomial
namespace Fisk

def Diag (u : ℕ → ℝ) := ∀ N : ℕ, 0 < N → ∀ n ≤ N, ∀ y : ℂ, 0 < y.re →
  moment u N ((X+C y)^n) ≠ 0

def adj (j : ℕ) : ℝ := if j = 0 then 1 else 0

theorem diag_adj : Diag (delta adj) := by
  intro N hN n _ y hy
  unfold adj
  rw [moment_delta_eq_catMoment N hN]
  exact catMoment_nonzero n y hy

theorem Diag.single {u : ℕ → ℝ} (h : Diag u) (hu : u 0 = 1) {f : P}
    (hf : f.IsNonposRealRooted) : (U u f).IsNonposRealRooted := by
  apply Away.nonpos
  · intro t ht
    obtain ⟨s,hs,hc,he⟩ := repr_prod hf
    let N := f.natDegree + 1
    have hn : (C f.leadingCoeff * (s.map fun a => X + C a).prod).natDegree ≤ N := by
      rw [← he]; exact Nat.le_succ _
    have hv := val_U_prod u N s f.leadingCoeff t hn
    rw [← he] at hv
    rw [hv]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hf.1.2.ne'))
      (factors_ne_zero _ N (h N (Nat.succ_pos _)) t ht s hs (by rw [hc]; exact Nat.le_succ _))
  · rw [← coeff_natDegree, natDegree_U hu, coeff_U_top hu]
    exact sq_pos_of_pos hf.1.2

theorem Diag.strict {u : ℕ → ℝ} (h : Diag u) (hu : u 0 = 1) : Singles u := by
  intro f hf
  apply good_of_nonpos (h.single hu hf.nonpos)
  rw [coeff_U_zero hu]
  exact sq_pos_of_pos (hf.1 _ (Nat.zero_le _))

theorem Diag.delete {u : ℕ → ℝ} (h : Diag u) {f p : P} {x : ℝ}
    (hf : f.IsNonposRealRooted) (he : f = (X-C x)*p) : Cert (U u p) (U u f) := by
  intro t ht
  obtain ⟨hx,hp,hd⟩ := del_props hf he
  obtain ⟨s,hs,hc,ep⟩ := repr_prod hp
  have ef : f = C p.leadingCoeff * (((-x) ::ₘ s).map fun a => X+C a).prod := by
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, ← ep, map_neg, ← sub_eq_add_neg, ← he]
  let N := f.natDegree
  have hn : s.card < N := by unfold N; omega
  have h1 := val_U_prod u N s p.leadingCoeff t (by rw [← ep, ← hc]; exact hn.le)
  have h2 := val_U_prod u N ((-x) ::ₘ s) p.leadingCoeff t (by rw [← ef])
  rw [← ep] at h1
  rw [← ef] at h2
  rw [h1,h2,mul_left_comm t, mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.1.2.ne'))]
  exact factors_ratio _ N (h N (by omega)) t ht s hs hn _ hx
end Fisk
