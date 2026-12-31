module
public import AsymmetricCovering.PrefixFamily
public import AsymmetricCovering.SupportLabels
public import AsymmetricCovering.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Dimension and normalization for the finite outer construction. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section

def Realizes (R : ℕ) (d ε : ℝ) :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Finset (Finset D)),
    0 < Fintype.card D ∧ Prefix.norm A R = d ∧ Prefix.error A R ≤ ε

theorem scaled {D : Type} [Fintype D] [DecidableEq D] (A : Finset (Finset D))
    (R M h q E N : ℕ) (hM : 0 < M) (he : 0 < E) (hq : 4 ≤ q) (hh : 0 < h)
    (hm : Fintype.card D = M*E) (hg : N = h*q*E^R)
    (ha : A.card * N = 2 ^ Fintype.card D)
    (hb : (univ.filter (missed A R)).card * q * (q-1) ≤ 2 ^ Fintype.card D * (q+1)) :
    Realizes R ((M:ℝ)^R/(h*q:ℝ)) (4/(q:ℝ)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨D,inferInstance,inferInstance,A,hm.symm ▸ Nat.mul_pos hM he,?_,?_⟩
  · have heq : (A.card:ℝ) * N = 2 ^ Fintype.card D := by exact_mod_cast ha
    have hp : (0:ℝ) < A.card := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) N)
      rw [heq] at this
      exact (by positivity : (0:ℝ) < 2^Fintype.card D).not_ge this
    rw [Prefix.norm,← heq,hm,hg]
    push_cast
    rw [mul_pow]
    field_simp
  · have h : ((univ.filter (missed A R)).card:ℝ) * q * ((q:ℝ)-1) ≤
        2 ^ Fintype.card D * ((q:ℝ)+1) := by
      have h' := Nat.cast_le (α := ℝ) |>.mpr hb
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at h'
      exact h'
    rw [Prefix.error,div_le_div_iff₀ (by positivity) hq0]
    have h4 : (4:ℝ) ≤ q := by exact_mod_cast hq
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q-1 by linarith)
    exact h.trans (by nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^Fintype.card D by positivity) (show (0:ℝ) ≤ 3*q-5 by linarith)])

theorem dimensions (R q h : ℕ) (hr : 0 < R) :
    h * ((q*q)^h * q^((R-1)*(h*2)+1)) = h*q*((q*q)^h)^R := by
  rw [← sq,← pow_mul,← pow_mul,pow_succ,← mul_assoc (q^(2*h)),← pow_add]
  have e : 2*h+(R-1)*(h*2) = 2*h*R := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [e]
  ring

theorem abstract_fields (K : Type) [Field K] [Fintype K] (hk : ∀ x : K, x+x = 0)
    {R M q : ℕ} (hr : 0 < R) (hM : 0 < M) (hq : 4 ≤ q) (hc : Fintype.card K = q)
    (H W : Type) [AddCommGroup H] [Fintype H] [AddCommGroup W] [Module K W]
    [Fintype W] [Module.Finite K W] (hh : Fintype.card H = q^R)
    (h2 : ∀ h : H, h+h = 0) (hw : finrank K W = (R-1)*(Fintype.card H*2)+1)
    (hW : Fintype.card W = q^((R-1)*(q^R*2)+1))
    (u b : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (q:ℝ) + b ≤ meanBound M R (q^R))
    (hs : ((q^R : ℕ):ℝ) * Real.exp (M * u^2 - u*b) < 1) :
    Realizes R ((M:ℝ)^R / (((q^R : ℕ):ℝ)*q)) (4/(q:ℝ)) := by
  obtain ⟨a,S,ha,hd,hsize⟩ := labels (I := Fin M) (H := H) (J := Option K)
    hr (by rw [Fintype.card_option,hc]) u b hu hu'
    (by rwa [Fintype.card_fin,hh]) (by rwa [Fintype.card_fin,hh])
  obtain ⟨A,hA,hB⟩ := outer_matching S a ha hd hr hsize hw (hc.symm ▸ hq) hk
    h2
  rw [hc] at hB
  have hq0 : 0 < q := by omega
  let _ : DecidableEq (Fin M) := Classical.typeDecidableEq _
  refine scaled A R M (q^R) q ((q*q)^(q^R)) _ hM (by positivity) hq (by positivity) ?_ ?_ hA hB
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,hh,Fintype.card_prod,hc]
  · simp only [Fintype.card_prod,Fintype.card_fun,hh,hc,hW]
    exact dimensions _ _ _ hr

theorem fields (K : Type) [Field K] [Fintype K] (hk : ∀ x : K, x+x = 0)
    {R M q : ℕ} (hr : 0 < R) (hM : 0 < M) (hq : 4 ≤ q) (hc : Fintype.card K = q)
    (u b : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (q:ℝ) + b ≤ meanBound M R (q^R))
    (hs : ((q^R : ℕ):ℝ) * Real.exp (M * u^2 - u*b) < 1) :
    Realizes R ((M:ℝ)^R / (((q^R : ℕ):ℝ)*q)) (4/(q:ℝ)) := by
  let H := Fin R → K
  let W := Fin ((R-1)*(q^R*2)+1) → K
  have hh : Fintype.card H = q^R := by simp [H,hc]
  have hw : finrank K W = (R-1)*(Fintype.card H*2)+1 := by
    rw [hh]
    simp [W]
  exact abstract_fields K hk hr hM hq hc H W hh (fun f => funext fun i => hk (f i))
    hw (by simp [W,hc]) u b hu hu' hm hs

end
end AsymmetricCovering.Liu
