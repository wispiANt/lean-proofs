module

public import Joined.Location.Homogeneous
public import Joined.Location.MixtureProjection
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Bilinear polarization of the centered slice variance. -/
theorem centered_slice_pairing {L d : ℕ} (hd : d ≤ L) (v w : Fin L → ℝ)
    (hv : ∑ x, v x = 0) (hw : ∑ x, w x = 0) :
    expectation (slice L d) (fun X => score v X*score w X) =
      vfac (univ : Row L) d*(∑ x, v x*w x) := by
  let u (x : Fin L) := v x+w x
  have hu : ∑ x, u x = 0 := by
    have he : ∑ x, u x = (∑ x, v x)+(∑ x, w x) := sum_add_distrib
    rw [he,hv,hw,add_zero]
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  let M : Row L := univ
  let E := smean M d
  have hSum (X : Row L) : (∑ x ∈ X, u x)^2 =
      (∑ x ∈ X,v x)^2+(∑ x ∈ X,w x)^2+2*((∑ x ∈ X,v x)*(∑ x ∈ X,w x)) := by
    unfold u
    rw [sum_add_distrib]
    ring
  have hV := smean_sq' hd' hv
  have hW := smean_sq' hd' hw
  have hU := smean_sq' hd' hu
  simp_rw [hSum,smean_add,smean_mul_left,hV,hW] at hU
  rw [show (∑ x, u x^2) = (∑ x, v x^2)+(∑ x, w x^2)+2*(∑ x, v x*w x) by
    unfold u
    calc
      _ = ∑ x, (v x^2+w x^2+2*(v x*w x)) := sum_congr rfl (fun x _ => by ring)
      _ = _ := by simp only [sum_add_distrib,← mul_sum]] at hU
  have hExp : E (fun X => (∑ x ∈ X,v x)*(∑ x ∈ X,w x)) =
      expectation (slice L d) (fun X => score v X*score w X) := by
    rw [show E = smean (univ : Row L) d from rfl,smean_eq]
    simp only [score,expectation,slice,card_powersetCard]
  rw [← hExp]
  change E _ = _
  dsimp only [E,M] at hU ⊢
  linarith only [hU]

/-- The pointwise correlation estimate bounds the actual supremum in H. -/
theorem homogeneous_projection_of_correlations (s : HomogeneousSequence) (i : ℕ)
    (hd : 0 < s.d i) (hL : s.d i < s.N i) (hv : ∑ x, s.coeff i x = 0)
    (B : ℝ)
    (h : ∀ w : Fin (s.N i) → ℝ, (∑ x, w x) = 0 →
      (∑ x, s.coeff i x*w x) = 0 →
      vfac (univ : Row (s.N i)) (s.d i)*(∑ x, w x^2) ≤ 1 →
      (smean (univ : Row (s.N i)) (s.d i)
        (fun X => (s.test i X-(if 0 ≤ score (s.coeff i) X then 1 else 0))*score w X))^2 ≤ B) :
    s.projection i ≤ B := by
  let M : Row (s.N i) := univ
  have hd' : s.d i ≤ M.card := by simpa [M] using hL.le
  have hL' : s.d i < M.card := by simpa [M] using hL
  have hV := vfac_pos hd hL'
  have he (f : Test (s.N i)) : smean M (s.d i) f = s.average i f := by
    rw [smean_eq]
    simp only [M,HomogeneousSequence.average,expectation,slice,card_powersetCard]
  unfold HomogeneousSequence.projection
  apply csSup_le
  · refine ⟨0,(fun _ => 0),?_,?_,?_,?_⟩ <;>
      simp [HomogeneousSequence.average,expectation,score]
  · rintro _ ⟨w,hw,hCross,hVar,rfl⟩
    rw [← he] at hw hVar ⊢
    have hW := smean_linear hd' w
    change smean M (s.d i) (fun X => score w X) =
      (s.d i:ℝ)/M.card*(∑ x, w x) at hW
    rw [hw] at hW
    have hw₀ : ∑ x, w x = 0 := (mul_eq_zero.mp hW.symm).resolve_left
      (div_pos (by exact_mod_cast hd) (by exact_mod_cast hd.trans_le hd')).ne'
    have hVar' := smean_sq' hd' hw₀
    change smean M (s.d i) (fun X => (score w X)^2) =
      vfac M (s.d i)*(∑ x, w x^2) at hVar'
    rw [hVar'] at hVar
    have hCross' := centered_slice_pairing hL.le (s.coeff i) w hv hw₀
    have hQ : expectation (slice (s.N i) (s.d i)) (fun X => score (s.coeff i) X*score w X) = 0 := by
      have hh := hCross
      change expectation _ (fun X => score w X*score (s.coeff i) X) = 0 at hh
      simpa only [mul_comm (score w _)] using hh
    rw [hQ] at hCross'
    exact h w hw₀ ((mul_eq_zero.mp hCross'.symm).resolve_left hV.ne') hVar

end Window.Location

namespace Window.Location

open Finset LastTools

/-- The finite cell projection estimate bounds H's intrinsic budget.
The mean increment is evaluated only on the sampled slice. -/
theorem homogeneous_cell_budget (s : HomogeneousSequence) (i : ℕ)
    (hd : 0 < s.d i) (hL : s.d i < s.N i) (hDense : 2*s.d i ≤ s.N i)
    (cell : Fin (s.N i) → ℕ) (f : Test (s.N i)) (m E F : ℝ)
    (hm : 0 < m) (hE : 0 ≤ E)
    (hv : ∑ x, s.coeff i x = 0) (hv₂ : 0 < ∑ x, (s.coeff i x)^2)
    (hCell : ∀ x : Fin (s.N i), m ≤ vfac (univ : Row (s.N i)) (s.d i)*
      (((univ : Row (s.N i)).filter fun y => cell y = cell x).card : ℝ))
    (hConst : ∀ x y, cell x = cell y → s.coeff i x = s.coeff i y)
    (hInv : ∀ x y, cell x = cell y → ∀ X,
      s.test i (X.map (Equiv.swap x y).toEmbedding) = s.test i X)
    (hDiff : ∀ X ∈ slice (s.N i) (s.d i), 0 ≤ s.test i X-f X ∧ s.test i X-f X ≤ 1)
    (hLin : ∀ w : Fin (s.N i) → ℝ, (∑ x, w x) = 0 → (∑ x, s.coeff i x*w x) = 0 →
      vfac (univ : Row (s.N i)) (s.d i)*(∑ x, w x^2) ≤ 1 →
      (smean (univ : Row (s.N i)) (s.d i) (fun X => f X*score w X))^2 ≤ F)
    (hThresh : ∀ w : Fin (s.N i) → ℝ, (∑ x, w x) = 0 → (∑ x, s.coeff i x*w x) = 0 →
      vfac (univ : Row (s.N i)) (s.d i)*(∑ x, w x^2) ≤ 1 →
      (smean (univ : Row (s.N i)) (s.d i) (fun X => if 0 ≤ score (s.coeff i) X then score w X else 0))^2 ≤ E) :
    s.budget i ≤ s.tau i+2*F+4*E+
      4*(s.average i (s.test i)-s.average i f)^(3/2:ℝ)*(momC 4*(4+2/m))^(1/2:ℝ) := by
  let M : Row (s.N i) := univ
  let g₀ (X : Row (s.N i)) := if X.card = s.d i then s.test i X else 0
  let f₀ (X : Row (s.N i)) := if X.card = s.d i then f X else 0
  have hg₀ (X : Row (s.N i)) (hX : X.card = s.d i) : g₀ X = s.test i X := by simp [g₀,hX]
  have hf₀ (X : Row (s.N i)) (hX : X.card = s.d i) : f₀ X = f X := by simp [f₀,hX]
  have hInv₀ (x y : Fin (s.N i)) (hxy : cell x = cell y) (X : Row (s.N i)) :
      g₀ (X.map (Equiv.swap x y).toEmbedding) = g₀ X := by
    simp only [g₀,card_map,hInv x y hxy]
  have hD₀ (X : Row (s.N i)) : 0 ≤ g₀ X-f₀ X ∧ g₀ X-f₀ X ≤ 1 := by
    by_cases hX : X.card = s.d i
    · rw [hg₀ X hX,hf₀ X hX]
      exact hDiff X (mem_slice.mpr hX)
    · simp [g₀,f₀,hX]
  have hLin₀ (w : Fin (s.N i) → ℝ) (hw : ∑ x, w x = 0)
      (hW : ∑ x, s.coeff i x*w x = 0)
      (hW₂ : vfac M (s.d i)*(∑ x, w x^2) ≤ 1) :
      (smean M (s.d i) (fun X => f₀ X*score w X))^2 ≤ F := by
    have hEq : smean M (s.d i) (fun X => f₀ X*score w X) =
        smean M (s.d i) (fun X => f X*score w X) :=
      smean_congr (fun X _ hX => by rw [hf₀ X hX])
    rw [hEq]
    exact hLin w hw hW hW₂
  have hVol : smean M (s.d i) (fun X => g₀ X-f₀ X) =
      s.average i (s.test i)-s.average i f := by
    rw [smean_congr (fun X _ hX => by rw [hg₀ X hX,hf₀ X hX]),smean_sub]
    simp only [smean_eq,HomogeneousSequence.average,expectation,slice,card_powersetCard,M]
  have hh := _root_.Location.cell_mixture_projection_bound M (s.d i) hd
    (by simpa [M] using hL) (by simpa [M] using hDense) cell (s.coeff i) hv hv₂
    f₀ g₀ m E F hm hE (fun x _ => hCell x) (fun x _ y _ => hConst x y)
    (fun x _ y _ => hInv₀ x y) hD₀ hLin₀ hThresh
  have hProj := homogeneous_projection_of_correlations s i hd hL hv
    (2*F+4*E+4*(s.average i (s.test i)-s.average i f)^(3/2:ℝ)*(momC 4*(4+2/m))^(1/2:ℝ))
    (fun w hw hW hW₂ => by
      have hQ := hh w hw hW hW₂
      rw [hVol] at hQ
      convert hQ using 2
      exact smean_congr (fun X _ hX => by rw [hg₀ X hX]; rfl))
  unfold HomogeneousSequence.budget
  linarith only [hProj]

end Window.Location
