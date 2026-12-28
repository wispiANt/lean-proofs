module

public import Joined.Location.LocationClippedValid

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- The cell projection bound for the reference also applies to any
normalized diffuse score on the same cells. -/
theorem location_clipped_threshold_projection {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0)) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, let S := locationClipped hs ε v
      let M := (univ : Row (S.N i))
      ∀ w : Fin (S.N i) → ℝ,
        (∑ x,w x) = 0 → (∑ x,S.coeff i x*w x) = 0 →
        vfac M (S.d i)*(∑ x,w x^2) ≤ 1 →
        (smean M (S.d i) (fun X => if 0 ≤ score (S.coeff i) X then score w X else 0))^2 ≤
          e*maxAbs (v i) := by
  let S := locationClipped hs ε v
  let M (i : ℕ) := (univ : Row (S.N i))
  let I (i : ℕ) (x : Fin (S.N i)) := cellIndex (locationCellWidth (s.params i) ε) x
  let B i := maxAbs (v i)
  have hD := (parameter_growth hs).2
  have hR := hs.2.1
  have hData : ∀ᶠ i in atTop, 0 < B i ∧ 2 ≤ S.d i ∧ 2 ≤ S.r i ∧
      (M i).card = S.r i*S.d i ∧ (∑ x ∈ M i, v i x) = 0 ∧
      (∑ x ∈ M i, v i x^2) = S.r i ∧
      (∀ x ∈ M i, |v i x| ≤ B i) ∧ (1:ℝ)/S.d i ≤ 1*(B i)^2 := by
    filter_upwards [hV,hD.eventually_ge_atTop 2,hR.eventually_ge_atTop 2] with i hi hd hr
    have h := homogeneous_max_energy (show 0 < S.r i by exact (by decide : 0 < 2).trans_le hr)
      (show 0 < S.d i by exact (by decide : 0 < 2).trans_le hd) (v i) hi.2.2.1
    refine ⟨h.1,hd,hr,by simp [M],hi.2.1,hi.2.2.1,?_,by rw [one_mul]; exact h.2⟩
    intro x _
    have hh : |v i x|.toNNReal ≤ univ.sup (fun y => |v i y|.toNNReal) :=
      le_sup (f := fun y => |v i y|.toNNReal) (mem_univ _)
    simpa only [B,maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hh
  have hCell : ∀ᶠ i in atTop, (∀ x ∈ M i, (ε/4)*(S.r i:ℝ) ≤
        (((M i).filter fun y => I i y = I i x).card:ℝ)) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, I i x = I i y → v i x = v i y) := by
    filter_upwards [hV,location_end_cells_geometry hs hCase ε hε hε₁] with i hi hg
    refine ⟨fun x _ => ?_,fun x _ y _ => hi.2.2.2 x y⟩
    have hh := (hg.2.2.2.2.2 x).1
    change (ε/4)*(S.r i:ℝ) ≤ _
    exact (le_of_eq (show (ε/4)*(S.r i:ℝ) = ε*(S.r i)/4 by ring)).trans hh
  intro e he
  have hBound := _root_.Location.cell_halfspace_projection_indexed M S.r S.d I v B
    (ε/4) 1 (by positivity) (by norm_num) hMax hData hCell e he
  filter_upwards [hBound,hData] with i hB hd
  dsimp only
  intro w hw hW hW₂
  let t := √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))
  have hSize : 1 < S.N i := by
    have hP := Nat.mul_le_mul_right (S.d i) hd.2.2.1
    have hD := hd.2.1
    change 1 < S.r i*S.d i
    omega
  have hT : 0 < t := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < S.N i-1 by omega))
    (by exact_mod_cast (show 0 < S.N i by omega)))
  have hC : S.coeff i = fun x => t*v i x := rfl
  have hVw : ∑ x, v i x*w x = 0 := by
    rw [hC] at hW
    simp only [mul_assoc,← mul_sum] at hW
    exact (mul_eq_zero.mp hW).resolve_left hT.ne'
  have hDir (X : Row (S.N i)) : (0 ≤ score (S.coeff i) X) ↔ (0 ≤ score (v i) X) := by
    have hScore : score (S.coeff i) X = t*score (v i) X := by
      rw [hC]
      change (∑ x ∈ X,t*v i x) = t*(∑ x ∈ X,v i x)
      exact (mul_sum X (v i) t).symm
    rw [hScore]
    exact mul_nonneg_iff_of_pos_left hT
  change (smean (M i) (S.d i) (fun X => if 0 ≤ score (S.coeff i) X then score w X else 0))^2 ≤ e*B i
  simp_rw [hDir]
  let C := {a : ℝ | ∃ w : Fin (S.N i) → ℝ,
    (∑ x ∈ M i,w x) = 0 ∧ (∑ x ∈ M i,v i x*w x) = 0 ∧
    vfac (M i) (S.d i)*(∑ x ∈ M i,w x^2) ≤ 1 ∧
    a = (smean (M i) (S.d i) (fun X => if 0 ≤ score (v i) X then score w X else 0))^2}
  have hNon : BddAbove C := by
    refine ⟨1,?_⟩
    rintro _ ⟨u,hu,_,hu₂,rfl⟩
    have hD' : S.d i ≤ (M i).card := by rw [hd.2.2.2.1]; exact Nat.le_mul_of_pos_left _ (by have := hd.2.2.1; omega)
    have h := smean_sq' hD' hu
    have hI (X : Row (S.N i)) :
        |(if 0 ≤ score (v i) X then score u X else 0)| ≤ |score u X| := by split <;> simp
    have hp (X : Row (S.N i)) :
        (if 0 ≤ score (v i) X then score u X else 0)^2 ≤ (score u X)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (hI X)
    have hh := smean_mono (M := M i) (k := S.d i) (fun X _ _ => hp X)
    let f (X : Row (S.N i)) := if 0 ≤ score (v i) X then score u X else 0
    have hCS := _root_.Location.smean_cauchy_schwarz (M i) (S.d i) hD' (fun _ => 1) f
    simp only [one_mul,one_pow,smean_const hD'] at hCS
    exact hCS.trans (hh.trans (h.trans_le hu₂))
  have hMem :
      (smean (M i) (S.d i) (fun X => if 0 ≤ score (v i) X then score w X else 0))^2 ∈ C :=
    ⟨w,hw,hVw,hW₂,rfl⟩
  exact (le_csSup hNon hMem).trans ((le_abs_self _).trans hB)


end Window.Location
