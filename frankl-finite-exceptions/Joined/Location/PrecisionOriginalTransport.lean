module

public import Joined.Location.PrecisionBandGeometry
public import Joined.Location.PrecisionJointLaw
public import Joined.Location.PrecisionScoreCoupling

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- Transport a score along the cardinality equality of its two
explicit part lengths. -/
noncomputable def precisionCastCoefficients {L L' : ℕ} (e : L = L') (v : Fin L → ℝ) :
    Fin L' → ℝ :=
  cast (congrArg (fun n => Fin n → ℝ) e) v

theorem precision_cast_coefficients_mono {L L' : ℕ} (e : L = L') (v : Fin L → ℝ)
    (hv : Monotone v) : Monotone (precisionCastCoefficients e v) := by subst L'; exact hv

theorem precision_cast_coefficients_slope {L L' : ℕ} (e : L = L') (v : Fin L → ℝ) (m : ℕ) :
    precisionPartSlope m (precisionCastCoefficients e v) = precisionPartSlope m v := by subst L'; rfl

theorem precision_cast_coefficients_variance {L L' : ℕ} (e : L = L') (v : Fin L → ℝ) (m : ℕ) (r : ℝ) :
    precisionPartVariance m r (precisionCastCoefficients e v) = precisionPartVariance m r v := by subst L'; rfl

theorem precision_cast_coefficients_bound {L L' : ℕ} (e : L = L') (v : Fin L → ℝ)
    (B : ℝ) (hv : ∀ x, |v x| ≤ B) : ∀ x, |precisionCastCoefficients e v x| ≤ B := by subst L'; exact hv

theorem precision_coeff_le_maxAbs {n : ℕ} (v : Fin n → ℝ) (x : Fin n) : |v x| ≤ maxAbs v := by
  have h := le_sup (f := fun y => (|v y|).toNNReal) (mem_univ x)
  unfold maxAbs
  rw [← Real.coe_toNNReal _ (abs_nonneg _)]
  exact NNReal.coe_le_coe.mpr h

theorem precision_cast_witness_structure {a b : ℕ} (e : a = b) (q : PrecisionScore a) (m : ℕ) (r C : ℝ)
    (h : (∀ x y : Fin a, x ≤ y → (x.val < m ↔ y.val < m) → q.coeff x ≤ q.coeff y) ∧
      (∑ x ∈ initialSegment a m,q.coeff x) = 0 ∧ (∑ x ∈ (initialSegment a m)ᶜ,q.coeff x) = 0 ∧
      maxAbs q.coeff ≤ C ∧ |q.intercept| ≤ C ∧
      (∀ x y : Fin a, x.val < m → m ≤ y.val → q.coeff x-q.coeff y ≤ 1) ∧
      0 ≤ q.scale ∧ q.scale^2 = (∑ x,(q.coeff x)^2)/r) :
    let w := cast (congrArg PrecisionScore e) q
    (∀ x y : Fin b, x ≤ y → (x.val < m ↔ y.val < m) → w.coeff x ≤ w.coeff y) ∧
      (∑ x ∈ initialSegment b m,w.coeff x) = 0 ∧ (∑ x ∈ univ \ initialSegment b m,w.coeff x) = 0 ∧
      maxAbs w.coeff ≤ C ∧ |w.intercept| ≤ C ∧
      (∀ x y : Fin b, x.val < m → m ≤ y.val → w.coeff x-w.coeff y ≤ 1) ∧
      0 ≤ w.scale ∧ w.scale^2 = (∑ x,(w.coeff x)^2)/r := by
  subst b
  exact h

theorem precision_cast_witness_scale {a b : ℕ} (e : a = b) (q : PrecisionScore a) :
    (cast (congrArg PrecisionScore e) q).scale = q.scale := by subst b; rfl

noncomputable def precisionOriginalWitness (a : Parameters) (K h : ℕ) (v : Fin (a.r*a.d) → ℝ) :
    PrecisionScore a.n :=
  let b := Split.pure a K
  let b' := Split.pure (auxiliaryParameters a h) K
  if hm : b.m ≤ a.n then
    if hm' : b'.m ≤ a.r*a.d then
      if hi : 0 < b'.m then
        if ho : 0 < b'.N then
          let u := precisionCastCoefficients (Nat.add_sub_of_le hm').symm v
          let q := precisionRescaledWitness (m := b.m) (N := b.N) hi ho u a.r (((a.t-h:ℕ):ℝ)/a.r)
          cast (congrArg PrecisionScore (Nat.add_sub_of_le hm)) q
        else ⟨fun _ => 0,0,0⟩
      else ⟨fun _ => 0,0,0⟩
    else ⟨fun _ => 0,0,0⟩
  else ⟨fun _ => 0,0,0⟩

theorem precision_original_witness_eq (a : Parameters) (K h : ℕ) (v : Fin (a.r*a.d) → ℝ)
    (hm : (Split.pure a K).m ≤ a.n) (hm' : (Split.pure (auxiliaryParameters a h) K).m ≤ a.r*a.d)
    (hi : 0 < (Split.pure (auxiliaryParameters a h) K).m)
    (ho : 0 < (Split.pure (auxiliaryParameters a h) K).N) :
    let u := precisionCastCoefficients (Nat.add_sub_of_le hm').symm v
    let q := precisionRescaledWitness (m := (Split.pure a K).m) (N := (Split.pure a K).N)
      hi ho u a.r (((a.t-h:ℕ):ℝ)/a.r)
    precisionOriginalWitness a K h v = cast (congrArg PrecisionScore (Nat.add_sub_of_le hm)) q := by
  unfold precisionOriginalWitness
  rw [dite_eq_left hm,dite_eq_left hm',dite_eq_left hi,dite_eq_left ho]

set_option maxHeartbeats 1300000 in
/-- The mesh witness has the required structure and comparable
precision scale on the actual original dimensions. -/
theorem precision_original_witness_properties (a : Parameters) (K h : ℕ) (v : Fin (a.r*a.d) → ℝ)
    (hv : Monotone v) (hK : 0 < K) (hr : 0 < a.r) (B : ℝ) (hB : 0 < B)
    (hm : (Split.pure a K).m ≤ a.n)
    (hm' : (Split.pure (auxiliaryParameters a h) K).m ≤ a.r*a.d)
    (hi : 0 < (Split.pure (auxiliaryParameters a h) K).m) (ho : 0 < (Split.pure a K).N)
    (hMesh : let b := Split.pure a K; let b' := Split.pure (auxiliaryParameters a h) K
      b'.m ≤ b.m ∧ b.N ≤ b'.N ∧ ((b.m-b'.m:ℕ):ℝ)/b'.m ≤ 1/48 ∧ ((b'.N-b.N:ℕ):ℝ)/b.N ≤ 1/48)
    (hV : let b' := Split.pure (auxiliaryParameters a h) K
      maxAbs v ≤ B/b'.P ∧ (1/2:ℝ)/b'.P ≤ precisionPartSlope b'.m v ∧
      precisionPartSlope b'.m v ≤ 2/b'.P)
    (hh : (((a.t-h:ℕ):ℝ)/a.r) ≤ 2) :
    let b := Split.pure a K
    let b' := Split.pure (auxiliaryParameters a h) K
    let w := precisionOriginalWitness a K h v
    let V := precisionPartVariance b'.m a.r v
    let C := 4*B+2
    ((∀ x y : Fin a.n, x ≤ y → (x.val < b.m ↔ y.val < b.m) → w.coeff x ≤ w.coeff y) ∧
      (∑ x ∈ initialSegment a.n b.m,w.coeff x) = 0 ∧ (∑ x ∈ univ \ initialSegment a.n b.m,w.coeff x) = 0 ∧
      maxAbs w.coeff ≤ C ∧ |w.intercept| ≤ C ∧
      (∀ x y : Fin a.n, x.val < b.m → b.m ≤ y.val → w.coeff x-w.coeff y ≤ 1) ∧
      0 ≤ w.scale ∧ w.scale^2 = (∑ x,(w.coeff x)^2)/(a.r:ℝ)) ∧
    V/32 ≤ w.scale^2/(K:ℝ) ∧ w.scale^2/(K:ℝ) ≤ 32*V := by
  intro b b' w V C
  let P := b.P
  let h₀ := (((a.t-h:ℕ):ℝ)/a.r)
  let u := precisionCastCoefficients (Nat.add_sub_of_le hm').symm v
  let q := precisionRescaledWitness (m := b.m) (N := b.N) hi (ho.trans_le hMesh.2.1) u a.r h₀
  let D := precisionPartSlope b'.m u
  have hp : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hPk : P^2 = (K:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have hDe : D = precisionPartSlope b'.m v := precision_cast_coefficients_slope _ _ _
  have hD₁ : (1/2:ℝ)/P ≤ D := by rw [hDe]; exact hV.2.1
  have hD₂ : D ≤ 2/P := by rw [hDe]; exact hV.2.2
  have hD : 0 < D := (div_pos (by norm_num) hp).trans_le hD₁
  have hu : Monotone u := precision_cast_coefficients_mono (Nat.add_sub_of_le hm').symm v hv
  have hMax := precision_cast_coefficients_bound (Nat.add_sub_of_le hm').symm v (B/P)
    (fun x => (precision_coeff_le_maxAbs v x).trans hV.1)
  have hw : w = cast (congrArg PrecisionScore (Nat.add_sub_of_le hm)) q :=
    precision_original_witness_eq a K h v hm hm' hi (ho.trans_le hMesh.2.1)
  rw [hw]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
    precision_rescaled_witness_properties hi hMesh.1 ho hMesh.2.1 u hu (B/P) a.r h₀
      (div_nonneg hB.le hp.le) hr' hMax hD
  have hBound : 2*(B/P)/D ≤ 4*B := by
    apply (div_le_iff₀ hD).2
    have h := mul_le_mul_of_nonneg_left hD₁ (show 0 ≤ 4*B by positivity)
    exact (show 2*(B/P) = (4*B)*((1/2:ℝ)/P) by ring).le.trans h
  have hh₀ : |h₀| ≤ C := by
    rw [abs_of_nonneg (by unfold h₀; positivity)]
    exact hh.trans (by unfold C; linarith only [hB])
  refine ⟨precision_cast_witness_structure (Nat.add_sub_of_le hm) q b.m a.r C
    ⟨h1,h2,h3,h4.trans (hBound.trans (by unfold C; linarith)),h5.symm ▸ hh₀,h6,h7,h8⟩,?_⟩
  change V/32 ≤ (cast (congrArg PrecisionScore (Nat.add_sub_of_le hm)) q).scale^2/(K:ℝ) ∧
    (cast (congrArg PrecisionScore (Nat.add_sub_of_le hm)) q).scale^2/(K:ℝ) ≤ 32*V
  rw [precision_cast_witness_scale (Nat.add_sub_of_le hm) q]
  have hEnergy := precision_rescaled_energy hi hMesh.1 ho hMesh.2.1 u hu hMesh.2.2 a.r h₀ hr' hD
  have hE : V/8 ≤ D^2*q.scale^2 ∧ D^2*q.scale^2 ≤ 8*V := by
    have hVe : precisionPartVariance b'.m (a.r:ℝ) u = V := precision_cast_coefficients_variance _ _ _ _
    change precisionPartVariance b'.m (a.r:ℝ) u / 8 ≤ D^2*q.scale^2 ∧
      D^2*q.scale^2 ≤ 8*precisionPartVariance b'.m (a.r:ℝ) u at hEnergy
    rwa [hVe] at hEnergy
  have hLo : (1/2:ℝ) ≤ D*P := (div_le_iff₀ hp).mp hD₁
  have hHi : D*P ≤ 2 := (le_div_iff₀ hp).mp hD₂
  have hLo' : (1/4:ℝ) ≤ D^2*(K:ℝ) := by
    rw [← hPk,← mul_pow]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hLo 2]
  have hHi' : D^2*(K:ℝ) ≤ 4 := by
    rw [← hPk,← mul_pow]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hD.le hp.le) hHi 2]
  have hNon : 0 ≤ q.scale^2/(K:ℝ) := by positivity
  have he : D^2*(K:ℝ)*(q.scale^2/(K:ℝ)) = D^2*q.scale^2 := by
    have hKr : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  have hA := mul_le_mul_of_nonneg_right hHi' hNon
  have hB := mul_le_mul_of_nonneg_right hLo' hNon
  rw [he] at hA hB
  constructor <;> linarith only [hE.1,hE.2,hA,hB]

end Window.Location
