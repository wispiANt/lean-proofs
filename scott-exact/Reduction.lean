module

public import Linear
public import ExactHubs

@[expose] public section

open Finset TwoColours
noncomputable section
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def scale := Dsq H / H.card

def higher (s t : ℝ) :=
  errorTerm (evenPart r H) (oddPart r H) s (curve 0) (velocity 0) t -
    (3-r:ℝ) * area r H s t

def integrated :=
  (∫ t in (-1:ℝ)..0, higher r H (-1) t) + (∫ t in (0:ℝ)..1, higher r H 1 t)

def noise := ∑ x, |remainder r H (perturb x)|

theorem zero_midpoint (hu : ∀ e ∈ H, e.card = r) :
    midpoint r H 0 = 0 := by
  unfold midpoint evenPart
  simp_rw [mul_sub,mul_div_assoc',mul_add]
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,mean_count r H hu,mean_count r H hu,
    ← sum_mul,total_mass]
  simp

theorem common_necessary (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    (bad : ¬ Good r H) :
    scale H < 64 * 9^r * 4^r * integrated r H := by
  have h := necessary r H (by omega) hu hm bad 0 (by simp)
  rw [zero_midpoint r H hu,zero_add] at h
  let E := fun s => errorTerm (evenPart r H) (oddPart r H) s (curve 0) (velocity 0)
  have split (s a b : ℝ) : (∫ t in a..b, higher r H s t) =
      (∫ t in a..b, E s t) - (3-r:ℝ) * ∫ t in a..b, area r H s t := by
    have he : Continuous (E s) := by
      unfold E errorTerm correction mass speed atom curve velocity
      fun_prop
    have ha : Continuous (fun t => (3-r:ℝ)*area r H s t) := by
      unfold area common expect mass atom curve
      fun_prop
    unfold higher
    rw [intervalIntegral.integral_sub (he.intervalIntegrable a b) (ha.intervalIntegrable a b),
      intervalIntegral.integral_const_mul]
  have nn (s a b : ℝ) (hs : s = 1 ∨ s = -1) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      0 ≤ ∫ t in a..b, area r H s t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    apply sum_nonneg
    intro x _
    apply mul_nonneg
    · apply mass_nonneg
      intro i
      simpa [curve] using abs_le.mpr (And.intro (ha.trans ht.1) (ht.2.trans hb))
    simpa using test (oddPart r H x) s s hs
  have hn := nn (-1) (-1) 0 (.inr rfl) le_rfl (by norm_num) (by norm_num)
  have hp := nn 1 0 1 (.inl rfl) (by norm_num) le_rfl (by norm_num)
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hi : (∫ t in (0:ℝ)..1, area r H 1 t) < integrated r H := by
    unfold integrated
    rw [split,split]
    change 1 ≤ ((∫ t in (-1:ℝ)..0, E (-1) t) + (∫ t in (0:ℝ)..1, E 1 t))/2 at h
    linarith only [h,hn,mul_nonneg (sub_nonneg.mpr hr') (add_nonneg hn hp)]
  unfold scale
  apply (div_lt_iff₀ (by exact_mod_cast card_pos.mpr hm : (0:ℝ) < H.card)).mpr
  apply lt_of_le_of_lt (area_gain r H hu hm)
  rw [mul_right_comm _ (H.card:ℝ)]
  have := card_pos.mpr hm
  gcongr

/-- Two internal analytic proof obligations. These are not external inputs. -/
def NoiseBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Family I),
    (∀ e ∈ H, e.card = r) → H.Nonempty →
    noise r H ≤ (Fintype.card (Cube I):ℝ) * (C * scale H)

def HigherBound : Prop :=
  ∀ K : ℝ, 0 < K → ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Family I),
    (∀ e ∈ H, e.card = r) → H.Nonempty → Dsq H ≤ δ * H.card^2 →
    Wsq H ≤ K * scale H ^ 2 → 64 * 9^r * 4^r * integrated r H ≤ scale H

def AtRank : Prop :=
  ∃ M : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Family I),
    M ≤ H.card → (∀ e ∈ H, e.card = r) → Good r H

theorem reduction (hr : 4 ≤ r) (input : EqualSaving r)
    (noiseProof : NoiseBound r) (higherProof : HigherBound r) : AtRank r := by
  obtain ⟨C,hC,hN⟩ := noiseProof
  obtain ⟨δ,hδ,hB⟩ := higherProof (1024 * 9^r * C^2) (by positivity)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨M,hM⟩ := large hr input (δ/r) (by positivity)
  refine ⟨M+1,?_⟩
  intro I _ _ H hm hu
  have ne := card_pos.mp (show 0 < H.card by omega)
  by_contra bad
  have hd : Dsq H ≤ δ * H.card^2 := by
    have bound (i : I) : deg H i ≤ δ/r * H.card :=
      le_of_not_gt fun h => bad (hM I H (by omega) hu ⟨i,h⟩)
    calc
      _ ≤ ∑ i, δ/r * H.card * deg H i := by
        apply sum_le_sum
        intro i _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (bound i) (by unfold deg; positivity)
      _ ≤ δ/r * H.card * (r * (H.card:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (total_deg H hu _) (by positivity)
      _ = _ := by field_simp
  apply (common_necessary r H hr hu ne bad).not_ge
  apply hB I H hu ne hd
  let N : ℝ := Fintype.card (Cube I)
  apply (mul_le_mul_iff_right₀ (show 0 < N^2 by unfold N; positivity)).mp
  apply le_trans (pair_necessary r H (by omega) hu ne bad)
  have h := hN I H hu ne
  change 1024 * (9:ℝ)^r * noise r H ^ 2 ≤ _
  have hn : 0 ≤ noise r H := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ 1024 * 9^r * (N * (C * scale H)) ^ 2 := by gcongr
    _ = _ := by ring

end ExactSplit
