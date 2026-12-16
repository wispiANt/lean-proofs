module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import EMC.SpectralMixed

@[expose] public section


open MeasureTheory Finset EMC
namespace EK.Shadow
noncomputable section

/-! Layer-cake dual of the transport argument. A cut is tested at each
threshold and then integrated. This bypasses constructing a flow. -/

def cut (v t : ℝ) : ℝ := (Set.Ioc 0 v).indicator (1 : ℝ → ℝ) t

theorem cut_integrable (v : ℝ) : Integrable (cut v) := by
  refine (integrable_indicator_iff measurableSet_Ioc).mpr ?_
  exact integrableOn_const (by simp [Real.volume_Ioc])

theorem integral_cut {v : ℝ} (hv : 0 ≤ v) : (∫ t, cut v t) = v := by
  unfold cut
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, max_eq_left hv]

universe u
variable {α β : Type u}

def level (A : Finset α) (f : α → ℝ) (t : ℝ) := avg A fun x => cut (f x) t

theorem level_integrable (A : Finset α) (f : α → ℝ) : Integrable (level A f) :=
  (integrable_finsetSum A (f := fun x => cut (f x))
    (fun x _ => cut_integrable (f x))).div_const (A.card : ℝ)

theorem integral_level (A : Finset α) {f : α → ℝ} (hf : ∀ x ∈ A, 0 ≤ f x) :
    (∫ t, level A f t) = avg A f := by
  unfold level avg
  rw [integral_div, integral_finsetSum A (f := fun x => cut (f x))
    (fun x _ => cut_integrable (f x))]
  exact congrArg (fun r : ℝ => r / A.card) (sum_congr rfl fun x hx => integral_cut (hf x hx))

theorem layer_cake (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ x ∈ A, f x ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ y ∈ B, g y ∈ Set.Icc (0 : ℝ) 1)
    {r d : ℝ} (hc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, r * level A f t - level B g t ≤ d) :
    r * avg A f - avg B g ≤ d := by
  have hi := (level_integrable A f).const_mul r
  have hj := level_integrable B g
  have h := integral_mono (hi.sub hj) ((cut_integrable 1).const_mul d) (by
    intro t
    change r * level A f t - level B g t ≤ d * cut 1 t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [cut, Set.indicator_of_mem ht, Pi.one_apply, mul_one] using hc t ht
    have hz {γ : Type u} (C : Finset γ) (u : γ → ℝ)
        (hu : ∀ x ∈ C, u x ∈ Set.Icc (0 : ℝ) 1) : level C u t = 0 := by
      unfold level avg
      rw [sum_eq_zero, zero_div]
      intro x hx
      exact Set.indicator_of_notMem (fun h => ht ⟨h.1, h.2.trans (hu x hx).2⟩) _
    rw [hz A f hf, hz B g hg, cut, Set.indicator_of_notMem ht]
    simp)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, integral_cut zero_le_one,
    mul_one, integral_level A (fun x hx => (hf x hx).1),
    integral_level B (fun y hy => (hg y hy).1)] at h
  exact h

variable [DecidableEq α]

def upper (B S : Finset (Finset α)) :=
  B.filter fun X => ∃ Z ∈ S, Z ⊆ X

/-- The two lower bounds for shadow density from the real-binomial estimate. -/
def Expansion (A B F : Finset (Finset α)) (r p : ℝ) : Prop :=
  ∀ S ⊆ A ∩ F, min (r * avg A (ind S)) (avg A (ind S) + (r - 1)*p) ≤
    avg B (ind (upper B S))

theorem transport (A B F : Finset (Finset α)) {r p : ℝ} (hr : 1 ≤ r)
    (hex : Expansion A B F r p) (w Y : Finset α → ℝ)
    (hw : ∀ Z ∈ A, 0 ≤ w Z) (hy : ∀ X ∈ B, 0 ≤ Y X)
    (hedge : ∀ Z ∈ A, Z ∈ F → ∀ X ∈ B, Z ⊆ X → 1 - w Z ≤ Y X) :
    min (r * avg A (ind F)) (avg A (ind F) + (r-1)*p) ≤ avg B Y + r * avg A w := by
  let f := fun Z => max 0 (ind F Z - w Z)
  let g := fun X => min 1 (Y X)
  have hf (Z) (hz : Z ∈ A) : f Z ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact (sub_le_self _ (hw Z hz)).trans (by unfold ind; split <;> norm_num)
  have hg (X) (hx : X ∈ B) : g X ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (hy X hx), min_le_left _ _⟩
  let c := avg A (ind F)
  let M := min (r*c) (c + (r-1)*p)
  have hi : r * avg A f - avg B g ≤ r*c - M := by
    apply layer_cake A B f g hf hg
    intro t ht
    let S := A.filter fun Z => t ≤ f Z
    have hs : S ⊆ A ∩ F := by
      intro Z hz
      obtain ⟨ha, h⟩ := mem_filter.mp hz
      refine mem_inter.mpr ⟨ha, ?_⟩
      by_contra hn
      have h0 : f Z ≤ 0 := max_le le_rfl (by simp [ind, hn, hw Z ha])
      exact ht.1.not_ge (h.trans h0)
    have he : level A f t = avg A (ind S) := by
      apply avg_congr
      intro Z hz
      simp [cut, Set.indicator, ind, S, hz, ht.1]
    have hu : avg B (ind (upper B S)) ≤ level B g t := by
      apply avg_mono
      intro X hx
      by_cases hu : X ∈ upper B S
      · obtain ⟨_, Z, hz, hzx⟩ := mem_filter.mp hu
        obtain ⟨ha, hfz⟩ := mem_inter.mp (hs hz)
        have hv := (mem_filter.mp hz).2
        have hle : t ≤ g X := by
          refine le_min ht.2 (hv.trans (max_le (hy X hx) ?_))
          simpa [ind, hfz] using hedge Z ha hfz X hx hzx
        simp [ind, hu, cut, Set.indicator_of_mem (show t ∈ Set.Ioc 0 (g X) from ⟨ht.1, hle⟩)]
      · simp [ind, hu, cut, Set.indicator]
        split <;> norm_num
    have hz : avg A (ind S) ≤ c := by
      apply avg_mono
      intro Z _
      by_cases h : Z ∈ S
      · simp [ind, h, (mem_inter.mp (hs h)).2]
      simp [ind, h]
      split <;> norm_num
    rw [he]
    have hcut := (hex S hs).trans hu
    rcases min_le_iff.mp hcut with h | h
    · linarith [show M ≤ r*c from min_le_left _ _]
    · linarith [show M ≤ c+(r-1)*p from min_le_right _ _, mul_nonneg
        (sub_nonneg.mpr hr) (sub_nonneg.mpr hz)]
  have h₁ : c - avg A w ≤ avg A f := by
    unfold c
    rw [← avg_sub]
    exact avg_mono fun _ _ => le_max_right _ _
  have h₂ : avg B g ≤ avg B Y := avg_mono fun _ _ => min_le_right _ _
  change M ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ r by linarith)]

end
end EK.Shadow
