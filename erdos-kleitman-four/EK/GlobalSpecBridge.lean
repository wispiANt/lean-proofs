module

public import EK.GlobalSpec
public import EK.BoxRange
public import EK.RefinedBridge
public import EK.Slope

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.GlobalSpec
open EK.Refined EK.Counting EK.Finite EK.Finite.Box

variable {k : ℕ} {F : Family k}

def mass (F : Family k) := density F k - (E k : ℝ)*two k k (pair F)

def weight (F : Family k) :=
  avg (layer k univ) (fun X => lin (coeff k (ind F)) X ^ 2)

theorem mass_bounds (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    ofQ (-3*gamma k/5)*three (tri F) ≤ mass F ∧
    mass F ≤ ofQ (E k/6) + ofQ (1-2*E k/3)*density F k + ofQ (-2*E k/3)*three (tri F) := by
  unfold mass ofQ
  constructor
  · have h := Slope.mass_lower hy
    push_cast at h ⊢
    linarith only [h]
  · have h := counting (by omega) hf hu
    simp only [← density_avg] at h
    obtain ⟨_,_,hp,_,_,hq,_⟩ := h
    have he : 0 ≤ (E k : ℝ) := by unfold E; push_cast; positivity
    push_cast
    linarith only [mul_le_mul_of_nonneg_left
      (show 4*density F k-1+4*three (tri F) ≤ 6*two k k (pair F) by linarith only [hq,hp]) he]

/-- The eight signs suffice for the actual family, with no further
assumption on the allowed variance or covariance. -/
theorem negative (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    {G : ℚ} {v : Row} (hs : signs k G v = true)
    (hc : corners k G v (density F k) (density (univ \ F) (k+1)) (three (tri F)))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    (data k G v (density F k) (density (univ \ F) (k+1)) (three (tri F))).form.eval
      (mass F) (weight F) x < 0 := by
  obtain ⟨hl,hr⟩ := mass_bounds hk hf hu hy
  obtain ⟨hw,hw',_⟩ := spectral hk F
  have ed : ofQ (((k:ℚ)-1)/(3*k)) = d k := by unfold ofQ d; push_cast; rfl
  have eu : ofQ ((((k:ℚ)-1)/(3*k))*(k-2)/(3*k-1)) = u k := by
    unfold ofQ u d
    push_cast
    rfl
  have ec : 1 + ofQ (-E k)*density F k = 1 - (E k:ℝ)*density F k := by
    unfold ofQ
    push_cast
    ring
  refine bridge hs hc hl hr ?_ ?_ hx hx'
  · change endpoint _ _ _ (ofQ ((((k:ℚ)-1)/(3*k))*(k-2)/(3*k-1))) ≤ _
    rw [eu,ec]
    exact hw
  · change _ ≤ endpoint _ _ _ (-(ofQ (((k:ℚ)-1)/(3*k))))
    rw [ed,ec]
    exact hw'

/-- Use the finite slope bounds to select the certified row, including b=0. -/
theorem select_negative (hk : 4 ≤ k) (hz : k ≤ 63) (hf : NoFour F) (hu : Up F)
    (big : target k ≤ F.card) (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    let a := density F k
    let b := density (univ \ F) (k+1)
    let t := three (tri F)
    let l := start k (t/b)
    ∃ v ∈ rows k l, (v.lo : ℝ) ≤ b ∧ b ≤ v.hi ∧ signs k (g k l) v = true ∧
      ∀ x ∈ Set.Icc (0:ℝ) (1/4),
        (data k (g k l) v a b t).form.eval (mass F) (weight F) x < 0 := by
  intro a b t l
  obtain ⟨ht,hb,ha,_⟩ := Cap.count hk hf hu
  have bn : 0 ≤ b := density_nonneg _ _
  have y : t/b ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg ht bn,?_⟩
    rcases bn.eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr hb
  have e : b*(t/b) = t := by
    rcases bn.eq_or_lt with e|e
    · have h : t ≤ b := hb
      rw [← e,zero_mul]
      exact le_antisymm ht (h.trans e.ge)
    exact mul_div_cancel₀ _ e.ne'
  have h := certified hk hz bn (Cap.improved hk hf hu big).2.2.1 y
    (a := a) (by rw [e]; exact Slope.bound hk hf hu big hy) (by rw [e]; exact ha)
  rw [e] at h
  obtain ⟨v,hv,hlo,hhi,hs,hc⟩ := h
  exact ⟨v,hv,hlo,hhi,hs,fun _ hx => negative hk hf hu hy hs hc hx.1 hx.2⟩

end EK.GlobalSpec
