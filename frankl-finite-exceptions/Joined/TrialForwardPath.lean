module

public import Joined.TrialOppositeTransport
public import Joined.TrialPairTransport
public import Joined.TrialPathCost

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem trial_forward_path (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a b k m x y r t n₁ n₂ : ℕ) (i j : ℤ) (_hi : 0 ≤ i)
    (_hx : (x : ℤ) = a+i) (_hy : (y : ℤ) = b+j)
    (_hr : (r : ℤ) = k-i) (_ht : (t : ℤ) = m-j)
    (P η : ℝ) (_hP : 1 ≤ P) (_hη : 0 < η)
    (_ha : TrialBand (Fintype.card α) n₁ a b x y η P)
    (_hb : TrialBand (Fintype.card β) n₂ k m r t η P)
    (f g : Finset α → Finset β → ℝ) (mask tag : Finset α → Finset β → Bool)
    (c : α → ℝ) (_hc : ∑ u : α, c u = 0) (d : β → ℝ) (_hd : ∑ u : β, d u = 0)
    (L R T : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hR' : R ≤ 1) (_hT' : T ≤ 1) (_hcL : ∀ u, |c u| ≤ L) (_hdL : ∀ u, |d u| ≤ L)
    (_hf : ∀ X ∈ powersetCard x univ, ∀ U ∈ powersetCard r univ,
      |f X U| ≤ if mask X U then (1 : ℝ) else 0)
    (_hm : (𝔼 X ∈ powersetCard x univ, 𝔼 U ∈ powersetCard r univ,
      if mask X U then (1 : ℝ) else 0) ≤ R^4)
    (_hg : ∀ Y ∈ powersetCard y univ, ∀ V ∈ powersetCard t univ,
      |g Y V| ≤ if tag Y V then (1 : ℝ) else 0)
    (_htg : (𝔼 Y ∈ powersetCard y univ, 𝔼 V ∈ powersetCard t univ,
      if tag Y V then (1 : ℝ) else 0) ≤ T^4)
    (base u w : ℝ × ℝ) (_hu : ‖u‖ = 1) (_hw : ‖w‖ = 1) (mixed : Bool),
    let W := trialPathWeight c d P weight base u w mixed
    |trialSized a b k m (trialContinue i f) (trialContinue j g) W -
      trialSized x y r t f g W| ≤
      ((i.natAbs : ℝ) + j.natAbs) * trialPathCost M H L P η R T mixed := by
  obtain ⟨H,hH⟩ := trial_private_pair_transport.{0,0} M decay
  obtain ⟨K,hK⟩ := trial_private_opposite_transport M decay
  refine ⟨max H K,?_⟩
  intro weight v hweight
  obtain ⟨h0,hsame⟩ := hH weight v hweight
  obtain ⟨_,hopp⟩ := hK weight v hweight
  refine ⟨le_max_of_le_left h0,?_⟩
  intro α β _ _ _ _ a b k m x y r t n₁ n₂ i j hi hx hy hr ht P η hP hη ha hb f g mask tag
    c hc d hd L R T hL hR hT hR' hT' hcL hdL hf hm hg htg base u w hu hw mixed W
  have ex : x = a+i.natAbs := by omega
  have ek : k = r+i.natAbs := by omega
  subst x k
  obtain ⟨_,hb₀,hx₀,_,ha',hb',hx',_,inside⟩ := trial_band_room _ _ _ _ _ _ _ _ ha
  obtain ⟨_,_,hr₀,ht₀,_,hm',hr',_,outside⟩ := trial_band_room _ _ _ _ _ _ _ _ hb
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb₀.ne'
  obtain ⟨_,_,_,ha₁,ha₂,hb₁,hb₂,hx₁,hx₂,hy₁,hy₂⟩ := ha
  obtain ⟨_,_,_,hk₁,hk₂,hm₁,hm₂,hr₁,hr₂,ht₁,ht₂⟩ := hb
  obtain ⟨hsize,hab,hba,hroom,hin,hgap⟩ :=
    inside _ _ _ hx₁ hx₂ hb₁ hb₂ ha₁
  obtain ⟨_,_,_,_,hout,hgap'⟩ := outside _ _ _ hk₁ hk₂ hm₁ hm₂ hr₁
  have hmin (Z : ℝ) (hz : 0 ≤ Z) (hz' : Z ≤ 1) : Z^4 ≤ min (Z^2) (Z^4) :=
    le_min (pow_le_pow_of_le_one hz hz' (by decide)) le_rfl
  have hpos (i : ℤ) (hi : 0 ≤ i) (f : Finset α → Finset β → ℝ) :
      trialContinue i f = fun X Y => trialPrivateRowTest univ (List.replicate i.natAbs true)
        (fun S => trialPrivateRowTest univ (List.replicate i.natAbs false) (f S) Y) X := by
    funext X Y; simp only [trialContinue,hi,↓reduceIte]
  have hneg (i : ℤ) (hi : ¬0 ≤ i) (f : Finset α → Finset β → ℝ) :
      trialContinue i f = fun X Y => trialPrivateRowTest univ (List.replicate i.natAbs true)
        (fun T => trialPrivateRowTest univ (List.replicate i.natAbs false) (fun S => f S T) X) Y := by
    funext X Y; simp only [trialContinue,hi,↓reduceIte]
  by_cases hj : 0 ≤ j
  · have ey : y = b+1+j.natAbs := by omega
    have em : m = t+j.natAbs := by omega
    subst y m
    obtain ⟨hsize',hab',hba',hroom',_,_⟩ := inside _ _ _ hy₁ hy₂ hx₁ hx₂ hb₁
    have h := hsame i.natAbs j.natAbs a r b t (a+i.natAbs-1) (by omega) hr₀ ht₀
      hsize hab hba hroom
      (by rw [Nat.sub_add_cancel hx₀]; exact hsize')
      (by rw [Nat.sub_add_cancel hx₀]; exact hab')
      (by rw [Nat.sub_add_cancel hx₀]; exact hba')
      (by rw [Nat.sub_add_cancel hx₀]; exact hroom') hout f g mask tag c hc d hd
      L R T R T hL hR hT hR hT hcL hdL hf (hm.trans (hmin R hR hR')) hg
      (htg.trans (hmin T hT hT')) P hP η hη ha' hb' hgap' base w hw u hu mixed
    rw [hpos i hi f,hpos j hj g]
    exact h.trans (mul_le_mul_of_nonneg_left
      (trial_path_cost_mono M H _ L P η R T mixed (le_max_left _ _) hL hP hη hR hT)
      (by positivity))
  · have eb : b+1 = y+j.natAbs := by omega
    have et : t = m+j.natAbs := by omega
    subst t
    obtain ⟨hsize',hab',hba',hroom',_,_⟩ := outside _ _ _ ht₁ ht₂ hr₁ hr₂ hm₁
    have h := hopp i.natAbs j.natAbs a r b y (r-1) m (by omega) eb hr₀ (by omega)
      hsize hab hba hroom
      (by rw [Nat.sub_add_cancel hr₀]; exact hsize')
      (by rw [Nat.sub_add_cancel hr₀]; exact hab')
      (by rw [Nat.sub_add_cancel hr₀]; exact hba')
      (by rw [Nat.sub_add_cancel hr₀]; exact hroom') (by omega) hout
      f (fun Y Z => g Z Y) mask (fun Y Z => tag Z Y) c hc d hd
      L R T R T hL hR hT hR hT hcL hdL hf (hm.trans (hmin R hR hR'))
      (fun Y hY Z hZ => hg Z hZ Y hY)
      (by rw [expect_comm]; exact htg.trans (hmin T hT hT'))
      P hP η hη ha' hb' hgap' hm' hr' (by rw [← eb,add_comm (b+1)]; exact hgap)
      base w hw u hu mixed
    rw [hpos i hi f,hneg j hj g]
    exact h.trans (mul_le_mul_of_nonneg_left
      (trial_path_cost_mono M K _ L P η R T mixed (le_max_right _ _) hL hP hη hR hT)
      (by positivity))

end Window.Pairs
