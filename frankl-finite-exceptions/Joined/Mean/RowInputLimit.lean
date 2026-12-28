module

public import Joined.Mean.RowInputs

@[expose] public section

/-! `RowInput` holds for every design which fits, eventually along the sequence. -/

open Finset Filter Window WindowRanks WindowShort WindowLong Window.Pairs
open scoped BigOperators Topology

namespace WindowMean

/-- One row for one index. `R` is the constant of the likelihood and of `Δ`. -/
theorem row_input_of_room (C₀ β : ℝ) (hC₀ : 1 ≤ C₀) (hβ : 0 < β) (hβ' : β ≤ 1) (C₁ : ℝ)
    (hC₁ : 1 ≤ C₁) :
    ∃ R η : ℝ, 1 ≤ R ∧ 0 < η ∧ ∀ {a : Parameters} {b : Split a} (q : PrecisionScore a.n)
      (B : Family a.n) (N : ℕ) (δ C ρ : ℝ) (_ : b.m ≤ a.n) (_ : 1 ≤ b.P)
      (_ : 0 ≤ b.cStar ∧ b.cStar ≤ 6) (_ : UniformRow b q B N δ C)
      (_ : DesignRoom b (clipM b N) (clipL b) q.scale (q.budget b) C₁ ρ) (_ : ρ*b.P ≤ η)
      (_ : 1/η ≤ q.scale) (_ : q.scale ≤ b.P) (X : Parts b) (_ : ScoreFacts b B q C₀)
      (D : Design b) (z : ℕ) (_ : D.Fits z q.scale β q.coeff X.φ X.ψ) (_ : D.Sorted)
      (Q₀ : Row b.N) (_ : RowShare D Q₀) (r : RowPlace D Q₀ (clipM b N) (clipL b)),
      RowInput r X q B δ C (R*q.budget b/q.scale) (R*q.budget b/b.P) := by
  obtain ⟨R₁,hR₁,cells⟩ := cell_bounds C₀ β (by linarith) hβ hβ'
  obtain ⟨R₂,hR₂,groups⟩ := group_bounds C₀ β hC₀ hβ hβ'
  have hs₁ : 0 ≤ Real.sqrt R₁ := Real.sqrt_nonneg _
  let η := min 1 (1/(2*(R₁+1)))
  have hη : 0 < η := by simp only [η]; positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη₂ : R₁*(η^2+η^2) ≤ 1 := by
    have h₁ : η ≤ 1/(2*(R₁+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : η^2 ≤ η := by nlinarith only [hη,hη₁]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hR₁
    linarith
  refine ⟨2*Real.sqrt R₁*(C₁+1)+55*C₀*R₂*(1+C₁),η,?_,hη,?_⟩
  · have : 1 ≤ 55*C₀*R₂*(1+C₁) := by
      have h₁ := one_le_mul_of_one_le_of_one_le hC₀ hR₂
      have h₂ := one_le_mul_of_one_le_of_one_le h₁ (by linarith : 1 ≤ 1+C₁)
      linarith
    have : 0 ≤ 2*Real.sqrt R₁*(C₁+1) := by positivity
    linarith
  intro a b q B N δ C ρ hm hP hstar hu hroom hρP hS hSP X hfacts D z hfit hsort Q₀ hQ r
  obtain ⟨hr,hL,⟨i₁,i₂,i₃⟩,⟨o₁,o₂,o₃⟩,⟨ρ₀,ρ₁⟩,hh,hsl,hen,hfree,hB⟩ := hroom
  set S := q.scale
  set U := q.budget b
  have hη₃ : 1 ≤ 1/η := (one_le_div hη).mpr hη₁
  have hS₁ : 1 ≤ S := hη₃.trans hS
  have hS₀ : 0 < S := by linarith
  have hP₀ : 0 < b.P := by linarith
  obtain ⟨f₁,f₂,-,f₄,f₅,f₆,f₇⟩ := hfit
  have hsc : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  have hMA := card_le_card f₁
  have hTs := card_le_card f₂
  rw [hsc] at hTs
  have hA : (D.A.card:ℝ) ≤ a.t := by exact_mod_cast (by omega : D.A.card ≤ a.t)
  have hslots : (D.slots:ℝ) ≤ ((a.r*b.g:ℕ):ℝ)-b.N := by
    rw [le_sub_iff_add_le]; exact_mod_cast (by omega : D.slots+b.N ≤ a.r*b.g)
  have hMR : (D.M.card:ℝ) ≤ D.A.card := by exact_mod_cast hMA
  have hTR : (D.T.card:ℝ) ≤ D.slots := by exact_mod_cast hTs
  obtain ⟨pw,pv,pm,pn,pg⟩ := groups D X q.coeff S ρ (by omega) i₁ o₁ i₃ o₃ ρ₀ hS₁ ρ₁
    (by linarith) (by linarith) f₁ f₂ f₆ f₇ hfacts.bound hfacts.inside hfacts.outside hfacts.energy
  have hcell := cells r ρ S ⟨hr,hL,⟨i₁,i₂,i₃⟩,⟨o₁,o₂,o₃⟩,ρ₀,ρ₁,by linarith,by linarith⟩ hS₁ f₂
    hQ.marks q.coeff X hfacts.bound hfacts.energy f₆ f₇
  set V := R₁*((ρ*S)^2+(1/S)^2)
  have hV₀ : 0 ≤ V := by positivity
  have hρS : ρ*S ≤ η := (mul_le_mul_of_nonneg_left hSP ρ₀).trans hρP
  have hS' : 1/S ≤ η := by
    rw [div_le_iff₀ hS₀]; rw [div_le_iff₀ hη] at hS; linarith
  have hV₁ : V ≤ 1 := by
    refine le_trans ?_ hη₂
    simp only [V]
    gcongr
  have hρU : ρ*S^2+1 ≤ (C₁+1)*U := by linarith
  have hτ : Real.sqrt (Real.exp V-1) ≤ 2*Real.sqrt R₁*(C₁+1)*U/S := by
    refine (sqrt_exp_sub_one hV₀ hV₁).trans ?_
    have h₁ : Real.sqrt V ≤ Real.sqrt R₁*(ρ*S+1/S) := by
      simp only [V]
      rw [Real.sqrt_mul hR₁]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) hs₁
      have : 0 ≤ ρ*S*(1/S) := by positivity
      linarith [add_sq (ρ*S) (1/S)]
    have h₂ : ρ*S+1/S = (ρ*S^2+1)/S := by field_simp
    calc _ ≤ 2*(Real.sqrt R₁*((ρ*S^2+1)/S)) := by rw [← h₂]; linarith
      _ ≤ 2*(Real.sqrt R₁*((C₁+1)*U/S)) := by gcongr
      _ = _ := by ring
  have hx₁ : 0 ≤ 2*Real.sqrt R₁*(C₁+1) := by positivity
  have hx₂ : 0 ≤ 55*C₀*R₂*(1+C₁) := by positivity
  have hU₀ : 0 ≤ U := by linarith
  refine ⟨hm,hP,hstar,hu,by positivity,?_,pw,pv,pm,pn,by positivity,?_⟩
  · intro F hF
    have ht := r.transfer X hm pw pv f₁ f₂ hcell hF 0
    simp only [sub_zero] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right (hτ.trans ?_) (Real.sqrt_nonneg _))
    gcongr
    linarith
  · have hd := delta_moment D X pw pv pm pn f₂ hsort hQ (by omega) q.coeff hC₀ hfacts.bound pg
      (by rw [card_compl,Fintype.card_fin]; omega)
      (by
        rw [card_compl,Fintype.card_fin,hsc]
        have : 36*(D.slots+a.r) ≤ a.r*b.g := by
          have h₁ : 0 ≤ ((a.r:ℝ)*b.g) := by positivity
          have h₂ := mul_le_mul_of_nonneg_right ρ₁ h₁
          exact_mod_cast (by push_cast; linarith : ((36*(D.slots+a.r):ℕ):ℝ) ≤ a.r*b.g)
        omega)
    have e : ∑ x : D.Outcome, D.mass x*(rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P)^2 =
        (∑ x : D.Outcome, D.mass x*(rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2))^2)/b.P^2 := by
      rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [e]
    have h₁ : 1+ρ*S^2 ≤ (1+C₁)*U := by linarith
    calc _ ≤ 3024*C₀^2*(R₂*((1+C₁)*U))^2/b.P^2 := by
          refine div_le_div_of_nonneg_right (hd.trans ?_) (by positivity)
          gcongr
      _ ≤ (55*C₀*R₂*(1+C₁)*U/b.P)^2 := by
          have : 0 ≤ (C₀*R₂*(1+C₁)*U/b.P)^2 := sq_nonneg _
          calc _ = 3024*(C₀*R₂*(1+C₁)*U/b.P)^2 := by ring
            _ ≤ 3025*(C₀*R₂*(1+C₁)*U/b.P)^2 := by linarith
            _ = _ := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- The constants of `UniformRow` come first, then the floor of the weights, then `Q` and `δ`. -/
theorem row_input {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ C₀ β : ℝ, 1 ≤ C₀ → 0 < β → β ≤ 1 → ∃ R : ℝ, 1 ≤ R ∧
      ∀ N : ℕ, 0 < N → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ᶠ i in atTop,
        let b := Split.pure (s.params i) (K i)
        ∀ X : Parts b, ScoreFacts b (s.family i) (q i) C₀ →
        ∀ (D : Design b) (z : ℕ), D.Fits z (q i).scale β (q i).coeff X.φ X.ψ → D.Sorted →
        ∀ (Q₀ : Row b.N), RowShare D Q₀ → ∀ r : RowPlace D Q₀ (clipM b N) (clipL b),
          RowInput r X (q i) (s.family i) δ C (R*(q i).budget b/(q i).scale)
            (R*(q i).budget b/b.P) := by
  have hL := h.2.2.2.2.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  obtain ⟨C,hC,hu⟩ := uniform_row h.1 h.2.2.1 h.2.2.2.2.1 hq hL
  obtain ⟨C₁,hC₁,hroom⟩ := design_room h
  refine ⟨C,hC,?_⟩
  intro C₀ β hC₀ hβ hβ'
  obtain ⟨R,η,hR,hη,key⟩ := row_input_of_room C₀ β hC₀ hβ hβ' C₁ hC₁
  refine ⟨R,hR,?_⟩
  intro N hN δ hδ hδ'
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  filter_upwards [hu N hN δ hδ hδ',hroom N hN η hη,long_scale_le hq 1 one_pos,
    (long_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1 hL).eventually_ge_atTop (1/η),
    hPT.eventually_ge_atTop 1,location_feasible h.1 h.2.2.1 h.2.2.2.2.1,
    location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1]
    with i hu hroom hSP hS hP hfe hstar
  intro b X hX D z hD hs Q₀ hQ r
  obtain ⟨ρ,hρ,hroom⟩ := hroom
  exact key (q i) (s.family i) N δ C ρ hfe.1 hP ⟨by linarith [hstar.1],hstar.2⟩ hu hroom hρ hS
    (by simpa using hSP.2) X hX D z hD hs Q₀ hQ r

end WindowMean
