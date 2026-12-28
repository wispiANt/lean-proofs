module

public import Joined.Mean.PairRow

@[expose] public section

/-! One row with the compensated weight. The share of the row in the correction pays for the
Taylor remainder, so that the primitive of `φ` at the cutoff appears, for one outcome. -/

open Finset Window Window.Pairs WindowLong
open scoped NNReal BigOperators

namespace WindowMean

/-- The coefficient of `nearTest` in the share of a row. -/
noncomputable def shareSize (c δ x e : ℝ) : ℝ := rowPart c δ x e*Real.exp (-(24*(1+|x|)))

theorem shareSize_bounds {c δ : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20) (x e : ℝ) :
    0 ≤ shareSize c δ x e ∧ shareSize c δ x e ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := rowPart_bound hc hc' hδ hδ' x e
  unfold shareSize
  refine ⟨by positivity,?_⟩
  calc _ ≤ 2*Real.exp (24*(1+|x|))*Real.exp (-(24*(1+|x|))) := by gcongr
    _ = 2 := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem share_eq (θ H : ℝ → ℝ) (c δ x e y : ℝ) :
    rowPart c δ x e*(nearCut θ x y*H (x-y)) = shareSize c δ x e*nearTest θ H δ x y := by
  unfold shareSize nearTest
  split_ifs with h
  · rw [show rowPart c δ x e*Real.exp (-(24*(1+|x|)))*(Real.exp (24*(1+|x|))*(nearCut θ x y*H (x-y))) =
      rowPart c δ x e*(nearCut θ x y*H (x-y))*(Real.exp (-(24*(1+|x|)))*Real.exp (24*(1+|x|))) by ring,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  · have : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun k => h k.2
    rw [this]; simp

/-- The target of one row for one outcome: the primitive of `φ` at the cutoff, less the tilted
mean and the losses of (33.1). -/
noncomputable def rowTarget (c κ δ K₄ P : ℝ) (v : ℝ≥0) (i : ℤ) (x : ℝ) : ℝ :=
  Real.sqrt (1+c*(v:ℝ))*(P*gaussPrim c ((i:ℝ)/P))-κ*((i:ℝ)*normalizedTilt (4*c) v x)-
    P*(2000*δ*(((i:ℝ)/P-x)^2*lineWeight c (6+c) x)+
      K₄*(if 3*δ < |(i:ℝ)/P-x| then ((i:ℝ)/P-x)^2 else 0))

theorem coef_err {z m u : ℝ} (hz : 0 ≤ z) (hm : z ≤ m) : -(m*|u|) ≤ z*u ∧ -(m*|u|) ≤ -z*u := by
  have h := mul_le_mul_of_nonneg_right hm (abs_nonneg u)
  have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le u) hz
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self u) hz
  constructor <;> linarith only [h,h₁,h₂]

/-- The mean of `h_q - κ h_{4q}` over the partner. -/
theorem partner_mixture {a q κ : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hq : 1 ≤ q) (hq' : q ≤ 6)
    (hκ : 0 ≤ κ) (hv : (v:ℝ) ≤ 1/800) (x : ℝ) :
    partnerMean (partnerScale a v) a x (fun y => mixture a q κ v (x-y)) =
      normalizedTilt q v x-κ*normalizedTilt (4*q) v x := by
  have hv₀ := v.coe_nonneg
  have b₁ : q*(v:ℝ) ≤ 1/32 := by nlinarith
  have b₂ : 4*q*(v:ℝ) ≤ 1/32 := by nlinarith
  have c₁ := contrast_jet ha ha' hq (by linarith) b₁
  have c₂ := contrast_jet ha ha' (by linarith : 1 ≤ 4*q) (by linarith) b₂
  have d₁ := (pairDenominator_bounds ha ha' (by linarith : 0 ≤ q) b₁).1
  have d₂ := (pairDenominator_bounds ha ha' (by linarith : 0 ≤ 4*q) b₂).1
  have bd {p : ℝ} (hp : 0 ≤ p) {g : ℝ → ℝ} (h : Jet (200*25^3) (fun t => Real.exp (-(p*t^2/5))) g)
      (t : ℝ) : |g t| ≤ 200*25^3 :=
    (h.bound t).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hp (sq_nonneg t); linarith)))
  rw [← partner_contrast ha ha' (by linarith) (by linarith) x,
    ← partner_contrast ha ha' (by linarith) (by linarith) x,← partner_const_mul]
  have n₁ := c₁.continuous
  have n₂ := c₂.continuous
  exact partner_sub (M := 200*25^3) (N := κ*(200*25^3)) (by fun_prop) (by fun_prop)
    (fun y => bd (by linarith) c₁ _) fun y => by
      rw [abs_mul,abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (bd (by linarith) c₂ _) hκ

/-- The comparison for given central rows: `F` is the mean over the partner, `G` the Gaussian
mean, `u` are the differences for the four functions of the partner score. -/
theorem row_point {H θ : ℝ → ℝ} (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθc : Continuous θ) (hHc : Continuous H)
    (hHb : ∀ t, |H t| ≤ 2) {q κ δ K K₂ K₄ P ω σ a x e z' : ℝ} {v : ℝ≥0} (hq : 1 ≤ q) (hq' : q ≤ 6)
    (hδ : 0 < δ) (hδ' : δ < 1/20) (hK : 0 ≤ K) (hP : 0 < P) (hω : 0 < ω) (he : e = z'/P-x)
    (hpay : Real.sqrt (1+q*(v:ℝ))*taylorRest q x e ≤
      partnerMean σ a x (rowTake θ H q δ K δ K₂ x e)+2000*δ*(e^2*lineWeight q (6+q) x)+
        K₄*(if 3*δ < |e| then e^2 else 0))
    (hmix : partnerMean σ a x (fun y => H (x-y)) = normalizedTilt q v x-κ*normalizedTilt (4*q) v x)
    (F : (ℝ → ℝ) → ℝ) (Fa : ∀ φ χ, F (fun y => φ y+χ y) = F φ+F χ)
    (Fm : ∀ s φ, F (fun y => s*φ y) = s*F φ) (Fc : ∀ s, F (fun _ => s) = s) :
    (Real.sqrt (1+q*(v:ℝ))*(P*gaussPrim q (z'/P))-κ*(z'*normalizedTilt (4*q) v x)-
        P*(2000*δ*(e^2*lineWeight q (6+q) x)+K₄*(if 3*δ < |e| then e^2 else 0))+
      ((-(P*Real.sqrt (1+q*(v:ℝ)))*gaussPrim q x+κ*P*(x*normalizedTilt (4*q) v x))+
        (-(P*ω/2))*e^2))-
      (P/(2*ω)*(F (fun y => H (x-y))-partnerMean σ a x (fun y => H (x-y)))^2+
        (2*P*|F (nearTest θ H δ x)-partnerMean σ a x (nearTest θ H δ x)|+
        (P*(8*K*Real.exp 80000)*|F (farCut θ δ x)-partnerMean σ a x (farCut θ δ x)|+
          P*|F (tieCut θ δ x)-partnerMean σ a x (tieCut θ δ x)|))) ≤
      F (fun y => P*(H (x-y)*e+rowTake θ H q δ K δ K₂ x e y)) := by
  set k := 8*K*Real.exp 80000 with hk
  have hk₀ : 0 ≤ k := by positivity
  set s := if |e| ≤ 3*δ then e^2 else 0 with hs'
  set g := if |e| ≤ 3*δ then 0 else K₂
  set w := lineWeight q (6+q) x
  have hw₀ : 0 ≤ w := (lineWeight_pos _ _ _).le
  have hw₁ : w ≤ 1 := lineWeight_le_one (by linarith) (by linarith) _
  have hs₀ : 0 ≤ s := by rw [hs']; split_ifs <;> positivity
  have hs₁ : s ≤ 1 := by
    rw [hs']; split_ifs with h
    · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
    · norm_num
  obtain ⟨z₀,z₁⟩ := shareSize_bounds hq hq' hδ hδ' x e
  set z := shareSize q δ x e
  have e₁ : (fun y => P*(H (x-y)*e+rowTake θ H q δ K δ K₂ x e y)) = fun y =>
      (P*e)*H (x-y)+((P*z)*nearTest θ H δ x y+((-(P*s*(k*w)))*farCut θ δ x y+
        ((-(P*s*(4*δ)))*tieCut θ δ x y+-(P*g)))) := by
    funext y
    unfold rowTake
    rw [share_eq,← hk]; ring
  have e₂ := partner_rowTake hθ hθc hHc hHb σ a q δ K δ K₂ x e
  have e₃ : rowPart q δ x e*partnerMean σ a x (fun y => nearCut θ x y*H (x-y)) =
      z*partnerMean σ a x (nearTest θ H δ x) := by
    rw [← partner_const_mul,← partner_const_mul]
    exact congrArg _ (funext fun y => share_eq θ H q δ x e y)
  rw [e₃,← hk] at e₂
  change _ = z*_-s*_-g at e₂
  rw [e₂] at hpay
  rw [e₁,Fa,Fa,Fa,Fa,Fm,Fm,Fm,Fm,Fc,hmix]
  have e₅ : taylorRest q x e = gaussPrim q (z'/P)-gaussPrim q x-e*gauss q x := by
    unfold taylorRest; rw [show x+e = z'/P by rw [he]; ring]
  have e₆ : normalizedTilt q v x = Real.sqrt (1+q*(v:ℝ))*gauss q x := rfl
  have e₇ : P*e = z'-P*x := by rw [he]; field_simp
  rw [e₅] at hpay
  rw [e₆]
  generalize partnerMean σ a x (nearTest θ H δ x) = G₁ at *
  generalize partnerMean σ a x (farCut θ δ x) = G₂ at *
  generalize partnerMean σ a x (tieCut θ δ x) = G₃ at *
  generalize F (fun y => H (x-y)) = F₀
  generalize F (nearTest θ H δ x) = F₁
  have eF : F (fun y => farCut θ δ x y) = F (farCut θ δ x) := rfl
  have eT : F (fun y => tieCut θ δ x y) = F (tieCut θ δ x) := rfl
  rw [eF,eT]
  generalize F (farCut θ δ x) = F₂
  generalize F (tieCut θ δ x) = F₃
  generalize (if 3*δ < |e| then e^2 else 0) = b at *
  generalize Real.sqrt (1+q*(v:ℝ)) = R at *
  generalize normalizedTilt (4*q) v x = T at *
  generalize gaussPrim q (z'/P) = p₁ at *
  generalize gaussPrim q x = p₀ at *
  generalize gauss q x = φ at *
  obtain ⟨u₀,hu₀⟩ : ∃ u, u = F₀-(R*φ-κ*T) := ⟨_,rfl⟩
  obtain ⟨u₁,hu₁⟩ : ∃ u, u = F₁-G₁ := ⟨_,rfl⟩
  obtain ⟨u₂,hu₂⟩ : ∃ u, u = F₂-G₂ := ⟨_,rfl⟩
  obtain ⟨u₃,hu₃⟩ : ∃ u, u = F₃-G₃ := ⟨_,rfl⟩
  rw [← hu₀,← hu₁,← hu₂,← hu₃]
  have y₀ := mul_le_mul_of_nonneg_left (young (x := e) (y := u₀) hω) hP.le
  have y₁ := (coef_err (u := u₁) (by positivity : 0 ≤ P*z) (m := 2*P)
    (by linarith only [mul_le_mul_of_nonneg_left z₁ hP.le])).1
  have m₂ : P*s*(k*w) ≤ P*k := by
    calc P*s*(k*w) ≤ P*1*(k*1) := by gcongr
      _ = _ := by ring
  have y₂ := (coef_err (u := u₂) (by positivity : 0 ≤ P*s*(k*w)) m₂).2
  have m₃ : P*s*(4*δ) ≤ P := by
    calc P*s*(4*δ) ≤ P*1*1 := by gcongr; linarith only [hδ']
      _ = _ := by ring
  have y₃ := (coef_err (u := u₃) (by positivity : 0 ≤ P*s*(4*δ)) m₃).2
  have h₅ := mul_le_mul_of_nonneg_left hpay hP.le
  have e₉ : P*(-(ω/2*e^2)-1/(2*ω)*u₀^2) = -(P*ω/2)*e^2-P/(2*ω)*u₀^2 := by ring
  rw [e₉] at y₀
  have f₀ : F₀ = R*φ-κ*T+u₀ := by rw [hu₀]; ring
  have f₁ : F₁ = G₁+u₁ := by rw [hu₁]; ring
  have f₂ : F₂ = G₂+u₂ := by rw [hu₂]; ring
  have f₃ : F₃ = G₃+u₃ := by rw [hu₃]; ring
  have e₈ : κ*(z'*T) = κ*T*(P*e)+κ*P*(x*T) := by rw [e₇]; ring
  rw [f₀,f₁,f₂,f₃,e₈]
  linarith only [y₀,y₁,y₂,y₃,h₅]

/-- **One row with the compensated weight.** `v₀`, `C`, `K₄` depend on `δ` and absolute data. -/
theorem main_row (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) {θ : ℝ → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h1 : ∀ x, |x| ≤ 2 → θ x = 1)
    (hj₁ : Jet D (fun x => if |x| ≤ 3 then 1 else 0) θ) (hj₂ : Jet D (fun _ => 1) (fun x => 1-θ x))
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1/4)
    (hchoice : ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ,
      4*κ*Real.exp (-(3*c*x^2/2)) ≤ 7/16/2*Real.exp (-(22*(1+|x|))))
    {δ K K₂ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) :
    ∃ v₀ C K₄ : ℝ, 0 < v₀ ∧ 0 < C ∧ 0 ≤ K₄ ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {c : α → ℝ} {d : β → ℝ} {l n : ℕ} {r ε P S : ℝ} {v : ℝ≥0}
    {A : Finset α} {B' : Finset β} {lo hi : ℤ} {f : ℤ → Finset α → Finset β → Bool},
    PairSample c d A.card l B'.card n r ε P S L B v → (v:ℝ) ≤ v₀ → RowTests A B' lo hi f →
    ∀ q, 1 ≤ q → q ≤ 6 →
    rowMean A B' lo hi f c d P (rowTarget q κ δ K₄ P v) -
        C*(P*sampleError ε P S)*(1+meanSquare A B' lo hi f c d P) ≤
      𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B'.card,
        trialConditionalCutoff lo hi f (fun i => partnerAverage l n c d P X U (fun y =>
          P*(mixture (1/(r-1)) q κ v (trialPartScore c d P X U-y)*
            ((i:ℝ)/P-trialPartScore c d P X U)+rowTake θ (mixture (1/(r-1)) q κ v) q δ K δ K₂
              (trialPartScore c d P X U) ((i:ℝ)/P-trialPartScore c d P X U) y))) X U := by
  obtain ⟨C₁,hC₁,htr⟩ := partner_transfer L B hL hB
  obtain ⟨C₂,hC₂,hodd⟩ := odd_terms L B hL hB
  obtain ⟨v₁,hv₁,hpay⟩ := row_pays hθ h1 hj₁.continuous hκ hκ' hchoice hδ hδ' hK hK₂
  set k := 8*K*Real.exp 80000 with hk
  have hk₀ : 0 ≤ k := by positivity
  obtain ⟨M₁,hM₁⟩ : ∃ M₁ : ℝ, M₁ = 8*(D*(9/δ)^3*(400*25^3*1^3))*Real.exp 1700 := ⟨_,rfl⟩
  have hM₁' : 0 < M₁ := by rw [hM₁]; positivity
  obtain ⟨M₂,hM₂⟩ : ∃ M₂ : ℝ, M₂ = D*(9/δ)^3 := ⟨_,rfl⟩
  have hM₂' : 0 < M₂ := by rw [hM₂]; positivity
  obtain ⟨M₀,hM₀⟩ : ∃ M₀ : ℝ, M₀ = 400*25^3 := ⟨_,rfl⟩
  have hM₀' : 0 < M₀ := by rw [hM₀]; norm_num
  refine ⟨min v₁ (1/800),(M₀+2*M₁+(k+1)*M₂)*C₁+3*C₂,(K₂+2)/δ^2,by positivity,by positivity,
    by positivity,?_⟩
  intro α β _ _ _ _ c d l n r ε P S v A B' lo hi f hs hv ht q hq hq'
  obtain ⟨hP,hS,hSP⟩ := hs.sizes
  have hr := hs.rows
  have hP₀ : 0 < P := by linarith
  have he : 0 < sampleError ε P S := by have := hs.err.1; unfold sampleError; positivity
  have hv₀ := v.coe_nonneg
  have hv₂ : (v:ℝ) ≤ 1/800 := hv.trans (min_le_right _ _)
  have ha : (0:ℝ) ≤ 1/(r-1) ∧ 1/(r-1) ≤ 1/12 := by
    refine ⟨by have : 0 < r-1 := by linarith
               positivity,?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  specialize hpay (1/(r-1)) q v ha.1 ha.2 hq hq' (hv.trans (min_le_left _ _))
  set a := 1/(r-1)
  set H := mixture a q κ v with hH
  have hHj : Jet (400*25^3) (fun t => Real.exp (-(q*t^2/5))) H :=
    mixture_jet ha.1 ha.2 hq hq' hκ hκ' (by linarith)
  have hHb (t : ℝ) : |H t| ≤ 2 := by
    obtain ⟨-,h,-,-⟩ := contrast_mixture_bounds a q κ δ v ha.1 (by linarith [ha.2]) (by linarith) hκ hκ'
      (by nlinarith)
    have h₁ : 0 ≤ H t ∧ H t ≤ 2 := (h t).2
    rw [abs_of_nonneg h₁.1]; exact h₁.2
  have hj₀ (x : ℝ) : Jet M₀ (fun _ => 1) (fun y => H (x-y)) := by
    have h := hHj.affine (-1) x le_rfl (by norm_num)
    have e : (fun y => H (-1*y+x)) = fun y => H (x-y) := by funext y; congr 1; ring
    rw [e] at h
    refine h.mono fun y => ?_
    have h₃ : Real.exp (-(q*(-1*y+x)^2/5)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg (-1*y+x)); linarith
    rw [hM₀]; linarith
  let sc (X : Finset α) (U : Finset β) := trialPartScore c d P X U
  let E (φ : ℝ → ℝ → ℝ) (X : Finset α) (U : Finset β) := partnerAverage l n c d P X U (φ (sc X U))-
      partnerMean (partnerScale a v) a (sc X U) (φ (sc X U))
  have t₀ := (htr hs M₀ hM₀' (fun x y => H (x-y)) hj₀).1
  have t₁ := (htr hs M₁ hM₁' (nearTest θ H δ) fun x => by
    rw [hM₁]; exact near_jet hD hj₁ hδ hδ' hq hHj x).2
  have t₂ := (htr hs M₂ hM₂' (farCut θ δ) fun x => by rw [hM₂]; exact far_jet hj₂ hδ hδ' x).2
  have t₃ := (htr hs M₂ hM₂' (tieCut θ δ) fun x => by rw [hM₂]; exact tie_jet hD hj₂ hδ hδ' x).2
  set ω := M₀*C₁*sampleError ε P S with hω
  have hω₀ : 0 < ω := by positivity
  set R := Real.sqrt (1+q*(v:ℝ)) with hR
  have hR₁ : R ≤ 2 := by rw [hR,Real.sqrt_le_left (by norm_num)]; nlinarith
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hfit (X : Finset α) (hX : X.card = A.card) : l ≤ (univ \ X).card := by
    rw [card_univ_diff,hX]; have := hs.room; omega
  have hfit' (U : Finset β) (hU : U.card = B'.card) : n ≤ (univ \ U).card := by
    rw [card_univ_diff,hU]; have := hs.room; omega
  -- the comparison for given central rows
  have h₂ := row_compare (c := c) (d := d) (P := P) ht.low ht.high ht.fits ht.test
    (Φ := fun i x => rowTarget q κ δ ((K₂+2)/δ^2) P v i x+
      ((-(P*R)*gaussPrim q x+κ*P*(x*normalizedTilt (4*q) v x))+(-(P*ω/2))*((i:ℝ)/P-x)^2))
    (E := fun X U => P/(2*ω)*(E (fun x y => H (x-y)) X U)^2+(2*P*|E (nearTest θ H δ) X U|+
      (P*k*|E (farCut θ δ) X U|+P*|E (tieCut θ δ) X U|)))
    (Ψ := fun i X U => partnerAverage l n c d P X U (fun y =>
          P*(H (trialPartScore c d P X U-y)*
            ((i:ℝ)/P-trialPartScore c d P X U)+rowTake θ H q δ K δ K₂
              (trialPartScore c d P X U) ((i:ℝ)/P-trialPartScore c d P X U) y))) (by
      intro i X U hX hU
      exact row_point hθ hj₁.continuous hHj.continuous hHb hq hq' hδ hδ' hK hP₀ hω₀ rfl (hpay _ _)
        (partner_mixture ha.1 ha.2 hq hq' hκ hv₂ _) (partnerAverage l n c d P X U)
        (average_add _ _ _ _ _ _ _) (average_mul _ _ _ _ _ _ _)
        (average_const (hfit X hX) (hfit' U hU)))
  refine le_trans ?_ h₂
  have hm : 0 ≤ meanSquare A B' lo hi f c d P := by
    have h₇ := row_mono (c := c) (d := d) (P := P) ht.low ht.high ht.fits ht.test
      (Φ := fun _ _ => 0*1) (Ψ := fun i x => ((i:ℝ)/P-x)^2) fun i x => by rw [zero_mul]; positivity
    rw [row_mul,zero_mul] at h₇; exact h₇
  have ev : (v:ℝ) ≤ 1/800 := hv₂
  obtain ⟨o₁,o₂⟩ := hodd hs (by linarith)
  have o₃ := (abs_le.mp (o₁ (4*q) (by linarith) (by linarith))).1
  have o₄ := (abs_le.mp (o₂ q hq hq')).2
  rw [row_add,row_add,row_mul,row_score]
  simp only [expect_add_distrib,← mul_expect]
  change _ ≤ _+(_+-(P*ω/2)*meanSquare A B' lo hi f c d P)-_
  generalize meanSquare A B' lo hi f c d P = Z at *
  generalize rowMean A B' lo hi f c d P (rowTarget q κ δ ((K₂+2)/δ^2) P v) = W at *
  generalize sampleError ε P S = e at *
  have q₀ := mul_le_mul_of_nonneg_left t₀ (by positivity : 0 ≤ P/(2*ω))
  have q₀' : P/(2*ω)*ω^2 = P*ω/2 := by field_simp
  have q₁ := mul_le_mul_of_nonneg_left t₁ (by positivity : 0 ≤ 2*P)
  have q₂ := mul_le_mul_of_nonneg_left t₂ (by positivity : 0 ≤ P*k)
  have q₃ := mul_le_mul_of_nonneg_left t₃ hP₀.le
  have q₄ : P*R*(𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B'.card,
      gaussPrim q (trialPartScore c d P X U)) ≤ P*2*(C₂*e) := by
    refine (mul_le_mul_of_nonneg_left o₄ (by positivity)).trans ?_
    gcongr
  have q₅ : -(P*(C₂*e)) ≤ κ*P*(𝔼 X ∈ (univ : Finset α).powersetCard A.card,
      𝔼 U ∈ (univ : Finset β).powersetCard B'.card, trialPartScore c d P X U*
        normalizedTilt (4*q) v (trialPartScore c d P X U)) := by
    have h₇ := mul_le_mul_of_nonneg_left o₃ (by positivity : 0 ≤ κ*P)
    have h₈ : κ*P*(C₂*e) ≤ 1*P*(C₂*e) := by gcongr; linarith
    linarith
  rw [q₀'] at q₀
  have r₀ : 0 ≤ P*((M₀+2*M₁+(k+1)*M₂)*C₁+3*C₂)*e*Z := by positivity
  have r₁ : 0 ≤ P*ω*Z := by positivity
  have r₂ : 0 ≤ P*(2*M₁*C₁+(k+1)*M₂*C₁+3*C₂)*e*Z := by positivity
  have r₃ : ((M₀+2*M₁+(k+1)*M₂)*C₁+3*C₂)*(P*e)*(1+Z) = P*ω+P*ω*Z+2*P*(M₁*C₁*e)+P*k*(M₂*C₁*e)+
      P*(M₂*C₁*e)+3*(P*(C₂*e))+P*(2*M₁*C₁+(k+1)*M₂*C₁+3*C₂)*e*Z := by rw [hω]; ring
  rw [r₃]
  linarith only [q₀,q₁,q₂,q₃,q₄,q₅,r₁,r₂,mul_nonneg hP₀.le hω₀.le]

end WindowMean
