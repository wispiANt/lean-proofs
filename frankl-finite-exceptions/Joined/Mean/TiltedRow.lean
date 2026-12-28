module

public import Joined.Long.TransferInstances
public import Joined.Mean.UniformRow

@[expose] public section

/-! One row under the tilted law of a design: the estimates of (33.1) in the free
coordinates, and the change of `P·Eψ(T/P)`, which is the change of the mean of the central
score up to a smaller term. -/

open Finset Window WindowRanks WindowShort WindowLong
open scoped BigOperators Pointwise

namespace WindowMean

theorem gaussPrim_near {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : |gaussPrim c u-u| ≤ c*|u|^3 := by
  have hi : gaussPrim c u-u = ∫ s in (0:ℝ)..u, (gauss c s-1) := by
    rw [intervalIntegral.integral_sub ((gauss_continuous c).intervalIntegrable _ _)
      (by simp)]
    simp [gaussPrim]
  rw [hi]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := u) (C := c*|u|^2)
    (f := fun s => gauss c s-1) (fun s hs => by
      have h₁ : |s| ≤ |u| := by
        rcases le_total 0 u with h | h
        · rw [Set.uIoc_of_le h] at hs
          rw [abs_of_pos hs.1,abs_of_nonneg h]; exact hs.2
        · rw [Set.uIoc_of_ge h] at hs
          rw [abs_of_nonpos hs.2,abs_of_nonpos h]; linarith [hs.1]
      have h₂ := gauss_le_one hc s
      have h₃ : 1-c*s^2/2 ≤ gauss c s := by
        unfold gauss
        have := Real.add_one_le_exp (-(c*s^2)/2)
        linarith
      rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      have h₄ : s^2 ≤ |u|^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      have h₅ := mul_le_mul_of_nonneg_left h₄ hc
      have h₆ := mul_nonneg hc (sq_nonneg s)
      linarith)
  rw [Real.norm_eq_abs,sub_zero] at h
  calc _ ≤ _ := h
    _ = _ := by ring

variable {a : Parameters} {b : Split a} {D : Design b} {Q₀ : Row b.N}

/-- The inputs on one row of a leaf. `τ` bounds the likelihood factor, `C` is fixed first. -/
structure RowInput {N : ℕ} (r : RowPlace D Q₀ (clipM b N) (clipL b)) (X : Parts b)
    (q : PrecisionScore a.n) (B : Family a.n) (δ C τ M₂ : ℝ) : Prop where
  hm : b.m ≤ a.n
  P_pos : 1 ≤ b.P
  star : 0 ≤ b.cStar ∧ b.cStar ≤ 6
  uniform : UniformRow b q B N δ C
  tau_nonneg : 0 ≤ τ
  transfer : ∀ F : ChainOrders b → ℝ, ClipFree (clipM b N) (clipL b) F →
    |D.tilted (fun π ρ => F (r.chain π ρ)) - expectation univ F| ≤
      τ*Real.sqrt (expectation univ fun o => (F o)^2)
  pos_w : ∀ x, 0 < D.w x
  pos_v : ∀ y, 0 < D.v y
  mass : ∑ x : D.Outcome, D.mass x = 1
  mass_nonneg : ∀ x, 0 ≤ D.mass x
  delta_nonneg : 0 ≤ M₂
  delta : ∑ x : D.Outcome, D.mass x*(rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P)^2 ≤ M₂^2

namespace RowInput

variable {N : ℕ} {r : RowPlace D Q₀ (clipM b N) (clipL b)} {X : Parts b}
  {q : PrecisionScore a.n} {B : Family a.n} {δ C τ M₂ : ℝ}

/-- The normalized free score `x_i`, the normalized free error `e_i`. -/
noncomputable def freeScore (r : RowPlace D Q₀ (clipM b N) (clipL b)) (X : Parts b)
    (q : PrecisionScore a.n) (x : D.Outcome) : ℝ :=
  (centralScore q (r.chain x.1 x.2)-rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2))/b.P

noncomputable def freeError (r : RowPlace D Q₀ (clipM b N) (clipL b)) (X : Parts b)
    (q : PrecisionScore a.n) (B : Family a.n) (δ : ℝ) (x : D.Outcome) : ℝ :=
  (recoveryCutoff b q B N δ (r.chain x.1 x.2) : ℝ)/b.P-freeScore r X q x

theorem sum_le (h : RowInput r X q B δ C τ M₂) {F : ChainOrders b → ℝ}
    (hF : ClipFree (clipM b N) (clipL b) F) {A E : ℝ} (hA : expectation univ F ≤ A)
    (hE : expectation (univ : Finset (ChainOrders b)) (fun o => (F o)^2) ≤ E) :
    ∑ x : D.Outcome, D.mass x*F (r.chain x.1 x.2) ≤ A+τ*Real.sqrt E := by
  rw [D.sum_mass h.pos_w h.pos_v fun π ρ => F (r.chain π ρ)]
  have h₁ := (abs_le.mp (h.transfer F hF)).2
  have h₂ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) h.tau_nonneg
  linarith

theorem error_clipFree (N : ℕ) (q : PrecisionScore a.n) (B : Family a.n) (δ : ℝ) :
    ClipFree (b := b) (clipM b N) (clipL b) (cutoffError b q B N δ) :=
  (recoveryCutoff_clipFree q B N δ).comp₂ (centralScore_clipFree q _ _) fun t z => t/b.P-z/b.P

/-- The second moment of the free error on the scale of the budget, (33.1). -/
theorem weighted (h : RowInput r X q B δ C τ M₂) :
    b.P*∑ x, D.mass x*((freeError r X q B δ x)^2*lineWeight b.cStar (6+b.cStar) (freeScore r X q x)) ≤
      2*Real.exp 12*(C*q.budget b+b.P*(τ*Real.sqrt (b.P^(-(2/5):ℝ)))) +
        2*Real.sqrt (b.P^(-(2/5):ℝ)+τ*Real.sqrt C)*(b.P*M₂)+2*b.P*M₂^2 := by
  have hP : 0 < b.P := by linarith [h.P_pos]
  let e := cutoffError b q B N δ
  let z : ChainOrders b → ℝ := fun o => centralScore q o/b.P
  have he := error_clipFree (b := b) N q B δ
  have h₁ := h.sum_le (A := C*q.budget b/b.P) (E := b.P^(-(2/5):ℝ))
    (he.comp₂ (centralScore_clipFree q _ _) fun t y => t^2*lineWeight b.cStar 6 (y/b.P))
    (by rw [le_div_iff₀ hP,mul_comm]; exact h.uniform.weighted)
    (le_trans (expectation_mono _ fun o _ => by
      have h₂ := lineWeight_le_one h.star.1 (by norm_num : (0:ℝ) ≤ 6) (centralScore q o/b.P)
      have h₃ := (lineWeight_pos b.cStar 6 (centralScore q o/b.P)).le
      have : (e o^2*lineWeight b.cStar 6 (centralScore q o/b.P))^2 ≤ (e o^2*1)^2 := by gcongr
      calc _ ≤ _ := this
        _ = (cutoffError b q B N δ o)^4 := by ring) h.uniform.fourth)
  have h₄ := h.sum_le (A := b.P^(-(2/5):ℝ)) (E := C) (he.comp₂ he fun t _ => t^4)
    h.uniform.fourth (by
      refine le_trans (le_of_eq ?_) h.uniform.eighth
      congr 1; funext o; ring)
  have hM : 0 ≤ b.P^(-(2/5):ℝ)+τ*Real.sqrt C := by
    have := h.tau_nonneg; positivity
  have key := free_weighted D.mass (fun x => e (r.chain x.1 x.2)) (fun x => z (r.chain x.1 x.2))
    (fun x => rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P) h.mass_nonneg h.star.1
    (by norm_num : (0:ℝ) ≤ 6) h.delta_nonneg (Real.sqrt_nonneg (b.P^(-(2/5):ℝ)+τ*Real.sqrt C)) h₁ h.delta
    (by rw [Real.sq_sqrt hM]; exact h₄)
  have e₁ (x : D.Outcome) : e (r.chain x.1 x.2)+rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P =
      freeError r X q B δ x := by
    simp only [e,cutoffError,freeError,freeScore]; ring
  have e₂ (x : D.Outcome) : z (r.chain x.1 x.2)-rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P =
      freeScore r X q x := by simp only [z,freeScore]; ring
  simp only [e₁,e₂] at key
  have hexp : Real.exp (6+b.cStar) ≤ Real.exp 12 := Real.exp_le_exp.mpr (by linarith [h.star.2])
  have hbase : 0 ≤ C*q.budget b/b.P+τ*Real.sqrt (b.P^(-(2/5):ℝ)) :=
    le_trans (sum_nonneg fun x _ => mul_nonneg (h.mass_nonneg x)
      (mul_nonneg (sq_nonneg _) (lineWeight_pos _ _ _).le)) h₁
  calc _ ≤ b.P*(2*Real.exp 12*(C*q.budget b/b.P+τ*Real.sqrt (b.P^(-(2/5):ℝ)))+
        2*Real.sqrt (b.P^(-(2/5):ℝ)+τ*Real.sqrt C)*M₂+2*M₂^2) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) hP.le
        gcongr
    _ = _ := by field_simp

/-- Errors above `3δ` cost nothing. -/
theorem large (h : RowInput r X q B δ C τ M₂) (hδ : 0 < δ) :
    b.P*∑ x, D.mass x*(if 3*δ < |freeError r X q B δ x| then (freeError r X q B δ x)^2 else 0) ≤
      2*(b.P*((b.P^(-4:ℝ))/(4*δ^2)+τ*Real.sqrt (b.P^(-4:ℝ)))) +
        2*Real.sqrt (b.P^(-(2/5):ℝ)+τ*Real.sqrt C)*(b.P*M₂/δ)+2*b.P*M₂^2 := by
  have hP : 0 < b.P := by linarith [h.P_pos]
  let e := cutoffError b q B N δ
  have he := error_clipFree (b := b) N q B δ
  have h₃ := h.sum_le (A := b.P^(-4:ℝ)/(4*δ^2)) (E := b.P^(-4:ℝ))
    (he.comp₂ he fun t _ => if 2*δ < |t| then t^2 else 0)
    (by
      rw [le_div_iff₀ (by positivity),mul_comm,← expectation_const_mul]
      refine le_trans (expectation_mono _ fun o _ => ?_) h.uniform.large
      split_ifs with ho
      · have : (2*δ)^2 ≤ (cutoffError b q B N δ o)^2 := by
          rw [← sq_abs (cutoffError b q B N δ o)]
          exact pow_le_pow_left₀ (by linarith) ho.le 2
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (cutoffError b q B N δ o))]
      · simp)
    (le_trans (expectation_mono _ fun o _ => by split_ifs <;> [exact le_of_eq (by ring); simp])
      h.uniform.large)
  have h₄ := h.sum_le (A := b.P^(-(2/5):ℝ)) (E := C) (he.comp₂ he fun t _ => t^4)
    h.uniform.fourth (by
      refine le_trans (le_of_eq ?_) h.uniform.eighth
      congr 1; funext o; ring)
  have hM : 0 ≤ b.P^(-(2/5):ℝ)+τ*Real.sqrt C := by
    have := h.tau_nonneg; positivity
  have key := free_large D.mass (fun x => e (r.chain x.1 x.2))
    (fun x => rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P) h.mass_nonneg hδ
    h.delta_nonneg (Real.sqrt_nonneg (b.P^(-(2/5):ℝ)+τ*Real.sqrt C)) h.delta h₃
    (by rw [Real.sq_sqrt hM]; exact h₄)
  have e₁ (x : D.Outcome) : e (r.chain x.1 x.2)+rowDelta D X q.coeff Q₀ r.slots (D.marks x.1 x.2)/b.P =
      freeError r X q B δ x := by
    simp only [e,cutoffError,freeError,freeScore]; ring
  simp only [e₁] at key
  calc _ ≤ _ := mul_le_mul_of_nonneg_left key hP.le
    _ = _ := by ring

/-- The change of `P·Eψ(T/P)` is the tilted mean of the central score. -/
theorem shift (h : RowInput r X q B δ C τ M₂) (hC : 0 ≤ C) :
    |b.P*(∑ x : D.Outcome, D.mass x*gaussPrim b.cStar
        ((recoveryCutoff b q B N δ (r.chain x.1 x.2):ℝ)/b.P)) -
      testMean b B q N δ - ∑ x : D.Outcome, D.mass x*centralScore q (r.chain x.1 x.2)| ≤
      τ*Real.sqrt (72*C*q.scale^6/b.P^4+2*b.P^2*b.P^(-(2/5):ℝ)) := by
  have hP : 0 < b.P := by linarith [h.P_pos]
  let F : ChainOrders b → ℝ := fun o =>
    b.P*gaussPrim b.cStar ((recoveryCutoff b q B N δ o:ℝ)/b.P)-centralScore q o
  have hF : ClipFree (clipM b N) (clipL b) F :=
    (recoveryCutoff_clipFree q B N δ).comp₂ (centralScore_clipFree q _ _)
      fun t z => b.P*gaussPrim b.cStar (t/b.P)-z
  have ht := h.transfer F hF
  have e₁ : expectation univ F = testMean b B q N δ := by
    have : F = fun o => b.P*gaussPrim b.cStar ((recoveryCutoff b q B N δ o:ℝ)/b.P)+
        (-1)*centralScore q o := by funext o; simp only [F]; ring
    rw [this,expectation_add,expectation_const_mul,expectation_const_mul]
    change _+(-1)*expectation univ (centralScore q) = _
    rw [h.uniform.center]
    simp [testMean]
  have e₂ : D.tilted (fun π ρ => F (r.chain π ρ)) =
      b.P*(∑ x : D.Outcome, D.mass x*gaussPrim b.cStar
        ((recoveryCutoff b q B N δ (r.chain x.1 x.2):ℝ)/b.P)) -
      ∑ x : D.Outcome, D.mass x*centralScore q (r.chain x.1 x.2) := by
    rw [← D.sum_mass h.pos_w h.pos_v,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [F]; ring
  rw [e₁,e₂] at ht
  rw [sub_right_comm]
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) h.tau_nonneg)
  have hpt (o : ChainOrders b) : (F o)^2 ≤ 72/b.P^4*(recoveryCutoff b q B N δ o:ℝ)^6 +
      2*b.P^2*(cutoffError b q B N δ o)^2 := by
    set t := (recoveryCutoff b q B N δ o:ℝ)
    have hn := gaussPrim_near h.star.1 (t/b.P)
    have e₃ : F o = b.P*(gaussPrim b.cStar (t/b.P)-t/b.P)+b.P*cutoffError b q B N δ o := by
      simp only [F,cutoffError,t]; field_simp; ring
    have h₅ : (b.P*(gaussPrim b.cStar (t/b.P)-t/b.P))^2 ≤ 36/b.P^4*t^6 := by
      have : |gaussPrim b.cStar (t/b.P)-t/b.P| ≤ 6*|t/b.P|^3 :=
        hn.trans (mul_le_mul_of_nonneg_right h.star.2 (by positivity))
      calc _ = b.P^2*|gaussPrim b.cStar (t/b.P)-t/b.P|^2 := by rw [sq_abs]; ring
        _ ≤ b.P^2*(6*|t/b.P|^3)^2 := by gcongr
        _ = 36*b.P^2*(|t/b.P|^2)^3 := by ring
        _ = _ := by rw [sq_abs]; field_simp
    rw [e₃]
    have := sq_nonneg (b.P*(gaussPrim b.cStar (t/b.P)-t/b.P)-b.P*cutoffError b q B N δ o)
    calc _ ≤ 2*(b.P*(gaussPrim b.cStar (t/b.P)-t/b.P))^2+2*(b.P*cutoffError b q B N δ o)^2 := by nlinarith
      _ ≤ 2*(36/b.P^4*t^6)+2*(b.P*cutoffError b q B N δ o)^2 := by gcongr
      _ = _ := by ring
  refine (expectation_mono _ fun o _ => hpt o).trans ?_
  rw [expectation_add,expectation_const_mul,expectation_const_mul]
  have h₆ := h.uniform.cutoff 6 (by simp)
  have h₇ := h.uniform.square
  calc _ ≤ 72/b.P^4*(C*q.scale^6)+2*b.P^2*b.P^(-(2/5):ℝ) := by gcongr
    _ = _ := by ring

end RowInput

end WindowMean
