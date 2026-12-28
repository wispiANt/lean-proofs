module

public import Joined.Leaf.Triple
public import Joined.Mean.PairOutcome

@[expose] public section

/-! One row of a pair leaf: the target of 33.2 averaged over the outcomes of the design. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

theorem gaussPrim_abs {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |gaussPrim c x| ≤ |x| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := gauss c) fun s _ => by
      unfold gauss
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_nonneg hc (sq_nonneg s); linarith
  simpa [gaussPrim] using h

theorem root_near {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 24) (v w : ℝ≥0) :
    |√(1+q*v)-√(1+q*w)| ≤ 24*|(v:ℝ)-w| := by
  simpa [normalizedTilt] using tilt_variance hq hq' v w 0

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- A row average is the mean of the averages of `Mean/PairMean`. -/
theorem rowAverage_rowMean (t : Tree D X B p k) (j : ℕ) (Φ : D.Outcome → ℤ → ℝ → ℝ)
    (A : Row (D.Aᶜ.card)) (E : Row ((univ.map D.label)ᶜ.card)) (hA : A.card = b.K)
    (hE : E.card+(t.recipients {j}).card = b.g) :
    t.rowAverage j Φ = ∑ x, D.mass x*rowMean A E (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
      (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows)
      (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff) b.P (Φ x) := by
  have hE' : b.g-(t.recipients {j}).card = E.card := by omega
  unfold Tree.rowAverage rowMean
  rw [hE',hA]

/-- **The target of one row** against the primitive and the linear mean with `v₀`. -/
theorem target_average {t : Tree D X B p k} (ht : t.Good) (hf : ScoreFacts b B p k.C) {j : ℕ}
    {C C' R E η κ K₄ : ℝ} (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n)
    (hin : RowInput r X p B k.δ C (R*p.budget b/p.scale) (R*p.budget b/b.P))
    (hest : RowEstimate r X p B k.δ C' η) (hC : 1 ≤ C)
    (hR : 1 ≤ R) (hS : 0 < p.scale) (hU : p.budget b ≤ p.scale) (hM : D.M ⊆ D.A)
    (hT : D.T ⊆ univ.map D.label) (hc : 0 ≤ b.cStar ∧ b.cStar ≤ 6) (hE : 0 ≤ E)
    (hv : ∑ x, D.mass x*((t.variance x:ℝ)-baseVariance b p)^2 ≤ E^2)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hK : 0 ≤ K₄) (hδ : 0 ≤ k.δ) :
    √(1+b.cStar*(baseVariance b p:ℝ))*t.primitive j-κ*t.linear j-
      (96*(R*C)*(p.scale*E)+(2000*k.δ*(C'+η)+K₄*η)*p.budget b) ≤
      t.rowAverage j fun x i s => rowTarget b.cStar κ k.δ K₄ b.P (t.variance x) i s := by
  obtain ⟨V,hV⟩ := variance_marks ht
  have hP : 0 < b.P := by linarith [hin.P_pos]
  have h₁ := row_average_marks ht hf r hm hin.pos_w hin.pos_v hM hT
    fun u s m => rowTarget b.cStar κ k.δ K₄ b.P (V m) u s
  have h₂ := row_average_marks ht hf r hm hin.pos_w hin.pos_v hM hT
    fun u s _ => (u:ℝ)*normalizedTilt (4*b.cStar) (baseVariance b p) s
  have h₃ := row_average_marks ht hf r hm hin.pos_w hin.pos_v hM hT
    fun u _ _ => gaussPrim b.cStar ((u:ℝ)/b.P)
  have e₁ : (t.rowAverage j fun x i s => rowTarget b.cStar κ k.δ K₄ b.P (t.variance x) i s) =
      t.rowAverage j fun x i s => rowTarget b.cStar κ k.δ K₄ b.P (V (D.marks x.1 x.2)) i s := by
    simp only [hV]
  have e₂ : t.linear j = t.rowAverage j fun _ u s =>
      (u:ℝ)*normalizedTilt (4*b.cStar) (baseVariance b p) s := rfl
  have hτ : R*p.budget b/p.scale ≤ R := by rw [div_le_iff₀ hS]; gcongr
  have hc₂ := law_cauchy D.mass (fun x => (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℝ))
    (fun x => (t.variance x:ℝ)-baseVariance b p) hin.mass_nonneg (by positivity) hE
    (cutoff_second hin hC hτ hR hS.le) hv
  have w₁ := hest.weighted
  have w₂ := hest.large
  unfold Tree.primitive
  rw [e₁,h₁,e₂,h₂,h₃]
  set T : D.Outcome → ℝ := fun x => (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℝ)
  set y := RowInput.freeScore r X p
  set e := RowInput.freeError r X p B k.δ
  have point (x : D.Outcome) :
      √(1+b.cStar*(baseVariance b p:ℝ))*(b.P*(D.mass x*gaussPrim b.cStar (T x/b.P)))-
        κ*(D.mass x*(T x*normalizedTilt (4*b.cStar) (baseVariance b p) (y x)))-
        (48*(D.mass x*(|T x| * |(t.variance x:ℝ)-baseVariance b p|))+
          (2000*k.δ*(b.P*(D.mass x*((e x)^2*lineWeight b.cStar (6+b.cStar) (y x))))+
            K₄*(b.P*(D.mass x*(if 3*k.δ < |e x| then (e x)^2 else 0))))) ≤
      D.mass x*rowTarget b.cStar κ k.δ K₄ b.P (V (D.marks x.1 x.2))
        (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2)) (y x) := by
    rw [← hV]
    have m := hin.mass_nonneg x
    have l₁ := root_near hc.1 (by linarith [hc.2]) (t.variance x) (baseVariance b p)
    have l₂ := tilt_variance (by linarith [hc.1] : 0 ≤ 4*b.cStar) (by linarith [hc.2])
      (t.variance x) (baseVariance b p) (y x)
    have l₃ : |b.P*gaussPrim b.cStar (T x/b.P)| ≤ |T x| := by
      rw [abs_mul,abs_of_pos hP]
      calc _ ≤ b.P*|T x/b.P| := mul_le_mul_of_nonneg_left (gaussPrim_abs hc.1 _) hP.le
        _ = _ := by rw [abs_div,abs_of_pos hP]; field_simp
    have k₁ : -(24*(|T x| * |(t.variance x:ℝ)-baseVariance b p|)) ≤
        (√(1+b.cStar*(t.variance x:ℝ))-√(1+b.cStar*(baseVariance b p:ℝ)))*
          (b.P*gaussPrim b.cStar (T x/b.P)) := by
      refine (abs_le.mp ?_).1
      rw [abs_mul]
      calc _ ≤ 24*|(t.variance x:ℝ)-baseVariance b p| * |T x| := by gcongr
        _ = _ := by ring
    have k₂ : κ*(T x*(normalizedTilt (4*b.cStar) (t.variance x) (y x)-
        normalizedTilt (4*b.cStar) (baseVariance b p) (y x))) ≤
        24*(|T x| * |(t.variance x:ℝ)-baseVariance b p|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hκ]
      calc _ ≤ 1*(|T x| * (24*|(t.variance x:ℝ)-baseVariance b p|)) := by gcongr
        _ = _ := by ring
    have k₃ : 0 ≤ rowTarget b.cStar κ k.δ K₄ b.P (t.variance x)
        (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2)) (y x)-
        (√(1+b.cStar*(baseVariance b p:ℝ))*(b.P*gaussPrim b.cStar (T x/b.P))-
          κ*(T x*normalizedTilt (4*b.cStar) (baseVariance b p) (y x))-
          (48*(|T x| * |(t.variance x:ℝ)-baseVariance b p|)+
          (2000*k.δ*(b.P*((e x)^2*lineWeight b.cStar (6+b.cStar) (y x)))+
            K₄*(b.P*(if 3*k.δ < |e x| then (e x)^2 else 0))))) := by
      have : rowTarget b.cStar κ k.δ K₄ b.P (t.variance x)
          (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2)) (y x) =
          √(1+b.cStar*(t.variance x:ℝ))*(b.P*gaussPrim b.cStar (T x/b.P))-
          κ*(T x*normalizedTilt (4*b.cStar) (t.variance x) (y x))-
          b.P*(2000*k.δ*((e x)^2*lineWeight b.cStar (6+b.cStar) (y x))+
            K₄*(if 3*k.δ < |e x| then (e x)^2 else 0)) := rfl
      rw [this]
      linarith
    have := mul_nonneg m k₃
    linarith
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset D.Outcome)) => point x
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hsum
  have u₁ := mul_le_mul_of_nonneg_left w₁ (by positivity : 0 ≤ 2000*k.δ)
  have u₂ := mul_le_mul_of_nonneg_left w₂ hK
  linarith

/-- The mean square of the free error of a row is bounded. -/
theorem square_average {t : Tree D X B p k} (ht : t.Good) (hf : ScoreFacts b B p k.C) {j : ℕ}
    {C C' R η : ℝ} (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n)
    (hin : RowInput r X p B k.δ C (R*p.budget b/p.scale) (R*p.budget b/b.P))
    (hest : RowEstimate r X p B k.δ C' η) (hU : 0 ≤ p.budget b) (hU' : p.budget b ≤ b.P)
    (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label) (hδ' : k.δ ≤ 1/20) (hη' : η ≤ 1) :
    (t.rowAverage j fun _ i s => ((i:ℝ)/b.P-s)^2) ≤ 2 := by
  have hP : 0 < b.P := by linarith [hin.P_pos]
  rw [row_average ht hf r hm hin.pos_w hin.pos_v hM hT fun u s => ((u:ℝ)/b.P-s)^2]
  have w₂ : ∑ x, D.mass x*(if 3*k.δ < |RowInput.freeError r X p B k.δ x| then
      (RowInput.freeError r X p B k.δ x)^2 else 0) ≤ 1 := by
    have h := hest.large
    have h₂ : η*p.budget b ≤ b.P*1 := by
      have := mul_le_mul hη' hU' hU (by norm_num : (0:ℝ) ≤ 1); linarith
    exact le_of_mul_le_mul_left (h.trans h₂) hP
  have h₁ : ∑ x : D.Outcome, D.mass x*
      (((recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℤ):ℝ)/b.P-RowInput.freeScore r X p x)^2 ≤
      ∑ x : D.Outcome, (D.mass x*(if 3*k.δ < |RowInput.freeError r X p B k.δ x| then
      (RowInput.freeError r X p B k.δ x)^2 else 0)+D.mass x) := by
    refine sum_le_sum fun x _ => ?_
    change D.mass x*(RowInput.freeError r X p B k.δ x)^2 ≤ _
    have m := hin.mass_nonneg x
    split_ifs with h
    · linarith
    · have : (RowInput.freeError r X p B k.δ x)^2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
      nlinarith
  rw [sum_add_distrib,hin.mass] at h₁
  linarith

end WindowMean
