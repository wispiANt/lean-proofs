module

public import Joined.Leaf.Facts
public import Joined.Leaf.Statements
public import Joined.Mean.MovingTilt

@[expose] public section

/-! 32.7(b): the leaf with three rows, from `moving_bias_leaf`, with a loss `O(B)`. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

section One
variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

theorem cutoff_mul_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (ψ : ℤ → ℝ) (w : ℝ) (Y : Finset α)
    (U : Finset β) :
    trialConditionalCutoff l h f (fun i => ψ i*w) Y U = trialConditionalCutoff l h f ψ Y U*w := by
  unfold trialConditionalCutoff
  rw [add_mul,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- `linearAt` with the variance of the free labels as a mean of `tripleRow`. -/
theorem linearAt_tripleRow (t : Tree D X B p k) (v : D.Outcome → ℝ≥0) (j : ℕ)
    (A : Row (D.Aᶜ.card)) (E : Row ((univ.map D.label)ᶜ.card)) (hA : A.card = b.K)
    (hE : E.card+(t.recipients {j}).card = b.g) :
    t.linearAt v j = ∑ x, D.mass x*tripleRow A E (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
      (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows)
      (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff) b.P
      (normalizedTilt (4*b.cStar) (v x)) := by
  have hE' : b.g-(t.recipients {j}).card = E.card := by omega
  unfold Tree.linearAt Tree.rowAverage tripleRow LastTools.smean
  rw [hE',hA]
  simp only [cutoff_mul_right]

/-- One row: the variance of the free labels against `v₀`. -/
theorem linearAt_near {t : Tree D X B p k} (ht : t.Good) (hf : ScoreFacts b B p k.C) {j : ℕ}
    {C R E : ℝ} (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n)
    (hin : RowInput r X p B k.δ C (R*p.budget b/p.scale) (R*p.budget b/b.P)) (hC : 1 ≤ C)
    (hR : 1 ≤ R) (hS : 0 < p.scale) (hU : p.budget b ≤ p.scale) (hM : D.M ⊆ D.A)
    (hT : D.T ⊆ univ.map D.label) (hc : 0 ≤ b.cStar ∧ b.cStar ≤ 6) (hE : 0 ≤ E)
    (hv : ∑ x, D.mass x*((t.variance x:ℝ)-baseVariance b p)^2 ≤ E^2) :
    |t.linearAt t.variance j-t.linear j| ≤ 48*(R*C)*(p.scale*E) := by
  obtain ⟨V,hV⟩ := variance_marks ht
  have h₁ := row_average_marks ht hf r hm hin.pos_w hin.pos_v hM hT
    fun u s m => (u:ℝ)*normalizedTilt (4*b.cStar) (V m) s
  have h₂ := row_average_marks ht hf r hm hin.pos_w hin.pos_v hM hT
    fun u s _ => (u:ℝ)*normalizedTilt (4*b.cStar) (baseVariance b p) s
  have e₁ : t.linearAt t.variance j = t.rowAverage j fun x u s =>
      (u:ℝ)*normalizedTilt (4*b.cStar) (V (D.marks x.1 x.2)) s := by
    unfold Tree.linearAt; simp only [hV]
  have e₂ : t.linear j = t.rowAverage j fun _ u s =>
      (u:ℝ)*normalizedTilt (4*b.cStar) (baseVariance b p) s := rfl
  have hτ : R*p.budget b/p.scale ≤ R := by rw [div_le_iff₀ hS]; gcongr
  have hc₂ := law_cauchy D.mass (fun x => (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℝ))
    (fun x => (t.variance x:ℝ)-baseVariance b p) hin.mass_nonneg (by positivity) hE
    (cutoff_second hin hC hτ hR hS.le) hv
  rw [e₁,h₁,e₂,h₂,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x : D.Outcome, 24*(D.mass x*(|(recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℝ)| *
        |(t.variance x:ℝ)-baseVariance b p|)) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hin.mass_nonneg x),hV]
        have hl := tilt_variance (by linarith [hc.1] : 0 ≤ 4*b.cStar) (by linarith [hc.2])
          (V (D.marks x.1 x.2)) (baseVariance b p) (RowInput.freeScore r X p x)
        have := mul_le_mul_of_nonneg_left hl
          (mul_nonneg (hin.mass_nonneg x) (abs_nonneg (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2):ℝ)))
        linarith
    _ ≤ 24*(2*R*C*p.scale*E) := by rw [← mul_sum]; gcongr
    _ = _ := by ring

end One

/-- **`TripleLeaf`** from the comparison of `v` with `v₀`. -/
theorem triple_leaf {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hvar : VarianceStep s K p) : TripleLeaf s K p := by
  intro β H₁ C hβ hβ' hH hC δ hδ hδ' Q hQ he
  obtain ⟨C₁,C',hC₁,hset⟩ := row_setting h
  obtain ⟨R,hR,hset⟩ := hset C β hC hβ hβ'
  obtain ⟨U,V,hU,hV,hleaf⟩ := moving_bias_leaf C 6 (by linarith) (by norm_num)
  set D₁ : ℝ := 2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*C))) with hD₁
  have hD₁' : 0 ≤ D₁ := by positivity
  set c₀ : ℝ := 1+(3*(2*H₁+1)+3*(1+D₁)) with hc₀
  have hc₀' : 0 ≤ c₀ := by positivity
  refine ⟨U*c₀+3*(48*(R*C₁)),max 1 (V*c₀),by positivity,le_max_left _ _,?_⟩
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  filter_upwards [hset H₁ Q (by omega) δ hδ hδ' 1 one_pos,
    hvar β H₁ C hβ hβ' hH hC δ hδ hδ' Q hQ he 1 one_pos,sizes_eventually h,
    hPT.eventually_ge_atTop 1152,
    eventually_power_gap hPT (show (11/10:ℝ) < 2 by norm_num) (23040*Q)]
    with i hset hvar hz hP hgap X hX D hD hs t ht j hj hj3
  let b := Split.pure (s.params i) (K i)
  change 1152 ≤ b.P at hP
  change 23040*Q*b.P^(11/10:ℝ) ≤ b.P^(2:ℝ) at hgap
  have hB : 1 ≤ (p i).budget b := hz.budget
  have hS : 0 < (p i).scale := by linarith [hz.scale]
  have hsub := (ht.layout.2.1 j hj).2
  have hv := hvar X hX D hD hs t ht
  rw [one_mul] at hv
  have hrow (l) (hl : l ∈ j.1) : |t.linearAt t.variance l-t.linear l| ≤
      48*(R*C₁)*(p i).budget b := by
    obtain ⟨r,hin,-⟩ := (hset X hX D _ hD hs t ht l (hsub hl)).row
    have := linearAt_near ht hX r hz.inside hin hC₁ hR hS hz.budget_le hD.holes_sub hD.repeats_sub
      ⟨by linarith [hz.star.1],hz.star.2⟩ (by positivity) hv
    rwa [mul_div_cancel₀ _ hS.ne'] at this
  have hM : 384*6*((10*Q*lowClip b:ℕ):ℝ) ≤ b.P^2 := by
    have h₁ : ((lowClip b:ℕ):ℝ) ≤ b.P^(11/10:ℝ) := Nat.floor_le (by positivity)
    rw [Real.rpow_two] at hgap
    have := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 23040*Q)
    push_cast
    linarith
  have hQ₀ : (1:ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  obtain ⟨i₁,i₂,i₃,A₁,A₂,A₃,E₁,E₂,E₃,m₁,m₂,m₃,n₁₂,n₁₃,n₂₃,a₁,a₂,a₃,e₁,e₂,e₃,cap,hc₁,hc₂⟩ :=
    hleaf D.mass ht.mass_nonneg (fun x : D.Outcome => t.σ x.1) (fun x => t.τ x.2)
      (initialSegment (s.params i).n b.m) t.slots j.1 (fun l => (t.recipients {l}).card)
      (p i).coeff b.K b.g (lowClip b) (10*Q*lowClip b) Q 12 (p i).intercept δ (δ/(100*Q)) b.P
      (s.family i) ht.mass_one (by omega) (p i).scale t.width (4*b.P^(1/100:ℝ)) (2*H₁+1)
      (by have := ht.scales; norm_num at this ⊢; exact this) (by linarith) hM hX.score hX.shifted
      hX.inside hX.outside hX.bound hX.energy
      (by have : 0 ≤ δ/(100*Q) := by positivity
          linarith) D₁ (ht.bias j hj) hj3 (ht.pools j hj) (by linarith) (ht.moments j hj)
      (4*b.cStar) (by linarith [hz.star.1]) (by linarith [hz.star.2])
  have hj₁ : j.1 = {i₁,i₂,i₃} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hj3,card_insert_of_notMem (by simp [n₁₂,n₁₃]),card_pair n₂₃]
  refine ⟨(∑ l ∈ j.1, t.linearAt t.variance l)-U*c₀,⟨cap,?_,?_⟩,?_⟩
  · refine le_trans (le_of_eq ?_) hc₁
    rw [hj₁,sum_insert (by simp [n₁₂,n₁₃]),sum_pair n₂₃,
      linearAt_tripleRow t _ i₁ A₁ E₁ a₁ e₁,linearAt_tripleRow t _ i₂ A₂ E₂ a₂ e₂,
      linearAt_tripleRow t _ i₃ A₃ E₃ a₃ e₃,← sum_add_distrib,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun x _ => by rw [← mul_add,← mul_add,← add_assoc]; rfl
  · have hx : Tree.exponent j = 16 := by simp [Tree.exponent,hj3]
    rw [hx,ite_eq_left hj3]
    refine hc₂.trans ?_
    have : b.P^(16:ℝ) = b.P^16 := by exact_mod_cast Real.rpow_natCast b.P 16
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have h₁ : ∑ l ∈ j.1, t.linear l ≤ ∑ l ∈ j.1, (t.linearAt t.variance l+
        48*(R*C₁)*(p i).budget b) := sum_le_sum fun l hl => by
      linarith [(abs_le.mp (hrow l hl)).1]
    rw [sum_add_distrib,sum_const,hj3,nsmul_eq_mul] at h₁
    push_cast at h₁
    have h₂ : U*c₀ ≤ U*c₀*(p i).budget b := le_mul_of_one_le_right (by positivity) hB
    linarith

end WindowMean
