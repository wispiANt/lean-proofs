module

public import Joined.Mean.LeafLaw

@[expose] public section

/-! 33.2 for one pair leaf of one tree: the two goals of `Tree.PairGoals` from the laws of the leaf. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs MeasureTheory
open ProbabilityTheory
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

theorem sample_variance {α β : Type} [Fintype α] [Fintype β] {c : α → ℝ} {d : β → ℝ} {k l m n : ℕ}
    {r ε P S L J : ℝ} {v : ℝ≥0} (h : PairSample c d k l m n r ε P S L J v) : (v:ℝ) ≤ 2*(S/P)^2 := by
  have h₁ := h.inner.2.2.2.2.2.1
  have h₂ := h.outer.2.2.2.2.2.1
  have hr := h.rows
  have hP := h.sizes.1
  rw [h.variance,div_pow,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ : 0 ≤ (∑ x, c x^2)+∑ y, d y^2 := by positivity
  have h₄ : (1-1/r)*((∑ x, c x^2)+∑ y, d y^2) ≤ 2*(r*S^2) := by
    have h₅ : 1-1/r ≤ 1 := by
      have : 0 ≤ 1/r := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h₅ h₃
    linarith
  calc _ ≤ 2*(r*S^2)*P^2 := by gcongr
    _ = _ := by ring

/-- The weights `h_q·w`, `4 ≤ q ≤ 24`, have common constants. -/
theorem plain_allowed : ∃ M v₀ : ℝ, 0 < v₀ ∧ ∀ q, 4 ≤ q → q ≤ 24 → ∀ (a : ℝ) (v : ℝ≥0), 0 ≤ a →
    a ≤ 1/2 → (v:ℝ) ≤ v₀ → AllowedWeight (fun t w => contrastWeight a q v t*w)
      ((contrastVariance a v).toNNReal) M (4/10) := by
  let bb : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let lb : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have one (u : ContDiffBump (0:ℝ)) {x : ℝ} (hx : |x| ≤ u.rIn) : u x = 1 :=
    u.one_of_mem_closedBall (by simpa using hx)
  have zero (u : ContDiffBump (0:ℝ)) {x : ℝ} (hx : u.rOut ≤ |x|) : u x = 0 :=
    u.zero_of_le_dist (by simpa using hx)
  have mem (u : ContDiffBump (0:ℝ)) (x : ℝ) : 0 ≤ u x ∧ u x ≤ 1 := ⟨u.nonneg,u.le_one⟩
  obtain ⟨M,v₀,-,hv₀,h⟩ := compact_contrast_weight_allowed_uniform 4 24 0 0 1 (fun x => 1-lb x) bb lb
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl one_pos (contDiff_const.sub lb.contDiff)
    bb.contDiff lb.contDiff (fun t => ⟨by linarith [(mem lb t).2],by linarith [(mem lb t).1]⟩) (mem bb)
    (mem lb) (fun t ht => one bb ht) (fun t ht => by rw [one lb ht,sub_self])
    (fun t ht => by rw [zero lb (by change (2:ℝ) ≤ _; linarith),sub_zero]) (fun t ht => zero bb ht.le)
    (fun w hw => zero lb hw)
  refine ⟨M,v₀,hv₀,fun q hq hq' a v ha ha' hv => ?_⟩
  have h₁ := h q hq hq' a v ha ha' hv
  have e : compensatedWeight (gaussianReal 0 (contrastVariance a v).toNNReal)
      (fun t => contrastWeight a q v t-0*contrastWeight a (4*q) v t) (fun x => 1-lb x) bb
      (fun t => 0*√(1+t^2)) lb 0 = fun t w => contrastWeight a q v t*w := by
    funext t w
    simp [compensatedWeight,contrastPrimitive]
  dsimp only at h₁
  rwa [e] at h₁

/-- What the two goals need about one pair leaf. `L` is the loss of `v` against `v₀` for one row. -/
structure LeafReady {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} (t : Tree D X B p k) (j : RowVertex)
    (κ K₄ v₃ L₁ L₂ η : ℝ) : Prop where
  good : t.Good
  score : ScoreFacts b B p k.C
  sizes : Sizes b p
  const : 0 ≤ k.C ∧ k.d = 24
  leaf : j ∈ t.leaves
  card : j.1.card = 2
  thin : p.scale/b.P ≤ v₃/2
  small : 0 < v₃ ∧ v₃ ≤ 1
  error : b.P*leafError b.P p.scale ≤ η
  target : ∀ l ∈ j.1, meanFactor b p*t.primitive l-κ*t.linear l-L₁ ≤
    t.rowAverage l fun x i s => rowTarget b.cStar κ k.δ K₄ b.P (t.variance x) i s
  linear : ∀ l ∈ j.1, -L₂ ≤ t.linearAt t.variance l-t.linear l
  square : ∀ l ∈ j.1, (t.rowAverage l fun _ i s => ((i:ℝ)/b.P-s)^2) ≤ 2

section Ready
variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants} {t : Tree D X B p k} {j : RowVertex}
  {κ K₄ v₃ L₁ L₂ η : ℝ}

theorem LeafReady.variance_le (h : LeafReady t j κ K₄ v₃ L₁ L₂ η) (x : D.Outcome) :
    (t.variance x:ℝ) ≤ v₃ := by
  have ht := h.good
  have hz := h.sizes
  have hS : 0 < p.scale := by linarith [hz.scale]
  have hP : 0 < b.P := by linarith [hz.scale_le]
  obtain ⟨h₁,-,-,-,h₅,h₆,-⟩ := ht.scales
  obtain ⟨i₁,i₂,A₁,A₂,B₁,B₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,-⟩ :=
    node_leaf_pair (k := b.K) (ht.pools j h.leaf) h.card (by nlinarith) (by nlinarith)
  refine (sample_variance (leaf_facts ht h.score h.const.1 h.const.2 h.leaf m₁ m₂ n₁₂ a₁ a₂ e₁ e₂
    d₁ d₂ x).sample).trans ?_
  have h₂ : 0 ≤ p.scale/b.P := by positivity
  have h₃ := h.small
  calc _ ≤ 2*(v₃/2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h.thin 2) (by norm_num)
    _ ≤ _ := by nlinarith

theorem LeafReady.pair (h : LeafReady t j κ K₄ v₃ L₁ L₂ η) {x y : ℕ} (hx : x ∈ j.1) (hy : y ∈ j.1)
    (hxy : x ≠ y) (f : ℕ → ℝ) : ∑ l ∈ j.1, f l = f x+f y := by
  have : j.1 = {x,y} := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [h.card,card_pair hxy])
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [this,sum_pair hxy]

theorem LeafReady.ratio (h : LeafReady t j κ K₄ v₃ L₁ L₂ η) :
    0 ≤ 1/((a.r:ℝ)-1) ∧ 1/((a.r:ℝ)-1) ≤ 1/2 := by
  have hr₀ : (16:ℝ) ≤ a.r := by exact_mod_cast h.sizes.rows
  exact ⟨div_nonneg zero_le_one (by linarith),
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)⟩

/-- From one outcome to the average. -/
theorem average_step {w f₁ f₂ s₁ s₂ g : D.Outcome → ℝ} (hw : ∀ x, 0 ≤ w x) (hw' : ∑ x, w x = 1)
    {c η : ℝ} (hc : 0 ≤ c) (hη : c ≤ η) (h : ∀ x, f₁ x+f₂ x-c*(2+(s₁ x+s₂ x)) ≤ g x)
    (h₁ : ∑ x, w x*s₁ x ≤ 2) (h₂ : ∑ x, w x*s₂ x ≤ 2) :
    (∑ x, w x*f₁ x)+(∑ x, w x*f₂ x)-6*η ≤ ∑ x, w x*g x := by
  have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset D.Outcome)) =>
    mul_le_mul_of_nonneg_left (h x) (hw x)
  have e : ∑ x, w x*(f₁ x+f₂ x-c*(2+(s₁ x+s₂ x))) = (∑ x, w x*f₁ x)+(∑ x, w x*f₂ x)-
      c*(2*(∑ x, w x)+((∑ x, w x*s₁ x)+∑ x, w x*s₂ x)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e,hw'] at hs
  have h₃ : c*(2*1+((∑ x, w x*s₁ x)+∑ x, w x*s₂ x)) ≤ c*6 := by gcongr; linarith
  linarith

/-- The first law: the weight `F` of 32.3. -/
theorem LeafReady.first (h : LeafReady t j κ K₄ v₃ L₁ L₂ η) {M T₀ C₀ : ℝ} (hη : 0 ≤ η)
    {F : ℝ → ℝ → ℝ≥0 → ℝ → ℝ → ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hF : ∀ (a q : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/2 → 1 ≤ q → q ≤ 6 → (v:ℝ) ≤ v₃ →
      AllowedWeight (F a q v) ((contrastVariance a v).toNNReal) M (1/10))
    (hmain : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {A C : Finset α} {B D : Finset β} {lo hi : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
      {c : α → ℝ} {d : β → ℝ} {r ε P S : ℝ} {v : ℝ≥0},
      PairFacts A C B D lo hi f g c d r ε P S (2*k.C) 12 v → (v:ℝ) ≤ v₃ → ∀ q, 1 ≤ q → q ≤ 6 →
      rowMean A B lo hi f c d P (rowTarget q κ k.δ K₄ P v)+
        rowMean C D lo hi g c d P (rowTarget q κ k.δ K₄ P v)-
          C₀*(P*sampleError ε P S)*(2+(meanSquare A B lo hi f c d P+meanSquare C D lo hi g c d P)) ≤
        (1-κ)*trialCentralPrimitive A C B D lo hi f g c d P (F (1/(r-1)) q v))
    (law : HasLaw t j M (1/10) T₀ η) :
    ∃ g₁ : ℝ, t.Attains T₀ j g₁ ∧ meanFactor b p*(∑ l ∈ j.1, t.primitive l)-
      κ*(∑ l ∈ j.1, t.linear l)-(2*L₁+(6*C₀+1)*η) ≤ (1-κ)*g₁ := by
  have ht := h.good
  have hz := h.sizes
  have hS : 0 < p.scale := by linarith [hz.scale]
  have hP : 0 < b.P := by linarith [hz.scale_le]
  have ha := h.ratio
  obtain ⟨k₁,k₂,E₁,E₂,G₁,G₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,U,V,-,-,at₁⟩ := law
    (fun x => F (1/((a.r:ℝ)-1)) b.cStar (t.variance x))
    fun x => hF _ _ _ ha.1 ha.2 hz.star.1 hz.star.2 (h.variance_le x)
  refine ⟨_,at₁,?_⟩
  have hx (x : D.Outcome) := hmain (leaf_facts ht h.score h.const.1 h.const.2 h.leaf m₁ m₂ n₁₂ a₁ a₂
    e₁ e₂ d₁ d₂ x) (h.variance_le x) b.cStar hz.star.1 hz.star.2
  have gain : 0 ≤ ∑ x, D.mass x*weightGain E₁ E₂ G₁ G₂ (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
      (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff) b.P
      (F (1/((a.r:ℝ)-1)) b.cStar (t.variance x)) (U x) (V x) :=
    sum_nonneg fun x _ => mul_nonneg (ht.mass_nonneg x) (weightGain_nonneg _ _ _ _ _ _ _ _ hP
      (hF _ _ _ ha.1 ha.2 hz.star.1 hz.star.2 (h.variance_le x)) _ _)
  have r₁ := h.target _ m₁
  have r₂ := h.target _ m₂
  have s₁ := h.square _ m₁
  have s₂ := h.square _ m₂
  rw [rowAverage_rowMean t _ _ E₁ G₁ a₁ e₁] at r₁ s₁
  rw [rowAverage_rowMean t _ _ E₂ G₂ a₂ e₂] at r₂ s₂
  have err₀ : 0 ≤ C₀*(b.P*leafError b.P p.scale) := by
    unfold leafError sampleError; positivity
  have step := average_step ht.mass_nonneg ht.mass_one err₀
    (mul_le_mul_of_nonneg_left h.error hC₀) hx s₁ s₂
  simp only [mul_left_comm (D.mass _) (1-κ),← mul_sum] at step
  rw [h.pair m₁ m₂ n₁₂,h.pair m₁ m₂ n₁₂]
  simp only [mul_add,sum_add_distrib]
  have h₁ := mul_nonneg (by linarith : 0 ≤ 1-κ) gain
  have h₂ := mul_nonneg hκ hη
  rw [mul_sub,mul_add]
  linarith

/-- The second law: the weight `h_{4c}`, with the gain. -/
theorem LeafReady.second (h : LeafReady t j κ K₄ v₃ L₁ L₂ η) {M T₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hv : v₃ ≤ 1/768)
    (hF : ∀ q, 4 ≤ q → q ≤ 24 → ∀ (a : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/2 → (v:ℝ) ≤ v₃ →
      AllowedWeight (fun t w => contrastWeight a q v t*w) ((contrastVariance a v).toNNReal) M (4/10))
    (htilt : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {A C : Finset α} {B D : Finset β} {lo hi : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
      {c : α → ℝ} {d : β → ℝ} {r ε P S : ℝ} {v : ℝ≥0},
      PairFacts A C B D lo hi f g c d r ε P S (2*k.C) 12 v → 24*(v:ℝ) ≤ 1/32 → ∀ q, 1 ≤ q → q ≤ 24 →
      rowMean A B lo hi f c d P (fun i x => (i:ℝ)*normalizedTilt q v x)+
        rowMean C D lo hi g c d P (fun i x => (i:ℝ)*normalizedTilt q v x)-
          C₀*(P*sampleError ε P S)*(2+(meanSquare A B lo hi f c d P+meanSquare C D lo hi g c d P)) ≤
        trialCentralPrimitive A C B D lo hi f g c d P (fun t w => contrastWeight (1/(r-1)) q v t*w))
    (law : HasLaw t j M (4/10) T₀ η) :
    ∃ G : D.Outcome → ℝ, t.IsGain j G ∧ ∃ g₂ : ℝ, t.Attains T₀ j g₂ ∧
      (∑ l ∈ j.1, t.linear l)+(∑ x, D.mass x*G x)-(2*L₂+(6*C₀+1)*η) ≤ g₂ := by
  have ht := h.good
  have hz := h.sizes
  have hS : 0 < p.scale := by linarith [hz.scale]
  have hP : 0 < b.P := by linarith [hz.scale_le]
  have ha := h.ratio
  obtain ⟨k₁,k₂,E₁,E₂,G₁,G₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,U,V,u₁,u₂,at₁⟩ := law
    (fun x u w => contrastWeight (1/((a.r:ℝ)-1)) (4*b.cStar) (t.variance x) u*w)
    fun x => hF _ (by linarith [hz.star.1]) (by linarith [hz.star.2]) _ _ ha.1 ha.2 (h.variance_le x)
  refine ⟨_,⟨k₁,k₂,E₁,E₂,G₁,G₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,
    fun x => ⟨U x,V x,u₁ x,u₂ x,rfl⟩⟩,_,at₁,?_⟩
  have hx (x : D.Outcome) := htilt (leaf_facts ht h.score h.const.1 h.const.2 h.leaf m₁ m₂ n₁₂ a₁ a₂
    e₁ e₂ d₁ d₂ x) (by linarith [h.variance_le x]) (4*b.cStar) (by linarith [hz.star.1])
    (by linarith [hz.star.2])
  have r₁ := h.linear _ m₁
  have r₂ := h.linear _ m₂
  have s₁ := h.square _ m₁
  have s₂ := h.square _ m₂
  unfold Tree.linearAt at r₁ r₂
  rw [rowAverage_rowMean t _ _ E₁ G₁ a₁ e₁] at r₁ s₁
  rw [rowAverage_rowMean t _ _ E₂ G₂ a₂ e₂] at r₂ s₂
  have err₀ : 0 ≤ C₀*(b.P*leafError b.P p.scale) := by
    unfold leafError sampleError; positivity
  have step := average_step ht.mass_nonneg ht.mass_one err₀
    (mul_le_mul_of_nonneg_left h.error hC₀) hx s₁ s₂
  rw [h.pair m₁ m₂ n₁₂]
  simp only [mul_add,sum_add_distrib]
  change _+(∑ x, D.mass x*weightGain E₁ E₂ G₁ G₂ (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
      (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff) b.P
      (fun u w => contrastWeight (1/((a.r:ℝ)-1)) (4*b.cStar) (t.variance x) u*w) (U x) (V x))-_ ≤ _
  linarith

end Ready

end WindowMean
