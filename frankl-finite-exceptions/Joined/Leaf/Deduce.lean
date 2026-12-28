module

public import Joined.Leaf.Choice
public import Joined.Leaf.Facts
public import Joined.Leaf.Mix

@[expose] public section

/-! §33.3: `LeafStep` (both tilts) and `GainStep` (uniform designs) from the statements for
one leaf. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

section One
variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- One tree: the convex combination of the two laws, `θ = 3/r` for odd `r`. -/
theorem leaf_goals (t : Tree D X B p k) (ht : t.Good) {κ T₀ ℓ c η U U₃ sh : ℝ}
    (hr : 1 ≤ a.r) (hr' : 6/κ ≤ a.r) (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hm : meanFactor b p ≤ 2)
    (hB : 0 ≤ p.budget b) (hc : 0 ≤ c) (hη : 0 ≤ η) (hU₃ : 0 ≤ U₃) (hℓ : 0 ≤ ℓ)
    (hrow : ∀ j ∈ range a.r, RowFacts t c η U j)
    (hsh : 1/(a.r:ℝ)*∑ j ∈ range a.r, D.rowShift X p.coeff (t.recipients {j}) = sh)
    (γ : RowVertex → ℝ) (hγ : ∀ i ∈ t.leaves, i.1.card = 2 → 0 ≤ γ i)
    (h₂ : ∀ i ∈ t.leaves, i.1.card = 2 → t.PairGoals κ T₀ ℓ (γ i) i)
    (h₃ : ∀ i ∈ t.leaves, i.1.card = 3 → ∃ g, t.Attains T₀ i g ∧
      (∑ l ∈ i.1, t.linear l) - U₃*p.budget b ≤ g) :
    LeafGoals t T₀ (meanFactor b p*(testMean b B p k.Q k.δ+sh)+
        κ/2*((∑ i ∈ t.leaves with i.1.card = 2, γ i)/a.r))
      (2*ℓ+(4*η+(26*c+2*U₃)/a.r)*p.budget b) := by
  classical
  obtain ⟨-,hV,-,hodd,-,-,-⟩ := ht.layout
  have hR : (0:ℝ) < a.r := by exact_mod_cast hr
  choose! g₁ g₂ hg using h₂
  choose! g₃ hg₃ using h₃
  set V := t.leaves.filter fun i => i.1.card = 2 with hVdef
  set W := t.leaves.filter fun i => i.1.card = 3 with hWdef
  have hsplit (f : RowVertex → ℝ) : ∑ i ∈ t.leaves, f i = ∑ i ∈ V, f i+∑ i ∈ W, f i := by
    rw [← sum_filter_add_sum_filter_not t.leaves fun i => i.1.card = 2]
    congr 1
    refine sum_congr (filter_congr fun i hi => ?_) fun _ _ => rfl
    rcases (hV i hi).1 with h | h <;> simp [h]
  let G₁ (i : RowVertex) : ℝ := if i.1.card = 3 then g₃ i else g₁ i
  let G₂ (i : RowVertex) : ℝ := if i.1.card = 3 then g₃ i else g₂ i
  have hsub (i) (hi : i ∈ t.leaves) : ∀ j ∈ i.1, j ∈ range a.r := fun j hj => (hV i hi).2 hj
  have hMV (i) (hi : i ∈ V) := mem_filter.mp hi
  have hMW (i) (hi : i ∈ W) := mem_filter.mp hi
  let s (i : RowVertex) := ∑ j ∈ i.1, D.rowShift X p.coeff (t.recipients {j})
  have hcb : 0 ≤ c*p.budget b := mul_nonneg hc hB
  have hWc : (W.card:ℝ) ≤ 1 := by
    have : W.card = a.r%2 := hodd
    exact_mod_cast (show W.card ≤ 1 by omega)
  have hcard : 2*(V.card:ℝ)+3*W.card = a.r := by
    have h₁ := ht.sum_leaves fun _ => 1
    rw [hsplit] at h₁
    simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at h₁
    rw [sum_congr rfl fun i hi => by rw [(hMV i hi).2],
      sum_congr (s₁ := W) rfl fun i hi => by rw [(hMW i hi).2]] at h₁
    simp only [sum_const,nsmul_eq_mul] at h₁
    push_cast at h₁
    linarith
  have hθ : 3*(W.card:ℝ)/a.r ≤ κ/2 := by
    rw [div_le_iff₀ hκ] at hr'
    rw [div_le_iff₀ hR]
    linarith
  have hsum : ∑ i ∈ V, s i+∑ i ∈ W, s i = a.r*sh := by
    rw [← hsplit,ht.sum_leaves,← hsh]
    field_simp
  have hshl : -(c*p.budget b) ≤ sh := by
    have : ∑ _j ∈ range a.r, -(c*p.budget b) ≤
        ∑ j ∈ range a.r, D.rowShift X p.coeff (t.recipients {j}) :=
      sum_le_sum fun j hj => (abs_le.mp (hrow j hj).shift).1
    rw [sum_const,card_range,nsmul_eq_mul] at this
    rw [← hsh,one_div,inv_mul_eq_div,le_div_iff₀ hR]
    linarith
  obtain ⟨u,hu,hu',hle⟩ := mix_leaves V W a.r (3*(W.card:ℝ)/a.r) κ U (meanFactor b p)
    (testMean b B p k.Q k.δ) sh (c*p.budget b) ((3*c+U₃)*p.budget b) ℓ (2*(η*p.budget b))
    G₁ G₂ (fun i => ∑ j ∈ i.1, t.primitive j) (fun i => ∑ j ∈ i.1, t.linear j) s γ hR hWc
    (div_mul_cancel₀ _ hR.ne') hcard hκ hκ' hθ (Real.sqrt_nonneg _) hm hcb
    (by positivity) hℓ (by positivity)
    (fun i hi => by
      have e : G₁ i = g₁ i := by simp [G₁,(hMV i hi).2]
      rw [e]; exact (hg i (hMV i hi).1 (hMV i hi).2).2.2.1)
    (fun i hi => by
      have e : G₂ i = g₂ i := by simp [G₂,(hMV i hi).2]
      rw [e]; exact (hg i (hMV i hi).1 (hMV i hi).2).2.2.2)
    (fun i hi => by
      have h := sum_le_sum fun j hj => (hrow j (hsub i (hMV i hi).1 j hj)).primitive
      simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,(hMV i hi).2] at h
      push_cast at h
      exact h)
    (fun i hi => by
      have h : ∑ j ∈ i.1, t.linear j ≤ ∑ _j ∈ i.1, (U+c*p.budget b) := sum_le_sum fun j hj => by
        have := (abs_le.mp (hrow j (hsub i (hMV i hi).1 j hj)).linear).2
        linarith
      rw [sum_const,(hMV i hi).2,nsmul_eq_mul] at h
      push_cast at h
      linarith)
    (fun i hi => hγ i (hMV i hi).1 (hMV i hi).2)
    (fun i hi => by
      have e₁ : G₁ i = g₃ i := by simp [G₁,(hMW i hi).2]
      have e₂ : G₂ i = g₃ i := by simp [G₂,(hMW i hi).2]
      refine ⟨?_,e₂.trans e₁.symm⟩
      have h : ∑ _j ∈ i.1, (U-c*p.budget b) ≤ ∑ j ∈ i.1, t.linear j := sum_le_sum fun j hj => by
        have := (abs_le.mp (hrow j (hsub i (hMW i hi).1 j hj)).linear).1
        linarith
      rw [sum_const,(hMW i hi).2,nsmul_eq_mul] at h
      push_cast at h
      have h' := (hg₃ i (hMW i hi).1 (hMW i hi).2).2
      rw [e₁]
      linarith)
    (fun i hi => by
      have h : s i ≤ ∑ _j ∈ i.1, c*p.budget b := sum_le_sum fun j hj =>
        (abs_le.mp (hrow j (hsub i (hMW i hi).1 j hj)).shift).2
      rw [sum_const,(hMW i hi).2,nsmul_eq_mul] at h
      push_cast at h
      exact h) hshl hsum
  refine ⟨G₁,G₂,u,hu,hu',?_,?_,?_⟩
  · intro i hi
    rcases (hV i hi).1 with h | h
    · have e : G₁ i = g₁ i := by simp [G₁,h]
      rw [e]; exact (hg i hi h).1
    · have e : G₁ i = g₃ i := by simp [G₁,h]
      rw [e]; exact (hg₃ i hi h).1
  · intro i hi
    rcases (hV i hi).1 with h | h
    · have e : G₂ i = g₂ i := by simp [G₂,h]
      rw [e]; exact (hg i hi h).2.1
    · have e : G₂ i = g₃ i := by simp [G₂,h]
      rw [e]; exact (hg₃ i hi h).1
  · rw [hsplit,hsplit]
    refine hle.trans (le_of_eq ?_)
    ring

end One

variable {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ} {p : (i : ℕ) → PrecisionScore (s.params i).n}

theorem mean_factor_le (h : LongCounterexample δ₀ s K p) :
    ∀ᶠ i in atTop, meanFactor (Split.pure (s.params i) (K i)) (p i) ≤ 2 := by
  obtain ⟨_,-,hF⟩ := long_facts h
  filter_upwards [hF (1/12) (by norm_num),location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1]
    with i hF hcs
  unfold meanFactor
  rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  have hK : (0:ℝ) < (Split.pure (s.params i) (K i)).K := lt_of_lt_of_le one_pos hF.K_pos
  have h1 : (1 - 1/((s.params i).r:ℝ))*(p i).scale^2/(Split.pure (s.params i) (K i)).K ≤ 1/12 := by
    rw [div_le_iff₀ hK]
    have h2 : (1 - 1/((s.params i).r:ℝ)) ≤ 1 := by
      linarith [show 0 ≤ 1/((s.params i).r:ℝ) by positivity]
    exact (mul_le_of_le_one_left (sq_nonneg _) h2).trans hF.scale_le
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (Split.pure (s.params i) (K i)).cStar by linarith [hcs.1])
  linarith [hcs.2]

/-- The sum over the leaves along the sequence, for any pair goals with constant `κ`. -/
theorem sum_leaves_step (h : LongCounterexample δ₀ s K p) (h₃ : TripleLeaf s K p)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) {shift : ℕ → ℕ → ℝ} (hd : HasDesigns s K p β shift)
    {κ H₁ C : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hH : 0 ≤ H₁) (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1/20) {Q : ℕ} (hQ : 12000 < Q) (he : Even Q) {T₀ : ℝ} (hT : 1 ≤ T₀) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
      ∃ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
        D.Sorted ∧
      ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,24⟩, t.Good → ∀ (ℓ : ℝ) (γ : RowVertex → ℝ),
        0 ≤ ℓ → (∀ i ∈ t.leaves, i.1.card = 2 → 0 ≤ γ i) →
        (∀ i ∈ t.leaves, i.1.card = 2 → t.PairGoals κ T₀ ℓ (γ i) i) →
        LeafGoals t T₁ (meanFactor b (p i)*(testMean b (s.family i) (p i) Q δ+shift Q i)+
            κ/2*((∑ i ∈ t.leaves with i.1.card = 2, γ i)/(s.params i).r))
          (2*ℓ+η*(p i).budget b) := by
  obtain ⟨c,hc,hrow⟩ := row_facts h C β hC hβ hβ'
  obtain ⟨U₃,T₃,hU₃,hT₃,h₃⟩ := h₃ β H₁ C hβ hβ' hH hC δ hδ hδ' Q hQ he
  refine ⟨max T₀ T₃,hT.trans (le_max_left _ _),fun η hη => ?_⟩
  have hRe : ∀ᶠ i in atTop, max (6/κ) (2*(26*c+2*U₃)/η) ≤ ((s.params i).r:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp h.1.2.1).eventually_ge_atTop _
  obtain ⟨C₁,-,hroom⟩ := design_room h
  filter_upwards [hrow H₁ Q (by omega) δ hδ hδ' (η/8) (by positivity),h₃,hd Q hQ,hRe,
    mean_factor_le h,sizes_eventually h,h.1.2.1.eventually_ge_atTop (20*Q),
    hroom Q (by omega) 1 one_pos] with i hrow h₃ hd hR hm hz hr hroom b X hX
  obtain ⟨ρ,-,hroom⟩ := hroom
  obtain ⟨U,hrow⟩ := hrow
  obtain ⟨D,q,hD,hs,hsl,hinc,hshift⟩ := hd X hX.inside hX.outside
  refine ⟨D,hD,hs,fun t ht ℓ γ hℓ hγ h₂ => ?_⟩
  have hrow := hrow X hX D _ hD hs t ht
  have hB : 0 ≤ (p i).budget b := by linarith [hz.budget]
  have hP : 0 ≤ b.P := by linarith [hz.scale,hz.scale_le]
  have hS : 0 ≤ (p i).scale := by linarith [hz.scale]
  have hq : 20 ≤ (s.params i).r/Q := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  obtain ⟨hd',hu,hl,hr'⟩ := root_split ht hz.rows hq
  have hr₀ : 16 ≤ (s.params i).r := hz.rows
  have hR₀ : (0:ℝ) < (s.params i).r := by exact_mod_cast (by omega : 0 < (s.params i).r)
  have hg (j) (hj : j ∈ range (s.params i).r) : (t.recipients {j}).card ≤ b.g := by
    obtain ⟨-,⟨r⟩⟩ := exists_row t ht rfl hD hroom hq hj
    have := r.cardB
    omega
  have hsh := mean_shift t hd' hu (by omega) (by omega) hX hD hsl hg hinc
  obtain ⟨g₁,g₂,u,hu₀,hu₁,c₁,c₂,hle⟩ := leaf_goals t ht (T₀ := max T₀ T₃) (sh := shift Q i)
    (by omega) ((le_max_left _ _).trans hR) hκ hκ' hm hB hc (by positivity) hU₃ hℓ hrow
    (hsh.trans hshift.symm) γ hγ
    (fun i hi hi' => by
      obtain ⟨g₁,g₂,a₁,a₂,a₃,a₄⟩ := h₂ i hi hi'
      exact ⟨g₁,g₂,a₁.mono (le_max_left _ _) hP hS,a₂.mono (le_max_left _ _) hP hS,a₃,a₄⟩)
    (fun j hj hj' => by
      obtain ⟨g,a₁,a₂⟩ := h₃ X hX D hD hs t ht j hj hj'
      exact ⟨g,a₁.mono (le_max_right _ _) hP hS,a₂⟩)
  refine ⟨g₁,g₂,u,hu₀,hu₁,c₁,c₂,hle.trans ?_⟩
  have hsmall : 4*(η/8)+(26*c+2*U₃)/(s.params i).r ≤ η := by
    have h₁ := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hη] at h₁
    have : (26*c+2*U₃)/(s.params i).r ≤ η/2 := by
      rw [div_le_iff₀ hR₀]; linarith
    linarith
  have := mul_le_mul_of_nonneg_right hsmall hB
  linarith

/-- **`LeafStep`** for the row mean of any choice of designs. -/
theorem leaf_step (h : LongCounterexample δ₀ s K p) (h₂ : PairLeaf s K p) (h₃ : TripleLeaf s K p)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) {shift : ℕ → ℕ → ℝ} (hd : HasDesigns s K p β shift) :
    LeafStep s K p shift := by
  obtain ⟨κ,hκ,hκ',h₂⟩ := h₂ β hβ hβ'
  intro H₁ C hH hC
  obtain ⟨A,δ₁,hA,hδ₁,hδ₁',h₂⟩ := h₂ H₁ C hH hC
  refine ⟨2*A,δ₁,by positivity,hδ₁,hδ₁',fun δ hδ hδ' => ?_⟩
  obtain ⟨Q₀,h₂⟩ := h₂ δ hδ hδ'
  refine ⟨Q₀,fun Q hQ hQ' he => ?_⟩
  obtain ⟨T₀,hT,h₂⟩ := h₂ Q hQ hQ' he
  obtain ⟨T₁,hT₁,hstep⟩ := sum_leaves_step h h₃ hβ hβ' hd hκ hκ' hH hC hδ (hδ'.trans_le hδ₁')
    hQ' he hT
  refine ⟨β,24,T₁,hβ,hβ',hT₁,fun η hη => ?_⟩
  filter_upwards [h₂ (η/4) (by positivity),hstep (η/2) (by positivity),sizes_eventually h]
    with i h₂ hstep hz b X hX
  have hB : 0 ≤ (p i).budget b := by linarith [hz.budget]
  obtain ⟨D,hD,hs,hstep⟩ := hstep X hX
  refine ⟨D,hD,fun t ht => ?_⟩
  obtain ⟨g₁,g₂,u,hu,hu',c₁,c₂,hle⟩ := hstep t ht ((A*δ+η/4)*(p i).budget b) (fun _ => 0)
    (by positivity) (fun _ _ _ => le_rfl) fun j hj hj' => h₂ X hX D hD hs t ht j hj hj'
  refine ⟨g₁,g₂,u,hu,hu',c₁,c₂,le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))⟩
  · simp only [sum_const_zero,zero_div,mul_zero,add_zero]; rfl
  · ring

/-- **`GainStep`** for the row mean of any choice of designs. -/
theorem gain_step (h : LongCounterexample δ₀ s K p) (h₂ : PairLeafGain s K p)
    (h₃ : TripleLeaf s K p) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) {shift : ℕ → ℕ → ℝ}
    (hd : HasDesigns s K p β shift) : GainStep s K p shift := by
  obtain ⟨κ,hκ,hκ',h₂⟩ := h₂ β hβ hβ'
  intro H₁ C hH hC
  obtain ⟨A,δ₁,hA,hδ₁,hδ₁',h₂⟩ := h₂ H₁ C hH hC
  refine ⟨2*A,δ₁,κ/2,by positivity,hδ₁,hδ₁',by positivity,fun δ hδ hδ' => ?_⟩
  obtain ⟨Q₀,h₂⟩ := h₂ δ hδ hδ'
  refine ⟨Q₀,fun Q hQ hQ' he => ?_⟩
  obtain ⟨T₀,hT,h₂⟩ := h₂ Q hQ hQ' he
  obtain ⟨T₁,hT₁,hstep⟩ := sum_leaves_step h h₃ hβ hβ' hd hκ hκ' hH hC hδ (hδ'.trans_le hδ₁')
    hQ' he hT
  refine ⟨β,24,T₁,hβ,hβ',hT₁,fun η hη => ?_⟩
  filter_upwards [h₂ (η/4) (by positivity),hstep (η/2) (by positivity),sizes_eventually h]
    with i h₂ hstep hz b X hX
  have hB : 0 ≤ (p i).budget b := by linarith [hz.budget]
  have hP : 0 < b.P := by linarith [hz.scale,hz.scale_le]
  obtain ⟨D,hD,hs,hstep⟩ := hstep X hX
  refine ⟨D,hD,fun t ht => ?_⟩
  have h₂ := h₂ X hX D hD hs t ht
  choose! G hG hp using h₂
  refine ⟨G,hG,?_⟩
  obtain ⟨g₁,g₂,u,hu,hu',c₁,c₂,hle⟩ := hstep t ht ((A*δ+η/4)*(p i).budget b)
    (fun j => ∑ x, D.mass x*G j x) (by positivity)
    (fun j hj hj' => sum_nonneg fun x _ =>
      mul_nonneg (ht.mass_nonneg x) ((hG j hj hj').nonneg hP x)) hp
  exact ⟨g₁,g₂,u,hu,hu',c₁,c₂,hle.trans (le_of_eq (by ring))⟩

/-- **The two mean bounds of Theorem X2** from the statements for one leaf. -/
theorem mean_bounds {δ₀ : ℝ} (h₂ : ∀ s K p, LongCounterexample δ₀ s K p → PairLeaf s K p)
    (h₃ : ∀ s K p, LongCounterexample δ₀ s K p → TripleLeaf s K p) :
    Stmt_mean_full δ₀ ∧ Stmt_mean_marked δ₀ :=
  mean_statements
    (fun s K p h _ _ hε hε' => leaf_step h (h₂ s K p h) (h₃ s K p h) hε hε'.le (full_designs h hε hε'))
    (fun s K p h _ _ hε hε' inside => leaf_step h (h₂ s K p h) (h₃ s K p h) one_pos le_rfl
      (marked_designs h hε hε' inside))

/-- **(33.2) with the gain** for the uniform designs. -/
theorem uniform_gain (h : LongCounterexample δ₀ s K p) (h₂ : PairLeafGain s K p)
    (h₃ : TripleLeaf s K p) : GainStep s K p fun _ _ => 0 :=
  gain_step h h₂ h₃ one_pos le_rfl (uniform_designs h)

end WindowMean
