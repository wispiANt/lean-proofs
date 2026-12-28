module

public import Joined.Join.Local
public import Joined.Mean.LeafGain

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean Window.Pairs LastTools
open scoped Topology BigOperators Pointwise NNReal

namespace WindowJoin

variable {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ} {p : (i : ℕ) → PrecisionScore (s.params i).n}

/-- Fitting uniform designs with a given row mean. -/
def HasEvenDesigns (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (β : ℝ) (shift : ℕ → ℕ → ℝ) : Prop :=
  ∀ Q : ℕ, 12000 < Q → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∀ X : Parts b, ∑ x ∈ initialSegment (s.params i).n b.m, (p i).coeff x = 0 →
      ∑ x ∈ (initialSegment (s.params i).n b.m)ᶜ, (p i).coeff x = 0 →
    ∃ (D : Design b) (q : Fin (s.params i).n → ℝ),
      D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧ D.Sorted ∧ EvenMass D ∧
      (D.slots:ℤ) = (s.params i).u+(s.params i).t-rootOffset Q (s.params i).r ∧
      D.Includes X (p i).coeff q ∧
      shift Q i = rowMean b (rootOffset Q (s.params i).r) (p i).coeff q

theorem design_of_marks_even {a : Parameters} {b : Split a} (X : Parts b) {z e f u : ℕ} {S β : ℝ}
    {c w : Fin a.n → ℝ} (A : Row b.m) (label : Fin u ↪ Fin b.N) (hA : A.card+z = a.t)
    (hu : b.N+u+z = a.r*b.g) (hu' : (u:ℤ) = a.u+a.t-z) (M : Row b.m) (T : Row b.N) (hM : M ⊆ A)
    (hMe : M.card = e) (hT : T ⊆ univ.map label) (hTf : T.card = f)
    (hpre : T = (univ.filter fun j : Fin u => j.val < T.card).map label)
    (hs : f ≤ a.r ∨ f = u) (hw : ∀ x, 0 < w x)
    (hi : NodeWeights a.r b.K e S β (fun x => w (X.φ x)) fun x => c (X.φ x))
    (ho : NodeWeights a.r b.g f S β (fun x => w (X.ψ x)) fun x => c (X.ψ x)) :
    ∃ D : Design b, D.Fits z S β c X.φ X.ψ ∧ D.Sorted ∧ ((∀ x, w x = 1) → EvenMass D) ∧ (D.slots:ℤ) = a.u+a.t-z ∧
      D.Includes X c (designInclusion b z e f w) := by
  classical
  let D : Design b := ⟨u,A,M,label,T,fun x => w (X.φ x),fun x => w (X.ψ x)⟩
  have hh : holes a z = A.card := by unfold holes; omega
  have hr : repeats a z = u := by unfold repeats; omega
  subst hMe hTf
  refine ⟨D,⟨hM,hT,hpre,hA,hu,hi,ho⟩,?_,fun h => evenMass_of_one D (fun _ => h _) (fun _ => h _),hu',?_⟩
  · refine hs.imp id fun h => ?_
    exact eq_of_subset_of_card_le hT (by rw [card_map,card_univ,Fintype.card_fin]; exact h.ge)
  · refine design_includes D X (fun _ => hw _) (fun _ => hw _) hM hT c _ (fun y => ?_) fun y => ?_
    · have : X.φ y ∈ initialSegment a.n b.m := by rw [← X.map_φ]; simp
      unfold designInclusion
      rw [ite_eq_left this,← X.map_φ,markedPart_map,hh]
    · have : X.ψ y ∉ initialSegment a.n b.m := by
        rw [← mem_compl,← X.map_ψ]; simp
      unfold designInclusion
      rw [ite_eq_right this,← X.map_ψ,markedPart_map,hr]

theorem even_designs (h : LongCounterexample δ₀ s K p) :
    HasEvenDesigns s K p 1 fun _ _ => 0 := by
  intro Q hQ
  filter_upwards [node_design_available h.1 h.2.2.1 h.2.2.2.2.1 hQ] with i hi b X h₁ h₂
  obtain ⟨hz,hu,hu',A,label,hA,hex⟩ := hi
  obtain ⟨M,T,hM,hMe,hT,hTf,hpre⟩ := hex 0 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨D,hD,hs,hev,hsl,hinc⟩ := design_of_marks_even (S := (p i).scale) (β := 1) (c := (p i).coeff)
    (w := fun _ => 1) X A label hA hu hu' M T hM hMe hT hTf hpre (Or.inl (Nat.zero_le _))
    (fun _ => one_pos) (weights_one le_rfl _) (weights_one le_rfl _)
  refine ⟨D,_,hD,hs,hev fun _ => rfl,hsl,hinc,?_⟩
  refine (rowMean_const (A := (holes (s.params i) (rootOffset Q (s.params i).r):ℝ)/b.m)
    (B := (repeats (s.params i) (rootOffset Q (s.params i).r):ℝ)/b.N) h₁ h₂ (fun x hx => ?_) fun x hx => ?_).symm
  · exact (ite_eq_left hx).trans (markedPart_none _ _ _ _ _)
  · exact (ite_eq_right (mem_compl.mp hx)).trans (markedPart_none _ _ _ _ _)

theorem even_sum_leaves (h : LongCounterexample δ₀ s K p) (h₃ : TripleLeaf s K p)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) {shift : ℕ → ℕ → ℝ} (hd : HasEvenDesigns s K p β shift)
    {κ H₁ C : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hH : 0 ≤ H₁) (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1/20) {Q : ℕ} (hQ : 12000 < Q) (he : Even Q) {T₀ : ℝ} (hT : 1 ≤ T₀) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
      ∃ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
        D.Sorted ∧ EvenMass D ∧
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
  obtain ⟨C₁,-,hroom⟩ := WindowMean.design_room h
  filter_upwards [hrow H₁ Q (by omega) δ hδ hδ' (η/8) (by positivity),h₃,hd Q hQ,hRe,
    mean_factor_le h,sizes_eventually h,h.1.2.1.eventually_ge_atTop (20*Q),
    hroom Q (by omega) 1 one_pos] with i hrow h₃ hd hR hm hz hr hroom b X hX
  obtain ⟨ρ,-,hroom⟩ := hroom
  obtain ⟨U,hrow⟩ := hrow
  obtain ⟨D,q,hD,hs,hev,hsl,hinc,hshift⟩ := hd X hX.inside hX.outside
  refine ⟨D,hD,hs,hev,fun t ht ℓ γ hℓ hγ h₂ => ?_⟩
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

theorem even_gain_step (h : LongCounterexample δ₀ s K p) (h₂ : PairLeafGain s K p)
    (h₃ : TripleLeaf s K p) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hd : HasEvenDesigns s K p β fun _ _ => 0) : UniformStep s K p := by
  obtain ⟨κ,hκ,hκ',h₂⟩ := h₂ β hβ hβ'
  intro H₁ C hH hC
  obtain ⟨A,δ₁,hA,hδ₁,hδ₁',h₂⟩ := h₂ H₁ C hH hC
  refine ⟨2*A,δ₁,κ/2,by positivity,hδ₁,hδ₁',by positivity,fun δ hδ hδ' => ?_⟩
  obtain ⟨Q₀,h₂⟩ := h₂ δ hδ hδ'
  refine ⟨Q₀,fun Q hQ hQ' he => ?_⟩
  obtain ⟨T₀,hT,h₂⟩ := h₂ Q hQ hQ' he
  obtain ⟨T₁,hT₁,hstep⟩ := even_sum_leaves h h₃ hβ hβ' hd hκ hκ' hH hC hδ (hδ'.trans_le hδ₁')
    hQ' he hT
  refine ⟨β,24,T₁,hβ,hβ',hT₁,fun η hη => ?_⟩
  filter_upwards [h₂ (η/4) (by positivity),hstep (η/2) (by positivity),sizes_eventually h]
    with i h₂ hstep hz b X hX
  have hB : 0 ≤ (p i).budget b := by linarith [hz.budget]
  have hP : 0 < b.P := by linarith [hz.scale,hz.scale_le]
  obtain ⟨D,hD,hs,hev,hstep⟩ := hstep X hX
  refine ⟨D,hev,hD,fun t ht => ?_⟩
  have h₂ := h₂ X hX D hD hs t ht
  choose! G hG hp using h₂
  refine ⟨G,hG,?_⟩
  obtain ⟨g₁,g₂,u,hu,hu',c₁,c₂,hle⟩ := hstep t ht ((A*δ+η/4)*(p i).budget b)
    (fun j => ∑ x, D.mass x*G j x) (by positivity)
    (fun j hj hj' => sum_nonneg fun x _ =>
      mul_nonneg (ht.mass_nonneg x) ((hG j hj hj').nonneg hP x)) hp
  exact ⟨g₁,g₂,u,hu,hu',c₁,c₂,hle.trans (le_of_eq (by ring))⟩


theorem uniform_step (h : LongCounterexample δ₀ s K p) : UniformStep s K p :=
  even_gain_step h (pairLeafGain h) (tripleLeaf h) one_pos le_rfl (even_designs h)

theorem uniform_gain_all (δ₀ : ℝ) : Stmt_uniform_gain δ₀ := fun _ _ _ h _ =>
  uniformGain_of_step h (uniform_step h)

/-- **Lemma 33.5**, the local fields of a good sequence of designs. -/
theorem local_recovery_all (δ₀ : ℝ) : Stmt_33_5_local δ₀ := local_of_gain (uniform_gain_all δ₀)

/-- **Theorem X2**, with no open hypothesis. -/
theorem theorem_X2 (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20) : Stmt_X2 δ₀ :=
  long_transition_of_gain hδ hδ' (mean_bounds_all δ₀).1 (mean_bounds_all δ₀).2 (uniform_gain_all δ₀)

end WindowJoin
