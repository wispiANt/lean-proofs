module

public import Joined.WindowPair.Cut

@[expose] public section

/-! The cutoff as a function of the path on a part of the time interval. -/

namespace WindowPair

open MeasureTheory Set WindowMerge
open scoped BigOperators Topology

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {a b c R θ : ℝ} {f : Finset Λ → ℝ}

/-- `sup` of `a` and the rational times in `[a,b]` at which the path passes. -/
noncomputable def cutOn (a b : ℝ) (f : Finset Λ → ℝ) (θ : ℝ) (y : Icc a b → Finset Λ) : ℝ :=
  sSup ({a} ∪ {s | ∃ (q : ℚ) (h : (q:ℝ) ∈ Icc a b), s = q ∧ θ ≤ f (y ⟨q,h⟩)})

theorem lt_cutOn (hab : a ≤ b) (hc : a ≤ c) {y : Icc a b → Finset Λ} : c < cutOn a b f θ y ↔
    ∃ (q : ℚ) (h : (q:ℝ) ∈ Icc a b), c < q ∧ θ ≤ f (y ⟨q,h⟩) := by
  have hbdd : BddAbove ({a} ∪ {s | ∃ (q : ℚ) (h : (q:ℝ) ∈ Icc a b), s = q ∧ θ ≤ f (y ⟨q,h⟩)}) :=
    ⟨b,by rintro z (hz|⟨q,h,rfl,-⟩)
          · rw [mem_singleton_iff.mp hz]; exact hab
          · exact h.2⟩
  constructor
  · intro h
    obtain ⟨s,hs,hcs⟩ := exists_lt_of_lt_csSup ⟨a,Or.inl rfl⟩ h
    rcases hs with hs|⟨q,hq,rfl,hθ⟩
    · rw [mem_singleton_iff.mp hs] at hcs; linarith
    · exact ⟨q,hq,hcs,hθ⟩
  · rintro ⟨q,h,hcq,hθ⟩
    exact hcq.trans_le (le_csSup hbdd (Or.inr ⟨q,h,rfl,hθ⟩))

theorem cutOn_mem (hab : a ≤ b) (y : Icc a b → Finset Λ) : cutOn a b f θ y ∈ Icc a b := by
  constructor
  · exact le_csSup ⟨b,by rintro z (hz|⟨q,h,rfl,-⟩)
                         · rw [mem_singleton_iff.mp hz]; exact hab
                         · exact h.2⟩ (Or.inl rfl)
  · refine csSup_le ⟨a,Or.inl rfl⟩ ?_
    rintro z (hz|⟨q,h,rfl,-⟩)
    · rw [mem_singleton_iff.mp hz]; exact hab
    · exact h.2

theorem cutOn_measurable [MeasurableSpace (Finset Λ)] [MeasurableSingletonClass (Finset Λ)]
    (hab : a ≤ b) (f : Finset Λ → ℝ) :
    Measurable fun z : ℝ × (Icc a b → Finset Λ) => cutOn a b f z.1 z.2 := by
  refine measurable_of_Ioi fun c => ?_
  rcases lt_or_ge c a with hc|hc
  · convert MeasurableSet.univ
    ext z
    simp only [mem_preimage,mem_Ioi,mem_univ,iff_true]
    exact hc.trans_le (cutOn_mem hab _).1
  have h : (fun z : ℝ × (Icc a b → Finset Λ) => cutOn a b f z.1 z.2) ⁻¹' Ioi c =
      ⋃ q : {q : ℚ // (q:ℝ) ∈ Icc a b ∧ c < q}, {z | z.1 ≤ f (z.2 ⟨q.1,q.2.1⟩)} := by
    ext z
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_setOf_eq,Subtype.exists]
    rw [lt_cutOn hab hc]
    constructor
    · rintro ⟨q,h₁,h₂,h₃⟩; exact ⟨q,⟨h₁,h₂⟩,h₃⟩
    · rintro ⟨q,⟨h₁,h₂⟩,h₃⟩; exact ⟨q,h₁,h₂,h₃⟩
  rw [h]
  exact MeasurableSet.iUnion fun q => measurableSet_le measurable_fst
    ((measurable_of_finite f).comp ((measurable_pi_apply _).comp measurable_snd))

theorem eq_of_lt_iff {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) (h : ∀ c, a ≤ c → (c < x ↔ c < y)) :
    x = y := by
  rcases lt_trichotomy x y with h'|h'|h'
  · exact absurd ((h x hx).mpr h') (lt_irrefl _)
  · exact h'
  · exact absurd ((h y hy).mp h') (lt_irrefl _)

/-- The late part of the path gives `max(a,T)`. -/
theorem cutOn_top (ha : a ∈ Icc (-R) R) {X : ℝ → Finset Λ} (hX : LeftCont X) :
    cutOn a R f θ (fun t => X t) = max a (cutoff R f θ X) := by
  have hR : 0 ≤ R := by linarith [ha.1,ha.2]
  refine eq_of_lt_iff (cutOn_mem ha.2 _).1 (le_max_left _ _) fun c hc => ?_
  rw [lt_cutOn ha.2 hc,lt_max_iff,lt_cutoff_iff hR (ha.1.trans hc) hX]
  constructor
  · rintro ⟨q,h,h₁,h₂⟩; exact Or.inr ⟨q,h₁,h.2,h₂⟩
  · rintro (h|⟨q,h₁,h₂,h₃⟩)
    · linarith
    · exact ⟨q,⟨hc.trans h₁.le,h₂⟩,h₁,h₃⟩

/-- The early part of a monotone path gives `min(b,T)`. -/
theorem cutOn_low (hb : b ∈ Icc (-R) R) {X : ℝ → Finset Λ} (hX : LeftCont X)
    (hm : ∀ s ∈ Icc (-R) R, ∀ s' ∈ Icc (-R) R, s ≤ s' → f (X s') ≤ f (X s)) :
    cutOn (-R) b f θ (fun t => X t) = min b (cutoff R f θ X) := by
  have hR : 0 ≤ R := by linarith [hb.1,hb.2]
  refine eq_of_lt_iff (a := -R) (cutOn_mem hb.1 _).1 (le_min hb.1 (cutoff_mem hR _ _ _).1)
    fun c hc => ?_
  rw [lt_cutOn hb.1 hc,lt_min_iff,lt_cutoff_iff hR hc hX]
  constructor
  · rintro ⟨q,h,h₁,h₂⟩
    exact ⟨h₁.trans_le h.2,q,h₁,h.2.trans hb.2,h₂⟩
  · rintro ⟨h₀,q,h₁,h₂,h₃⟩
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (lt_min h₀ h₁)
    have hrb := hr₂.le.trans (min_le_left _ _)
    have hrq := hr₂.le.trans (min_le_right _ _)
    exact ⟨r,⟨hc.trans hr₁.le,hrb⟩,hr₁,h₃.trans (hm r ⟨hc.trans hr₁.le,hrb.trans hb.2⟩ q
      ⟨hc.trans h₁.le,h₂⟩ hrq)⟩

/-- `b ≤ T` is seen from `b` on. -/
theorem le_cutoff_iff (hb : b ∈ Icc (-R) R) (hb' : -R < b) {X : ℝ → Finset Λ} (hX : LeftCont X) :
    b ≤ cutoff R f θ X ↔ θ ≤ f (X b) ∨ b < cutOn b R f θ (fun t => X t) := by
  have hR : 0 ≤ R := by linarith [hb.1,hb.2]
  rw [cutOn_top hb hX,lt_max_iff]
  constructor
  · intro h
    rcases h.eq_or_lt with h|h
    · have := cutoff_pass hR (f := f) (θ := θ) hX (h ▸ hb')
      rw [← h] at this; exact Or.inl this
    · exact Or.inr (Or.inr h)
  · rintro (h|h|h)
    · exact le_cutoff hb h
    · exact absurd h (lt_irrefl _)
    · exact h.le

/-- Moving the window of a monotone path moves the cutoff by no more. -/
theorem cutoff_shift {Y : ℝ → Finset Λ} (hR : 0 ≤ R) {s t : ℝ} (hst : s ≤ t)
    (hm : ∀ z ∈ Icc (s-R) (t+R), ∀ z' ∈ Icc (s-R) (t+R), z ≤ z' → f (Y z') ≤ f (Y z)) :
    |cutoff R f θ (fun r => Y (s+r))-cutoff R f θ (fun r => Y (t+r))| ≤ t-s := by
  have le {X : ℝ → Finset Λ} {c : ℝ} (hc : -R ≤ c) (h : ∀ r ∈ Icc (-R) R, θ ≤ f (X r) → r ≤ c) :
      cutoff R f θ X ≤ c := by
    refine csSup_le ⟨-R,Or.inl rfl⟩ ?_
    rintro z (hz|⟨hz,hθ⟩)
    · rw [mem_singleton_iff.mp hz]; exact hc
    · exact h z hz hθ
  have h₁ : cutoff R f θ (fun r => Y (t+r)) ≤ cutoff R f θ (fun r => Y (s+r)) :=
    le (cutoff_mem hR _ _ _).1 fun r hr hθ => le_cutoff hr (hθ.trans
      (hm (s+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩ (t+r)
        ⟨by linarith [hr.1],by linarith [hr.2]⟩ (by linarith)))
  have h₂ : cutoff R f θ (fun r => Y (s+r)) ≤ cutoff R f θ (fun r => Y (t+r))+(t-s) :=
    le (by linarith [(cutoff_mem hR f θ (fun r => Y (t+r))).1]) fun r hr hθ => by
      rcases lt_or_ge (r-(t-s)) (-R) with h|h
      · linarith [(cutoff_mem hR f θ (fun r => Y (t+r))).1]
      · have := le_cutoff (f := f) (θ := θ) (X := fun r => Y (t+r)) (s := r-(t-s))
          ⟨h,by linarith [hr.2]⟩ (by
            change θ ≤ f (Y (t+(r-(t-s))))
            rwa [show t+(r-(t-s)) = s+r by ring])
        linarith
  rw [abs_of_nonneg (by linarith)]; linarith

end WindowPair
