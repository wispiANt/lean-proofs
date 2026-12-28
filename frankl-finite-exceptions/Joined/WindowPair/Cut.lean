module

public import Joined.WindowMerge.ActualStartCutoffIBP
public import Joined.WindowMerge.MeasurableClipCutoff
public import Joined.WindowPair.RowPath

@[expose] public section

/-! The clipped cutoff of a test along a left continuous path of sets. -/

namespace WindowPair

open MeasureTheory Set WindowMerge
open scoped BigOperators Topology

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `sup{s ∈ [-R,R] : θ ≤ f(X_s)}`, and `-R` if there is no such time. -/
noncomputable def cutoff (R : ℝ) (f : Finset Λ → ℝ) (θ : ℝ) (X : ℝ → Finset Λ) : ℝ :=
  parentClipCutoff (fun s => θ ≤ f (X s)) (-R) R

theorem cutoff_mem {R : ℝ} (hR : 0 ≤ R) (f : Finset Λ → ℝ) (θ : ℝ) (X : ℝ → Finset Λ) :
    cutoff R f θ X ∈ Icc (-R) R := parent_clip_cutoff_mem _ _ _ (by linarith)

theorem cutoff_congr {R : ℝ} {f : Finset Λ → ℝ} {θ : ℝ} {X Y : ℝ → Finset Λ}
    (h : ∀ s ∈ Icc (-R) R, X s = Y s) : cutoff R f θ X = cutoff R f θ Y := by
  unfold cutoff parentClipCutoff
  congr 2
  ext s
  simp only [mem_setOf_eq,and_congr_right_iff]
  intro hs; rw [h s hs]

/-- The path does not jump just before `s`. -/
def LeftCont (X : ℝ → Finset Λ) : Prop := ∀ s, ∀ᶠ t in 𝓝[≤] s, X t = X s

/-- `c < T` is seen at rational times. -/
theorem lt_cutoff_iff {R c : ℝ} (hR : 0 ≤ R) (hc : -R ≤ c) {f : Finset Λ → ℝ} {θ : ℝ}
    {X : ℝ → Finset Λ} (hX : LeftCont X) :
    c < cutoff R f θ X ↔ ∃ r : ℚ, c < r ∧ (r:ℝ) ≤ R ∧ θ ≤ f (X r) := by
  have hbdd : BddAbove ({-R} ∪ {z | z ∈ Icc (-R) R ∧ θ ≤ f (X z)}) :=
    ⟨R,by rintro z (hz|hz)
          · rw [mem_singleton_iff.mp hz]; linarith
          · exact hz.1.2⟩
  constructor
  · intro h
    obtain ⟨s,hs,hcs⟩ := exists_lt_of_lt_csSup ⟨-R,Or.inl rfl⟩ h
    rcases hs with hs|⟨hs,hθ⟩
    · rw [mem_singleton_iff.mp hs] at hcs; linarith
    have h₁ := (hX s).filter_mono (nhdsWithin_mono s Iio_subset_Iic_self)
    have h₂ : ∀ᶠ t in 𝓝[<] s, c < t := nhdsWithin_le_nhds (lt_mem_nhds hcs)
    obtain ⟨l,hl,hls⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp (h₁.and h₂)
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (mem_Iio.mp hl)
    obtain ⟨h₃,h₄⟩ := hls ⟨hr₁,hr₂⟩
    exact ⟨r,h₄,hr₂.le.trans hs.2,by rw [h₃]; exact hθ⟩
  · rintro ⟨r,hr,hrR,hθ⟩
    exact hr.trans_le (le_csSup hbdd (Or.inr ⟨⟨hc.trans hr.le,hrR⟩,hθ⟩))

theorem cutoff_measurable [MeasurableSpace (Finset Λ)] [MeasurableSingletonClass (Finset Λ)]
    {Ω : Type*} [MeasurableSpace Ω] {R : ℝ} (hR : 0 ≤ R) (f : Finset Λ → ℝ) {θ : Ω → ℝ}
    {X : Ω → ℝ → Finset Λ} (hθ : Measurable θ) (hX : ∀ s, Measurable fun ω => X ω s)
    (hl : ∀ ω, LeftCont (X ω)) : Measurable fun ω => cutoff R f (θ ω) (X ω) := by
  refine measurable_of_Ioi fun c => ?_
  rcases lt_or_ge c (-R) with hc|hc
  · convert MeasurableSet.univ
    ext ω
    simp only [mem_preimage,mem_Ioi,mem_univ,iff_true]
    exact hc.trans_le (cutoff_mem hR _ _ _).1
  have h : (fun ω => cutoff R f (θ ω) (X ω)) ⁻¹' Ioi c =
      ⋃ r : ℚ, {ω | c < r ∧ (r:ℝ) ≤ R ∧ θ ω ≤ f (X ω r)} := by
    ext ω
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_setOf_eq]
    exact lt_cutoff_iff hR hc (hl ω)
  rw [h]
  refine MeasurableSet.iUnion fun r => ?_
  have h₁ : MeasurableSet {ω | θ ω ≤ f (X ω r)} :=
    measurableSet_le hθ ((measurable_of_finite f).comp (hX r))
  by_cases h₂ : c < r ∧ (r:ℝ) ≤ R
  · convert h₁ using 1; ext ω; simp [h₂.1,h₂.2]
  · convert MeasurableSet.empty using 1; ext ω
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
    exact fun h => h₂ ⟨h.1,h.2.1⟩

/-- A pass at `s` keeps the cutoff at or after `s`. -/
theorem le_cutoff {R s : ℝ} (hs : s ∈ Icc (-R) R) {f : Finset Λ → ℝ} {θ : ℝ}
    {X : ℝ → Finset Λ} (h : θ ≤ f (X s)) : s ≤ cutoff R f θ X :=
  le_csSup ⟨R,by rintro z (hz|hz)
                 · rw [mem_singleton_iff.mp hz]; linarith [hs.1,hs.2]
                 · exact hz.1.2⟩ (Or.inr ⟨hs,h⟩)

/-- The cutoff is attained unless it is at the lower end. -/
theorem cutoff_pass {R : ℝ} (hR : 0 ≤ R) {f : Finset Λ → ℝ} {θ : ℝ} {X : ℝ → Finset Λ}
    (hX : LeftCont X) (h : -R < cutoff R f θ X) : θ ≤ f (X (cutoff R f θ X)) := by
  set T := cutoff R f θ X with hT
  obtain ⟨l,hl,hls⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
    ((hX T).filter_mono (nhdsWithin_mono T Iio_subset_Iic_self))
  have hm : max l (-R) < T := max_lt hl h
  have := hm
  rw [hT,lt_cutoff_iff hR (le_max_right _ _) hX] at this
  obtain ⟨r,hr,hrR,hθ⟩ := this
  have hrT : (r:ℝ) ≤ T := le_cutoff ⟨(le_max_right _ _).trans hr.le,hrR⟩ hθ
  rcases hrT.eq_or_lt with he|he
  · rwa [he] at hθ
  · have : X r = X T := hls ⟨(le_max_left _ _).trans_lt hr,he⟩
    rwa [this] at hθ

end WindowPair
