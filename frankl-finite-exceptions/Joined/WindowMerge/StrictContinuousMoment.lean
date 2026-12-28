module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Joined.WindowMerge.ContinuousPathBound

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

abbrev RationalClip (a b : ℝ) := Option {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}

def rationalClipTime (a b : ℝ) : RationalClip a b → ℝ
  | none => a
  | some q => q.val

/-- The running supremum of a strict finite-jump path on a real
clip equals its supremum on rational times and the left endpoint. -/
theorem strict_path_sup_eq {Ω ι : Type*} [Fintype ι]
    (a b d p : ℝ) (hab : a ≤ b) (hp : 0 < p)
    (c : Ω → ℝ) (t w : Ω → ι → ℝ) (F : ℝ → Ω → ℝ≥0∞)
    (hF : ∀ s x, F s x = ENNReal.ofReal (|c x+d*s+(∑ i, if t x i < s then w x i else 0)|^p))
    (x : Ω) :
    (⨆ s : Set.Icc a b, F s x) = ⨆ q : RationalClip a b, F (rationalClipTime a b q) x := by
  classical
  let G (q : RationalClip a b) (x : Ω) := F (rationalClipTime a b q) x
  have hpoint : (⨆ s : Set.Icc a b, F s x) ≤ ⨆ q, G q x := by
    let H := ⨆ q, G q x
    let D (s : ℝ) := |c x+d*s+(∑ i, if t x i < s then w x i else 0)|
    have hD (s : ℝ) : 0 ≤ D s := abs_nonneg _
    by_cases htop : H = ⊤
    · rw [show (⨆ q, G q x) = ⊤ from htop]
      exact le_top
    have hc : 0 ≤ H.toReal := ENNReal.toReal_nonneg
    let B := H.toReal^(1/p)
    have hB : 0 ≤ B := Real.rpow_nonneg hc _
    have hBp : B^p = H.toReal := by
      dsimp only [B]
      rw [← Real.rpow_mul hc,one_div_mul_cancel hp.ne',Real.rpow_one]
    have hq (q : RationalClip a b) : D (rationalClipTime a b q) ≤ B := by
      have hv := le_iSup (fun j => G j x) q
      change G q x ≤ H at hv
      have he := ENNReal.toReal_mono htop hv
      change (F (rationalClipTime a b q) x).toReal ≤ H.toReal at he
      rw [hF,ENNReal.toReal_ofReal (Real.rpow_nonneg (hD _) _),← hBp] at he
      exact (Real.rpow_le_rpow_iff (hD _) hB hp).1 he
    refine iSup_le fun s => ?_
    have hs : D s ≤ B := strict_path_bound_from_rationals a b B d (c x) (t x) (w x)
      (hq none) (fun q hqa hqb => hq (some ⟨q,hqa,hqb⟩)) s s.property
    rw [hF]
    calc
      _ ≤ ENNReal.ofReal (B^p) := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hD _) hs hp.le)
      _ = H := by rw [hBp,ENNReal.ofReal_toReal htop]
  have hrev : (⨆ q, G q x) ≤ ⨆ s : Set.Icc a b, F s x := by
    refine iSup_le fun q => ?_
    cases q with
    | none => exact le_iSup (fun s : Set.Icc a b => F s x) ⟨a,le_rfl,hab⟩
    | some q => exact le_iSup (fun s : Set.Icc a b => F s x) ⟨q.val,q.property⟩
  exact le_antisymm hpoint hrev

/-- For a finite sum of strict jumps plus a linear drift, the true
continuous-time supremum and the countable supremum have identical
moments. There is no requirement that the jumps lie on the grid. -/
theorem strict_path_continuous_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (a b d p : ℝ) (hab : a ≤ b) (hp : 0 < p)
    (c : Ω → ℝ) (t w : Ω → ι → ℝ)
    (F : ℝ → Ω → ℝ≥0∞)
    (hF : ∀ s x, F s x = ENNReal.ofReal (|c x+d*s+(∑ i, if t x i < s then w x i else 0)|^p))
    (hm : ∀ s, Measurable (F s)) (C : ℝ≥0∞)
    (hgrid : ∀ J : Finset (RationalClip a b),
      (∫⁻ x, ⨆ j : J, F (rationalClipTime a b j) x ∂μ) ≤ C) :
    (∫⁻ x, ⨆ s : Set.Icc a b, F s x ∂μ) =
      (∫⁻ x, ⨆ q : RationalClip a b, F (rationalClipTime a b q) x ∂μ) ∧
      (∫⁻ x, ⨆ s : Set.Icc a b, F s x ∂μ) ≤ C := by
  classical
  let G (q : RationalClip a b) (x : Ω) := F (rationalClipTime a b q) x
  have hG := countable_path_supremum_integral μ G C
    (fun q => hm (rationalClipTime a b q)) hgrid

  have he : (∫⁻ x, ⨆ s : Set.Icc a b, F s x ∂μ) = ∫⁻ x, ⨆ q, G q x ∂μ :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun x =>
      strict_path_sup_eq a b d p hab hp c t w F hF x)
  exact ⟨he,he.trans_le hG⟩

/-- A bound uniform over monotone finite grids includes the exact
supremum on the full interval. -/
theorem strict_path_continuous_moment_of_grid {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (a b d p : ℝ) (hab : a ≤ b) (hp : 0 < p)
    (c : Ω → ℝ) (t w : Ω → ι → ℝ)
    (F : ℝ → Ω → ℝ≥0∞)
    (hF : ∀ s x, F s x = ENNReal.ofReal (|c x+d*s+(∑ i, if t x i < s then w x i else 0)|^p))
    (hm : ∀ s, Measurable (F s)) (C : ℝ≥0∞)
    (hgrid : ∀ (n : ℕ) (T : Fin (n+1) → ℝ), Monotone T → (∀ j, T j ∈ Set.Icc a b) →
      (∫⁻ x, ⨆ j, F (T j) x ∂μ) ≤ C) :
    (∫⁻ x, ⨆ s : Set.Icc a b, F s x ∂μ) ≤ C := by
  classical
  refine (strict_path_continuous_moment μ a b d p hab hp c t w F hF hm C ?_).2
  intro J
  let L := insert a (J.image (rationalClipTime a b))
  have hn : 0 < L.card := Finset.card_pos.2 ⟨a,Finset.mem_insert_self _ _⟩
  let n := L.card-1
  have he : L.card = n+1 := by omega
  let T := L.orderEmbOfFin he
  have hT (j : Fin (n+1)) : T j ∈ Set.Icc a b := by
    have hj := Finset.orderEmbOfFin_mem L he j
    rcases Finset.mem_insert.1 hj with h | h
    · exact h.symm ▸ ⟨le_rfl,hab⟩
    · obtain ⟨q,hq,hjq⟩ := Finset.mem_image.1 h
      rw [← hjq]
      rcases q with _ | q
      · exact ⟨le_rfl,hab⟩
      · exact q.property
  refine (lintegral_mono fun x => iSup_le fun j : J => ?_).trans (hgrid n T T.monotone hT)
  have h : rationalClipTime a b j.val ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (rationalClipTime a b) j.property)
  have hm : rationalClipTime a b j.val ∈ Set.range T := by simpa [T] using h
  obtain ⟨i,hi⟩ := hm
  rw [← hi]
  exact le_iSup (fun k => F (T k) x) i

end
end WindowMerge
