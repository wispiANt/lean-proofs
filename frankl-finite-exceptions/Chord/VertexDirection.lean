module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Set
open scoped Topology

namespace Chord

def quotaPolytope {ι : Type*} [Fintype ι] (accepted : Finset (Finset ι)) :
    Set ((ι → ℝ) × ℝ) :=
  {p | (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧
    p.2 ∈ Icc (0 : ℝ) (Fintype.card ι) ∧
    ∀ A ∈ accepted, (∑ i ∈ A, p.1 i) ≤ p.2}

theorem not_extreme_of_active_direction {ι : Type*} [Fintype ι]
    (accepted : Finset (Finset ι)) {w u : ι → ℝ} {b v : ℝ}
    (hwb : (w,b) ∈ quotaPolytope accepted)
    (hbox : ∀ i, w i = 0 ∨ w i = 1 → u i = 0)
    (hquota : b = 0 ∨ b = (Fintype.card ι : ℝ) → v = 0)
    (htight : ∀ A ∈ accepted, (∑ i ∈ A, w i) = b → (∑ i ∈ A, u i) = v)
    (hnon : (u,v) ≠ 0) :
    (w,b) ∉ (quotaPolytope accepted).extremePoints ℝ := by
  let W (t : ℝ) (i : ι) := w i+t*u i
  let B (t : ℝ) := b+t*v
  have hW (i : ι) : Continuous (fun t => W t i) := by dsimp [W]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hW₀ (i : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ W t i := by
    rcases (hwb.1 i).1.eq_or_lt with h | h
    · have he : w i = 0 := h.symm
      exact Eventually.of_forall fun _ => by simp [W, he, hbox i (Or.inl he)]
    · have hlt : 0 < W 0 i := by simpa [W] using h
      exact ((continuous_const.continuousAt.eventually_lt (hW i).continuousAt) hlt).mono
        fun _ h => h.le
  have hW₁ (i : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), W t i ≤ 1 := by
    rcases (hwb.1 i).2.lt_or_eq with h | h
    · have hlt : W 0 i < 1 := by simpa [W] using h
      exact (((hW i).continuousAt.eventually_lt continuous_const.continuousAt) hlt).mono
        fun _ h => h.le
    · have he : w i = 1 := h
      exact Eventually.of_forall fun _ => by simp [W, he, hbox i (Or.inr he)]
  have hB₀ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ B t := by
    rcases hwb.2.1.1.eq_or_lt with h | h
    · have he : b = 0 := h.symm
      exact Eventually.of_forall fun _ => by simp [B, he, hquota (Or.inl he)]
    · have hlt : (0 : ℝ) < B 0 := by simpa [B] using h
      exact ((continuous_const.continuousAt.eventually_lt hB.continuousAt) hlt).mono
        fun _ h => h.le
  have hB₁ : ∀ᶠ t in 𝓝 (0 : ℝ), B t ≤ (Fintype.card ι : ℝ) := by
    rcases hwb.2.1.2.lt_or_eq with h | h
    · have hlt : B 0 < (Fintype.card ι : ℝ) := by simpa [B] using h
      exact ((hB.continuousAt.eventually_lt continuous_const.continuousAt) hlt).mono
        fun _ h => h.le
    · have he : b = (Fintype.card ι : ℝ) := h
      exact Eventually.of_forall fun _ => by simp [B, hquota (Or.inr he), he]
  have hsets (A : Finset ι) (hA : A ∈ accepted) :
      ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i ∈ A, W t i) ≤ B t := by
    rcases (hwb.2.2 A hA).lt_or_eq with h | h
    · have hm : Continuous (fun t => ∑ i ∈ A, W t i) :=
        continuous_finsetSum _ fun i _ => hW i
      have hlt : (∑ i ∈ A, W 0 i) < B 0 := by simpa [W, B] using h
      exact ((hm.continuousAt.eventually_lt hB.continuousAt) hlt).mono fun _ h => h.le
    · have hd := htight A hA h
      apply Eventually.of_forall
      intro t
      dsimp [W, B]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, hd]
  have hae : ∀ᶠ t in 𝓝 (0 : ℝ), (W t, B t) ∈ quotaPolytope accepted := by
    have hW₀' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ W t i := eventually_all.mpr hW₀
    have hW₁' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, W t i ≤ 1 := eventually_all.mpr hW₁
    have hsets' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A ∈ accepted, (∑ i ∈ A, W t i) ≤ B t :=
      accepted.eventually_all.mpr hsets
    filter_upwards [hW₀', hW₁', hB₀, hB₁, hsets'] with t ht₀ ht₁ hb₀ hb₁ hA
    exact ⟨fun i => ⟨ht₀ i, ht₁ i⟩, ⟨hb₀,hb₁⟩, hA⟩
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hae
  have hp : (W (ε/2), B (ε/2)) ∈ quotaPolytope accepted := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith only [hε]
  have hm : (W (-(ε/2)), B (-(ε/2))) ∈ quotaPolytope accepted := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith only [hε]
  have hs : (w,b) ∈ openSegment ℝ (W (ε/2), B (ε/2)) (W (-(ε/2)), B (-(ε/2))) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    · change (1/2 : ℝ)*W (ε/2) i + (1/2 : ℝ)*W (-(ε/2)) i = w i
      dsimp [W]
      ring
    · change (1/2 : ℝ)*B (ε/2) + (1/2 : ℝ)*B (-(ε/2)) = b
      dsimp [B]
      ring
  intro hx
  have heq := hx.2 hp hm hs
  apply hnon
  have he₀ : ε/2 ≠ 0 := (half_pos hε).ne'
  apply Prod.ext
  · funext i
    have hh : W (ε/2) i = w i := congrArg (fun z : (ι → ℝ) × ℝ => z.1 i) heq
    have hz : ε/2*u i = 0 := by dsimp [W] at hh; linarith only [hh]
    exact (mul_eq_zero.mp hz).resolve_left he₀
  · have hh : B (ε/2) = b := congrArg Prod.snd heq
    have hz : ε/2*v = 0 := by dsimp [B] at hh; linarith only [hh]
    exact (mul_eq_zero.mp hz).resolve_left he₀

theorem not_extreme_of_common_tight_cardinality {ι : Type*} [Fintype ι]
    (accepted : Finset (Finset ι)) {w : ι → ℝ} {b : ℝ} {k : ℕ}
    (hwb : (w,b) ∈ quotaPolytope accepted)
    (hw₀ : ∀ i, 0 < w i) (hb₁ : b < (Fintype.card ι : ℝ))
    (hz : b = 0 → k = 0)
    (htight : ∀ A ∈ accepted, (∑ i ∈ A, w i) = b → A.card = k)
    (hnon : ∃ i, w i < 1) :
    (w,b) ∉ (quotaPolytope accepted).extremePoints ℝ := by
  apply not_extreme_of_active_direction accepted (u := fun i => 1-w i) (v := (k : ℝ)-b) hwb
  · rintro i (h | h)
    · exact False.elim ((hw₀ i).ne' h)
    · simp [h]
  · rintro (h | h)
    · simp [h, hz h]
    · exact False.elim (hb₁.ne h)
  · intro A hA h
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, htight A hA h, h]
  · intro h
    obtain ⟨i, hi⟩ := hnon
    have ht := congrArg (fun q : (ι → ℝ) × ℝ => q.1 i) h
    exact (sub_pos.mpr hi).ne' ht

end Chord
