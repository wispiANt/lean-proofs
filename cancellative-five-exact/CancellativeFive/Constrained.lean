module

public import CancellativeFive.Barrier
public import CancellativeFive.Eventual
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

namespace CancellativeFive.Weighted
open Finset Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

/-- Maximize on the closed constrained simplex. A large value forces all
constraints to be slack, giving local maximality on the full simplex. -/
theorem constrained_max {c : ℝ} (hcut : 47/50 < c) (hc : Canc H) (hu : U4 H)
    (hx : x ∈ Simplex V) (hed : ∀ E ∈ H, (∑ i ∈ E, x i) ≤ 47/50)
    (hlarge : c ≤ 3125 * poly H x) :
    ∃ y ∈ Simplex V, (∀ E ∈ H, (∑ i ∈ E, y i) < 47/50) ∧
      IsLocalMaxOn (poly H) (Simplex V) y ∧ c ≤ 3125 * poly H y := by
  let C := {w : V → ℝ | ∀ E ∈ H, (∑ i ∈ E, w i) ≤ 47/50}
  have ct (E : Finset V) : Continuous (fun w : V → ℝ => ∑ i ∈ E, w i) :=
    continuous_finsetSum E (fun i _ => continuous_apply i)
  have closed : IsClosed C := by
    have eq : C = ⋂ E ∈ H, {w : V → ℝ | (∑ i ∈ E, w i) ≤ 47/50} := by
      ext w; simp [C]
    rw [eq]
    exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_le (ct E) continuous_const
  have hxC : x ∈ Simplex V ∩ C := ⟨hx,hed⟩
  obtain ⟨y,hy,hmax⟩ := (isCompact_simplex.inter_right closed).exists_isMaxOn
    ⟨x,hxC⟩ (continuous_poly H).continuousOn
  have hyl : c ≤ 3125 * poly H y :=
    hlarge.trans (mul_le_mul_of_nonneg_left (hmax hxC) (by norm_num))
  have slack : ∀ E ∈ H, (∑ i ∈ E, y i) < 47/50 := by
    intro E hE
    refine lt_of_le_of_ne (hy.2 E hE) ?_
    intro he
    have hs := (sum_sdiff (f := y) (subset_univ E)).trans hy.1.2
    have hb := barrier hc hu hE hy.1 (by linarith only [hs, he])
    linarith only [hcut, he, hs, hb, hyl]
  refine ⟨y,hy.1,slack,?_,hyl⟩
  have hnear : ∀ᶠ w in 𝓝[Simplex V] y, ∀ E ∈ H, (∑ i ∈ E, w i) < 47/50 := by
    refine (eventually_all_finset H).mpr fun E hE => ?_
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ct E) continuous_const).mem_nhds (slack E hE))
  exact (eventually_mem_nhdsWithin.and hnear).mono fun w hw =>
    hmax ⟨hw.1,fun E hE => (hw.2 E hE).le⟩

/-- Extend a weighting on a subset by zero. -/
private def zeroExt (S : Finset V) (u : S → ℝ) (i : V) : ℝ :=
  if h : i ∈ S then u ⟨i,h⟩ else 0

private theorem zeroExt_simplex (S : Finset V) (u : S → ℝ) (hu : u ∈ Simplex S) :
    zeroExt S u ∈ Simplex V := by
  constructor
  · intro i
    unfold zeroExt
    split
    · exact hu.1 _
    · exact le_rfl
  · rw [← sum_subset (subset_univ S) (f := zeroExt S u) (fun i _ hi => by simp [zeroExt,hi]),
      ← sum_coe_sort S (zeroExt S u)]
    simpa [zeroExt] using hu.2

private theorem poly_zeroExt (H : Finset (Finset V)) (S : Finset V) :
    poly (restr H S) = poly H ∘ zeroExt S := by
  funext u
  simp only [Function.comp_apply, poly, restr]
  rw [sum_image fun A hA B hB h => pre_inj (mem_filter.mp hA).2 (mem_filter.mp hB).2 h]
  rw [← sum_subset (filter_subset (· ⊆ S) H) (f := fun E => ∏ i ∈ E, zeroExt S u i) ?_]
  · refine sum_congr rfl fun E hE => ?_
    simpa [zeroExt] using prod_pre (mem_filter.mp hE).2 (zeroExt S u)
  · intro E hE hn
    have hn' : ¬ E ⊆ S := fun h => hn (mem_filter.mpr ⟨hE,h⟩)
    obtain ⟨i,hi,hni⟩ := not_subset.mp hn'
    exact prod_eq_zero hi (by simp [zeroExt,hni])

theorem local_restr (hx : x ∈ Simplex V) (hm : IsLocalMaxOn (poly H) (Simplex V) x) :
    IsLocalMaxOn (poly (restr H (supp x))) (Simplex (supp x)) (fun v => x v) := by
  have he : zeroExt (supp x) (fun v => x v) = x := by
    ext i
    by_cases h : x i = 0 <;> simp [zeroExt,supp,h]
  have ct : Continuous (zeroExt (supp x)) := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ supp x
    · simpa only [zeroExt,dite_eq_left h] using
        (continuous_apply (A := fun _ : supp x => ℝ) (⟨i,h⟩ : supp x))
    · simp only [zeroExt,dite_eq_right h]
      exact continuous_const
  have hm' : IsLocalMaxOn (poly H) (Simplex V) (zeroExt (supp x) (fun v => x v)) := he.symm ▸ hm
  rw [poly_zeroExt]
  exact hm'.comp_continuousOn (fun u hu => zeroExt_simplex _ u hu) ct.continuousOn (simplex_restr hx)

/-- A positive polynomial value and slack constraints require at least six vertices. -/
theorem six_of_slack (hc : Canc H) (hx : x ∈ Simplex V)
    (hsl : ∀ E ∈ H, (∑ i ∈ E, x i) < 47/50) (hp : 0 < poly H x) :
    6 ≤ Fintype.card V := by
  obtain ⟨E,hE⟩ : H.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hp
    simp [poly] at hp
  have hne : E ≠ univ := by
    intro he
    have h := hsl E hE
    rw [he, hx.2] at h
    norm_num at h
  have lt := card_lt_card (ssubset_of_subset_of_ne (subset_univ E) hne)
  rw [hc.1 E hE, card_univ] at lt
  exact lt

/-- The remaining local problem, with a bound on the support size. -/
def LocalGap (c : ℝ) (T : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] {G : Finset (Finset W)},
    Canc G → U4 G → 6 ≤ Fintype.card W → Fintype.card W ≤ T →
    ∀ y ∈ Simplex W, (∀ i, 0 < y i) → (∀ E ∈ G, (∑ i ∈ E, y i) < 47/50) →
      IsLocalMaxOn (poly G) (Simplex W) y → 3125 * poly G y < c

/-- A local gap implies the same strict separation on the closed constrained simplex. -/
theorem separation_of_local {c : ℝ} {T : ℕ} (hcut : 47/50 < c) (hl : LocalGap c T)
    (hc : Canc H) (hu : U4 H) (ht : Fintype.card V ≤ T) (hx : x ∈ Simplex V)
    (hed : ∀ E ∈ H, (∑ i ∈ E, x i) ≤ 47/50) : 3125 * poly H x < c := by
  by_contra! hlarge
  obtain ⟨y,hy,hsl,hm,hyc⟩ := constrained_max hcut hc hu hx hed hlarge
  have hr := canc_restr hc (supp y)
  have hur : U4 (restr H (supp y)) := u4_restr fun E hE F hF _ _ => hu E hE F hF
  have hs := simplex_restr hy
  have edge : ∀ E ∈ restr H (supp y), (∑ i ∈ E, y i) < 47/50 := by
    intro E hE
    obtain ⟨F,hF,hsub,rfl⟩ := mem_restr.mp hE
    have h := hsl F hF
    rw [← pre_map hsub, sum_map] at h
    exact h
  have hp : 0 < poly (restr H (supp y)) (fun v => y v) := by
    rw [poly_restr]
    linarith only [hyc,hcut]
  have h6 := six_of_slack hr hs edge hp
  have ht' : Fintype.card (supp y) ≤ T := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ht
  have h := hl hr hur h6 ht' _ hs (fun i => pos_supp hy i.2) edge (local_restr hy hm)
  rw [poly_restr] at h
  exact not_lt_of_ge hyc h

/-- The conclusion needed for integer rounding, at any threshold above 47/50. -/
theorem concentration_of_local_bounded {c : ℝ} {T : ℕ} (hcut : 47/50 < c) (hl : LocalGap c T)
    (hc : Canc H) (hu : U4 H) (ht : Fintype.card V ≤ T)
    (hx : x ∈ Simplex V) (hlarge : c ≤ 3125 * poly H x) :
    ∃ E ∈ H, (∑ i ∈ univ \ E, x i) ≤ 1 - 3125 * poly H x := by
  have h : ¬ ∀ E ∈ H, (∑ i ∈ E, x i) ≤ 47/50 :=
    fun hed => not_lt_of_ge hlarge (separation_of_local hcut hl hc hu ht hx hed)
  push Not at h
  obtain ⟨E,hE,he⟩ := h
  have hs := (sum_sdiff (f := x) (subset_univ E)).trans hx.2
  have hb := barrier hc hu hE hx (by linarith only [hs,he])
  exact ⟨E,hE,by linarith only [hb]⟩

theorem concentration_of_local
    (hl : ∀ {W : Type} [Fintype W] [DecidableEq W] {G : Finset (Finset W)},
      Canc G → U4 G → 6 ≤ Fintype.card W →
      ∀ y ∈ Simplex W, (∀ i, 0 < y i) → (∀ E ∈ G, (∑ i ∈ E, y i) < 47/50) →
        IsLocalMaxOn (poly G) (Simplex W) y → 3125 * poly G y < 19/20)
    (hc : Canc H) (hu : U4 H) :
    ∀ x ∈ Simplex V, 19/20 ≤ 3125 * poly H x →
      ∃ E ∈ H, (∑ i ∈ univ \ E, x i) ≤ 1 - 3125 * poly H x := by
  have h : LocalGap (19/20) (Fintype.card V) := fun hc' hu' h6 _ => hl hc' hu' h6
  intro x hx
  exact concentration_of_local_bounded (by norm_num) h hc hu le_rfl hx

theorem separation17_of_local (hl : LocalGap (379/400) 17)
    (hc : Canc H) (hu : U4 H) (ht : Fintype.card V ≤ 17) (hx : x ∈ Simplex V)
    (hed : ∀ E ∈ H, (∑ i ∈ E, x i) ≤ 47/50) : 3125 * poly H x < 379/400 :=
  separation_of_local (by norm_num) hl hc hu ht hx hed

end CancellativeFive.Weighted
