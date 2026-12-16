module

public import Dow.Few
public import Dow.Growth
public import Dow.Exact
public import Dow.ColorBounds
public import Dow.TransportReserve
public import Dow.Variable

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Explicit upper end of the transition window. -/
open Finset
open scoped Pointwise
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {r h : ℕ}

/-- The matching correction uses the ceiling of the binary logarithm. -/
noncomputable def cutoff (r p : ℕ) : ℝ :=
  (if r = 1 then Real.logb 2 p + Real.logb 2 ⌈Real.logb 2 p⌉₊ / 2
   else ((4*r-1 : ℕ) : ℝ) * Real.logb 2 p) + (10^12*(r+1)^2 + 8*r^2 + 8200 : ℕ)

omit [Fact p.Prime] in
private lemma cutoff_nat (hr : 0 < r) (hc : cutoff r p ≤ h) :
    Nat.log 2 p ≤ h ∧
    (r = 1 → 2 * Nat.log 2 p + Nat.log 2 (Nat.log 2 p) + 8199 ≤ 2*h) ∧
    (r ≠ 1 → 10^12*(r+1)^2 + 8*r^2 + (4*r-1) * Nat.log 2 p ≤ h) := by
  obtain ⟨ha,hb⟩ := binary_log_bounds p
  unfold cutoff at hc
  split_ifs at hc with he
  · have h₁ : 2 * Nat.log 2 p + Nat.log 2 (Nat.log 2 p) + 8199 ≤ 2*h := by
      have hn := Nat.cast_le (α := ℝ) |>.mpr
        (show 8200 ≤ 10^12*(r+1)^2+8*r^2+8200 by omega)
      rw [← Nat.cast_le (α := ℝ)]
      push_cast at *
      linarith
    exact ⟨by omega, fun _ => h₁, fun hn => (hn he).elim⟩
  · have h₂ : 10^12*(r+1)^2 + 8*r^2 + (4*r-1) * Nat.log 2 p ≤ h := by
      have ht := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (4*r-1))
      rw [← Nat.cast_le (α := ℝ)]
      push_cast at *
      linarith
    have hl := Nat.mul_le_mul_right (Nat.log 2 p) (show 1 ≤ 4*r-1 by omega)
    exact ⟨by omega,fun he' => (he he').elim,fun _ => h₂⟩

set_option exponentiation.threshold 1600 in
private theorem upper_few (hd : Degree X Y D r) (hr : 0 < r)
    (hs : #X + #Y + h = p) (hxy : #X ≤ #Y) (hc : cutoff r p ≤ h)
    (hg : 10^1550*(r+1)^2 ≤ Nat.log 2 p)
    (hf : #(D.filter fun i => #(fiber X Y i) ≤ 8*r*h) < 10^12*(r+1)^2) :
    #D ≤ h + 2*r + 1 := by
  obtain ⟨hl,hm,hk⟩ := cutoff_nat hr hc
  have hpos : 0 < (r+1)^2 := by positivity
  let F := D.filter fun i => #(fiber X Y i) ≤ 8*r*h
  let H := D \ F
  have hh : #H + #F = #D := card_sdiff_add_card_eq_card (filter_subset ..)
  have hH : H ⊆ D := sdiff_subset
  have he (i) (hi : i ∈ H) : 8*r*h < #(fiber X Y i) :=
    lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hH hi,h⟩)
  change #F < _ at hf
  by_cases h1 : r = 1
  · subst r
    by_contra! hbad
    obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (show h+4 ≤ #D by omega)
    have ht : #(S \ F) + #F ≥ #S := card_le_card_sdiff_add_card
    have hm' := matching_window_log (hd.mono hS) (h := h) (by omega) (by omega)
      (show S \ F ⊆ S from sdiff_subset) (by norm_num at hg hf; omega)
      (by norm_num at hg hf; omega) (by
        intro i hi
        have hi' := he i (sdiff_subset_sdiff hS (Subset.refl F) hi)
        have hx : #(fiber X Y i) ≤ #X := card_le_card (filter_subset ..)
        norm_num at hg hi'
        omega)
    specialize hm rfl
    omega
  · have hu := high_card (hd.mono hH) (h := h) (by rw [ZMod.card]; omega) hr
      (fun i hi => Nat.zero_lt_of_lt (he i hi)) (fun i hi => (he i hi).le)
    rw [ZMod.card] at hu
    specialize hk h1
    omega

/-- For fixed degree the prime threshold is independent of the gap. -/
theorem above_cutoff (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], ∀ h : ℕ, cutoff r p ≤ h →
      ∀ X Y D : Finset (ZMod p), X.Nonempty → Y.Nonempty → Degree X Y D r →
        #X + #Y + h = p → #X ≤ #Y → #D ≤ h + 2*r + 1 := by
  obtain ⟨P,hP⟩ := threshold_growth r 1 1
  refine ⟨P,?_⟩
  intro p hp _ h hc X Y D hx hy hd hs hxy
  obtain ⟨hg,hm,_,hbig⟩ := hP p hp
  have hl := (cutoff_nat hr hc).1
  by_cases hu : h ≤ 10^10*(r+1)*Nat.log 2 p
  · by_contra! hbad
    exact hbad.not_ge (upper_few hd hr hs hxy hc hg
      (few_light hx hy hd hr hs hxy hbad hg hm hbig hl hu))
  · have he := exceptional_card (hd.mono (filter_subset
        (fun i => h < 10000 * #(fiber X Y i)) D)) (h := h)
        (by rw [ZMod.card,hs]) hr (fun _ hi => (mem_filter.mp hi).2)
    rw [ZMod.card] at he
    have h1 : r ≤ (r+1)^2 := by nlinarith
    have h2 : r^2 ≤ (r+1)^2 := by nlinarith
    apply exact_upper hx hy hd hr hs hxy (by omega) (Or.inr hbig) (Or.inl (by omega))
    simp only [mul_assoc,add_mul,one_mul] at hu he
    omega

end Dow
