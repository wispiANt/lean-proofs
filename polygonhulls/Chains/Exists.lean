module

public import Chains.Sanity
public import Chains.Plane
public import Mathlib.Data.Set.Finite.List

/-! A maximizer exists: up to multiples of `2k` in letters and indices there are finitely many polygons. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

theorem unit_emod (k : ℕ) (hk : 5 ≤ k) (x : ℤ) : unit ((x % (2 * k) : ℤ) * ang k) = unit (x * ang k) := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have e : ((x % (2 * k) : ℤ) : ℝ) * ang k = x * ang k - (x / (2 * k) : ℤ) * (2 * π) := by
    have h1 := congrArg (Int.cast (R := ℝ)) (Int.emod_def x (2 * k))
    rw [h1]; push_cast; unfold ang; field_simp
  rw [e]; simp only [unit, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

theorem Polygon.nodup {k m : ℕ} {h : ℕ → ℤ} {L : List Label} (P : Polygon k m h L) :
    (L.map (pos k h)).Nodup := by
  rw [Nodup, pairwise_map, pairwise_iff_getElem]
  intro i j hi hj hij he
  have h3 := P.three
  have get : ∀ a b c (hab : a < b) (hbc : b < c) (hc : c < L.length),
      0 < turn (pos k h (L[a]'(by omega))) (pos k h (L[b]'(by omega))) (pos k h L[c]) := by
    intro a b c hab hbc hc
    refine P.convex _ _ _ ?_
    simpa using map_getElem_sublist (l := L) (is := [⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩])
      (by simp [hab, hbc, hab.trans hbc])
  obtain ⟨l, hl, hli, hlj⟩ : ∃ l, l < L.length ∧ l ≠ i ∧ l ≠ j := by
    by_cases h0 : 0 = i
    · by_cases h1 : 1 = j
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, h0, by omega⟩
  rcases lt_or_gt_of_ne hli with h1 | h1
  · have := get l i j h1 hij hj
    rw [he, turn_right] at this; exact lt_irrefl _ this
  · rcases lt_or_gt_of_ne hlj with h2 | h2
    · have := get i l j h1 h2 hj
      rw [he, turn_mid] at this; exact lt_irrefl _ this
    · have := get i j l hij h2 hl
      rw [he, turn_left] at this; exact lt_irrefl _ this

/-- Reduce letters and indices modulo `2k`. -/
theorem Polygon.reduce {k m : ℕ} {h : ℕ → ℤ} {L : List Label} (hk : 5 ≤ k) (P : Polygon k m h L) :
    ∃ L' : List Label, L'.Nodup ∧ (∀ c ∈ L', c.1 ≤ m ∧ 0 ≤ c.2 ∧ c.2 < 2 * k) ∧
      value k (fun i => if i < m then h i % (2 * k) else 0) L' = value k h L := by
  have hp : ∀ c ∈ L, pos k (fun i => if i < m then h i % (2 * k) else 0) (c.1, c.2 % (2 * k)) =
      pos k h c := by
    intro c hc
    have hc1 := (P.corner c hc).1
    have : centre k (fun i => if i < m then h i % (2 * k) else 0) c.1 = centre k h c.1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i < m := by have := Finset.mem_range.mp hi; omega
      simp only [this, ite_true, unit_emod k hk]
    simp only [pos, this, unit_emod k hk]
  have hm := map_congr_left hp
  refine ⟨L.map fun c => (c.1, c.2 % (2 * k)), ?_, ?_, ?_⟩
  · refine Nodup.of_map (pos k (fun i => if i < m then h i % (2 * k) else 0)) ?_
    rw [map_map]; exact (congrArg Nodup hm).mpr P.nodup
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
    exact ⟨(P.corner c' hc').1, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  · unfold value; rw [map_map]; exact congrArg area2 hm

/-- A maximizer exists. -/
theorem existence : Target.existence := by
  intro k m hk
  let dec : Fin (m+1) × Fin (2 * k) → Label := fun c => ((c.1 : ℕ), ((c.2 : ℕ) : ℤ))
  let word : (Fin m → Fin (2 * k)) → ℕ → ℤ := fun w i => if hi : i < m then ((w ⟨i, hi⟩ : ℕ) : ℤ) else 0
  have hW : {l : List (Fin (m+1) × Fin (2 * k)) | l.length ≤ (m+1) * (2 * k)}.Finite :=
    List.finite_length_le _ _
  have hfin : {y | ∃ h L, Polygon k m h L ∧ value k h L = y}.Finite := by
    refine ((Set.finite_univ.prod hW).image fun w => value k (word w.1) (w.2.map dec)).subset ?_
    rintro y ⟨h, L, P, rfl⟩
    obtain ⟨L', h1, h2, h3⟩ := P.reduce hk
    obtain ⟨l, rfl⟩ : L' ∈ Set.range (List.map dec) := by
      rw [Set.range_list_map]
      intro c hc
      obtain ⟨a1, a2, a3⟩ := h2 c hc
      exact ⟨(⟨c.1, by omega⟩, ⟨c.2.toNat, by omega⟩), Prod.ext rfl (by simp [dec, a2])⟩
    have h4 := (Nodup.of_map dec h1).length_le_card
    refine ⟨(fun i => ⟨(h i % (2 * k)).toNat, by
      have := Int.emod_lt_of_pos (h i) (show (0:ℤ) < 2 * k by omega); omega⟩, l), ⟨trivial, by simpa using h4⟩, ?_⟩
    rw [← h3]
    have : word (fun i => ⟨(h i % (2 * k)).toNat, by
        have := Int.emod_lt_of_pos (h i) (show (0:ℤ) < 2 * k by omega); omega⟩) =
        fun i => if i < m then h i % (2 * k) else 0 := by
      funext i
      by_cases hi : i < m
      · simp [word, hi, Int.emod_nonneg (h i) (show (2 * k : ℤ) ≠ 0 by omega)]
      · simp [word, hi]
    simp only [this]
  obtain ⟨y, ⟨h, L, P, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨_, _, _, triangle_mem k m hk, rfl⟩
  exact ⟨h, L, P, fun h' L' P' => (le_total _ _).elim id fun hle => hmax ⟨h', L', P', rfl⟩ hle⟩

end Chains
