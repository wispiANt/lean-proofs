module

public import Joined.Tree.GreedyCutoffs
public import Joined.Tree.PrivateThresholds

@[expose] public section

open Finset

namespace WindowTree

/-- Freezing at total rank z restricts the split to the ranks that
fit both clips. The first cutoff is clamped to that feasible interval,
with a sentinel if it never passes there. -/
theorem first_cutoff_frozen_interval (lo hi lower upper : ℤ)
    (hlo : lo ≤ lower) (hhi : upper ≤ hi) (hlu : lower ≤ upper)
    (P : ℤ → Prop) (hn : ∀ i j, lo < i → i ≤ j → j ≤ hi → P j → P i) :
    let x := lastPassing lo hi P
    lastPassing (lower-1) upper (fun i => i = lo ∨ P i) =
      if x < lower then lower-1 else min x upper := by
  intro x
  classical
  have hb := lastPassing_bounds (hlo.trans (hlu.trans hhi)) P
  have hp (i : ℤ) (hi' : i ∈ Icc lower upper) : (i = lo ∨ P i) ↔ i ≤ x := by
    rcases eq_or_lt_of_le (hlo.trans (mem_Icc.mp hi').1) with h | h
    · exact iff_of_true (Or.inl h.symm) (h ▸ hb.1)
    · rw [or_iff_right (ne_of_gt h)]
      exact (lastPassing_survival P (mem_Ioc.mpr ⟨h,(mem_Icc.mp hi').2.trans hhi⟩) hn).symm
  unfold lastPassing
  have he : @Finset.filter ℤ (fun i => i = lo ∨ P i) (fun i => Classical.propDecidable _)
      (Ioc (lower-1) upper) = Icc lower (min x upper) := by
    ext i
    simp only [mem_filter,mem_Ioc,mem_Icc,le_min_iff]
    constructor
    · rintro ⟨⟨hl,hu⟩,h⟩
      exact ⟨by omega,(hp i (mem_Icc.mpr ⟨by omega,hu⟩)).mp h,hu⟩
    · rintro ⟨hl,hx,hu⟩
      exact ⟨⟨by omega,hu⟩,(hp i (mem_Icc.mpr ⟨hl,hu⟩)).mpr hx⟩
  split_ifs with hx
  · apply (max'_eq_iff _ _ _).mpr
    refine ⟨mem_insert_self _ _,?_⟩
    intro i hi'
    rw [he] at hi'
    rcases mem_insert.mp hi' with rfl | hi'
    · exact le_rfl
    · simp only [mem_Icc,le_min_iff] at hi'
      omega
  · apply (max'_eq_iff _ _ _).mpr
    refine ⟨?_,?_⟩
    · rw [he]
      exact mem_insert_of_mem (mem_Icc.mpr ⟨le_min (by omega) hlu,le_rfl⟩)
    · intro i hi'
      rw [he] at hi'
      rcases mem_insert.mp hi' with rfl | hi'
      · exact (by omega : lower-1 ≤ lower).trans (le_min (by omega) hlu)
      · exact (mem_Icc.mp hi').2

/-- The actual greedy sum passes at a fixed aggregate rank exactly
when the restricted first trial succeeds and its remainder passes.
If the restriction lowers the first cutoff, the partner is at its
forced bottom. -/
theorem greedy_cutoff_frozen_trial (lo₁ hi₁ lo₂ hi₂ z : ℤ)
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (hlo : lo₁+lo₂ ≤ z) (hhi : z ≤ hi₁+hi₂)
    (P : ℤ → Prop) (Q : ℤ → ℤ → Prop)
    (hnP : ∀ i j, lo₁ < i → i ≤ j → j ≤ hi₁ → P j → P i)
    (hnQ : ∀ k ∈ Icc lo₁ hi₁, ∀ i j, lo₂ < i → i ≤ j → j ≤ hi₂ → Q k j → Q k i) :
    let x := lastPassing lo₁ hi₁ P
    let y := lastPassing lo₂ hi₂ (Q x)
    let lower := max lo₁ (z-hi₂)
    let upper := min hi₁ (z-lo₂)
    let stop := lastPassing (lower-1) upper (fun i => i = lo₁ ∨ P i)
    z ≤ x+y ↔ lower ≤ stop ∧ (z-stop = lo₂ ∨ Q stop (z-stop)) := by
  intro x y lower upper stop
  have hx : lo₁ ≤ x ∧ x ≤ hi₁ := lastPassing_bounds h₁ P
  have hy : lo₂ ≤ y ∧ y ≤ hi₂ := lastPassing_bounds h₂ (Q x)
  have hu : lower ≤ upper := by dsimp [lower,upper]; omega
  have he : stop = if x < lower then lower-1 else min x upper :=
    first_cutoff_frozen_interval lo₁ hi₁ lower upper
      (le_max_left ..) (min_le_left ..) hu P hnP
  rw [he]
  by_cases hxl : x < lower
  · rw [ite_eq_left hxl]
    have hx₀ := hx.1
    have hy₀ := hy.2
    dsimp only [lower] at hxl
    exact iff_of_false (by omega) (by omega)
  rw [ite_eq_right hxl]
  by_cases hxu : x ≤ upper
  · rw [min_eq_left hxu]
    have hBounds : lo₂ ≤ z-x ∧ z-x ≤ hi₂ := by
      dsimp only [lower,upper] at hxl hxu
      omega
    have hlx : lower ≤ x := not_lt.mp hxl
    rw [and_iff_right hlx]
    by_cases hj : z-x = lo₂
    · exact iff_of_true (by have hy₀ := hy.1; omega) (Or.inl hj)
    · have hj' : z-x ∈ Ioc lo₂ hi₂ := mem_Ioc.mpr ⟨by omega,hBounds.2⟩
      rw [or_iff_right hj,← lastPassing_survival (Q x) hj' (hnQ x (mem_Icc.mpr hx))]
      change z ≤ x+y ↔ z-x ≤ y
      omega
  · rw [min_eq_right (not_le.mp hxu).le]
    have hcut : z-upper = lo₂ := by
      dsimp only [upper] at hxu ⊢
      have hxhi : x ≤ hi₁ := hx.2
      omega
    exact iff_of_true (by have hy₀ := hy.1; omega) ⟨hu,Or.inl hcut⟩

end WindowTree

namespace WindowTree

open Window

/-- Restricting an order to its first k positions preserves every
contiguous block wholly inside that prefix. -/
theorem orderInterval_restrict_prefix {m n k : ℕ} (σ : Fin m ↪ Fin n) (hk : k ≤ m)
    (s l : ℕ) (h : s+l ≤ k) :
    orderInterval ((Fin.castLEEmb hk).trans σ) s l = orderInterval σ s l := by
  rw [orderInterval,orderInterval,← map_map]
  congr 1
  ext i
  simp only [mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,he⟩
    change (Fin.castLEEmb hk) j = i at he
    subst i
    exact ⟨hj,hj'⟩
  · rintro ⟨hi,hi'⟩
    exact ⟨⟨i,hi'.trans_le h⟩,⟨hi,hi'⟩,Fin.ext rfl⟩

/-- Restricting the order preserves all smaller prefixes. -/
theorem orderPrefix_restrict_prefix {m n k : ℕ} (σ : Fin m ↪ Fin n) (hk : k ≤ m)
    (l : ℕ) (h : l ≤ k) :
    orderPrefix ((Fin.castLEEmb hk).trans σ) l = orderPrefix σ l := by
  simpa only [orderPrefix,orderInterval,zero_add,Nat.zero_le,true_and] using
    orderInterval_restrict_prefix σ hk 0 l (by simpa using h)

end WindowTree
