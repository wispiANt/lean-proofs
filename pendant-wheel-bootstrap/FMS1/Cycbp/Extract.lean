module

public import FMS1.Cycbp.WalkFn
import all FMS1.Cycbp.WalkFn

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Extract.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The extraction lemma (stage 5, part 3)

Paper: `sec_close.tex`, Lemma "extraction lemma". We extract the *vertex set* `M` of the paper's tree,
together with the `k`-path `W` and, for every vertex of `M`, a walk inside `M` to `W` (this is what
"`M` is a tree containing `W`" is used for in Theorem "close pairs": distances to the cycle, and the
case `k = 5`). The construction is the paper's: Case 1 (`P` and `Q` share two vertices),
Case 2a, Case 2b (via a shortest path `R` from `V(P)` to `V(Q)`), and the padding to `k + 1`
vertices.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- The output of the extraction: a `k`-path `W` inside `M`, `x, y ∈ M`, `|M| ≤ 2k-3`, and every
vertex of `M` is joined to `W` by a walk inside `M`. -/
def Extracted (G : SimpleGraph V) (k : ℕ) (x y : V) (M : Finset V) (W : ℕ → V) : Prop :=
  (∃ w0 w1, IsPathFn G k W w0 w1) ∧ (∀ t, t < k → W t ∈ M) ∧ x ∈ M ∧ y ∈ M ∧ M.card + 3 ≤ 2 * k ∧
  ∀ z ∈ M, ∃ t, t < k ∧ ∃ w : G.Walk z (W t), ∀ v ∈ w.support, v ∈ M

/-- A walk along a path function between two indices, of the right length. -/
theorem walk_len {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n) : ∃ w : G.Walk (f i) (f j), w.length = j - i := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) f (j - i) i (fun t ht => hf.adj (i + t) (by omega))
  refine ⟨w.copy rfl (by congr 1; omega), ?_⟩
  have := congrArg List.length hw
  simp only [List.length_map, List.length_range, Walk.length_support] at this
  simp only [Walk.length_copy]
  omega

/-- The vertex set of a path function. -/
def pset (n : ℕ) (f : ℕ → V) : Finset V := (Finset.range n).image f

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

theorem pset_card_le (n : ℕ) (f : ℕ → V) : (pset n f).card ≤ n := by
  unfold pset; exact (Finset.card_image_le).trans (by simp)

theorem pset_card {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) : (pset n f).card = n := by
  unfold pset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hf.inj i j hi hj e

/-- The longer side of `P` at the vertex `p iv`: a re-indexing `pp` of `P` with `pp a = p iv`,
`a ≥ d/2`. -/
theorem orientP {n : ℕ} {p : ℕ → V} {x y : V} (hP : IsPathFn G (n + 1) p x y) {iv : ℕ}
    (hiv : iv ≤ n) : ∃ (pp : ℕ → V) (a : ℕ), (∀ s, s < n → G.Adj (pp s) (pp (s + 1))) ∧
      (∀ s₁ s₂, s₁ ≤ n → s₂ ≤ n → pp s₁ = pp s₂ → s₁ = s₂) ∧ pp a = p iv ∧ n ≤ 2 * a ∧ a ≤ n ∧
      (∀ s, s ≤ n → ∃ i, i ≤ n ∧ pp s = p i) := by
  by_cases h : n ≤ 2 * iv
  · exact ⟨p, iv, fun s hs => hP.adj s (by omega), fun s₁ s₂ h₁ h₂ e => hP.inj _ _ (by omega)
      (by omega) e, rfl, h, hiv, fun s hs => ⟨s, hs, rfl⟩⟩
  · refine ⟨fun s => p (n - s), n - iv, fun s hs => ?_, fun s₁ s₂ h₁ h₂ e => ?_,
      by simp only; congr 1; omega, by omega, by omega, fun s hs => ⟨n - s, by omega, rfl⟩⟩
    · have := hP.adj (n - s - 1) (by omega)
      rw [show n - s - 1 + 1 = n - s by omega] at this
      exact this.symm
    · have := hP.inj _ _ (by omega) (by omega) e
      omega

/-- The longer side of `Q` at the vertex `q iw`: `qq 0 = q iw`, length `L ≥ (k-1)/2`. -/
theorem orientQ {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) {iw : ℕ} (hiw : iw < k) :
    ∃ (qq : ℕ → V) (L : ℕ), qq 0 = q iw ∧ k ≤ 2 * L + 1 ∧ L + 1 ≤ k ∧
      (∀ s, s < L → G.Adj (qq s) (qq (s + 1))) ∧
      (∀ s₁ s₂, s₁ ≤ L → s₂ ≤ L → qq s₁ = qq s₂ → s₁ = s₂) ∧
      (∀ s, s ≤ L → ∃ i, i < k ∧ qq s = q i) := by
  by_cases h : 2 * iw + 1 ≤ k
  · refine ⟨fun s => q (iw + s), k - 1 - iw, by simp, by omega, by omega, fun s hs => ?_,
      fun s₁ s₂ h₁ h₂ e => ?_, fun s hs => ⟨iw + s, by omega, rfl⟩⟩
    · have := hQ.adj (iw + s) (by omega); rwa [show iw + s + 1 = iw + (s + 1) by omega] at this
    · have := hQ.inj _ _ (by omega) (by omega) e; omega
  · refine ⟨fun s => q (iw - s), iw, by simp, by omega, by omega, fun s hs => ?_,
      fun s₁ s₂ h₁ h₂ e => ?_, fun s hs => ⟨iw - s, by omega, rfl⟩⟩
    · have := hQ.adj (iw - s - 1) (by omega)
      rw [show iw - s - 1 + 1 = iw - s by omega] at this
      simp only [show iw - (s + 1) = iw - s - 1 by omega]
      exact this.symm
    · have := hQ.inj _ _ (by omega) (by omega) e; omega

section Core

variable (hk5 : 5 ≤ k) {x y : V} {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
  (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b)

include hk5 hP hd hQ

/-- **Case 1**: `P` and `Q` share at least two vertices. -/
theorem extract_case1 (h2 : 2 ≤ (pset (d + 1) p ∩ pset k q).card) :
    ∃ M W, Extracted G k x y M W := by
  have hPc := pset_card_le (d + 1) p
  have hQc := pset_card hQ
  have hu := Finset.card_union_add_card_inter (pset (d + 1) p) (pset k q)
  obtain ⟨u, hu'⟩ : (pset (d + 1) p ∩ pset k q).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_inter, mem_pset, mem_pset] at hu'
  obtain ⟨⟨j, hj, rfl⟩, ⟨tq, htq, etq⟩⟩ := hu'
  refine ⟨pset (d + 1) p ∪ pset k q, q, ⟨⟨a, b, hQ⟩, fun t ht => ?_, ?_, ?_, by omega, ?_⟩⟩
  · exact Finset.mem_union_right _ (mem_pset.mpr ⟨t, ht, rfl⟩)
  · exact Finset.mem_union_left _ (mem_pset.mpr ⟨0, by omega, hP.start⟩)
  · exact Finset.mem_union_left _ (mem_pset.mpr ⟨d, by omega, by rw [← hP.stop]; simp⟩)
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
      obtain ⟨w, hw⟩ := walk_between hP (i := i) (j := j) hi hj
      refine ⟨tq, htq, w.copy rfl etq.symm, fun v hv => ?_⟩
      rw [Walk.support_copy] at hv
      obtain ⟨s, hs, rfl⟩ := hw v hv
      exact Finset.mem_union_left _ (mem_pset.mpr ⟨s, hs, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
      exact ⟨i, hi, Walk.nil, fun v hv => by simp at hv; rw [hv]; exact Finset.mem_union_right _ hz⟩

/-- **Case 2**: `P` and `Q` share at most one vertex. `R` is a shortest path from `V(P)` to `V(Q)`. -/
theorem extract_case2 (hko : k % 2 = 1) (h1 : (pset (d + 1) p ∩ pset k q).card ≤ 1)
    (hreach : G.Reachable x a) : ∃ M W, Extracted G k x y M W := by
  classical
  have hQpos := hQ.pos
  have hex : ∃ n, ∃ v, v ∈ pset (d + 1) p ∧ ∃ u, u ∈ pset k q ∧ ∃ w : G.Walk v u, w.length = n := by
    obtain ⟨w⟩ := hreach
    exact ⟨w.length, x, mem_pset.mpr ⟨0, by omega, hP.start⟩, a, mem_pset.mpr ⟨0, by omega, hQ.start⟩,
      w, rfl⟩
  obtain ⟨v, hv, u, hu, w, hwl⟩ := Nat.find_spec hex
  have hmin : ∀ v', v' ∈ pset (d + 1) p → ∀ u', u' ∈ pset k q → ∀ w' : G.Walk v' u',
      Nat.find hex ≤ w'.length := fun v' hv' u' hu' w' => Nat.find_min' hex ⟨v', hv', u', hu', w', rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hex := ⟨_, rfl⟩
  rw [← ht] at hwl hmin
  have hrpl : w.bypass.length = t :=
    le_antisymm (hwl ▸ w.length_bypass_le_length) (hmin v hv u hu w.bypass)
  obtain ⟨hr0, -⟩ := pathFn_of_walk w.bypass w.bypass_isPath
  rw [hrpl] at hr0
  obtain ⟨r, hr⟩ : ∃ r : ℕ → V, IsPathFn G (t + 1) r v u := ⟨_, hr0⟩
  have hr0' : r 0 = v := hr.start
  have hrt : r t = u := by have := hr.stop; simpa using this
  have innerP : ∀ i, 0 < i → i ≤ t → r i ∉ pset (d + 1) p := by
    intro i h0 h1' hm
    obtain ⟨w', hw'⟩ := walk_len hr (i := i) (j := t) h1' (by omega)
    have := hmin (r i) hm u hu (w'.copy rfl hrt)
    simp only [Walk.length_copy] at this
    omega
  have innerQ : ∀ i, i < t → r i ∉ pset k q := by
    intro i h0 hm
    obtain ⟨w', hw'⟩ := walk_len hr (i := 0) (j := i) (Nat.zero_le _) (by omega)
    have := hmin v hv (r i) hm (w'.copy hr0' rfl)
    simp only [Walk.length_copy] at this
    omega
  have disj : 0 < t → ∀ z, z ∈ pset (d + 1) p → z ∉ pset k q := by
    intro h0 z hzP hzQ
    have := hmin z hzP z hzQ Walk.nil
    simp at this; omega
  have hvu0 : t = 0 → v = u := by intro h0; subst h0; rw [← hr0', ← hrt]
  -- indices of v on P and of u on Q
  obtain ⟨iv, hiv, rfl⟩ := mem_pset.mp hv
  obtain ⟨iw, hiw, rfl⟩ := mem_pset.mp hu
  obtain ⟨pp, A, ppadj, ppinj, ppA, hA1, hA2, ppmem⟩ := orientP hP (show iv ≤ d by omega)
  obtain ⟨qq, L, qq0, hL1, hL2, qqadj, qqinj, qqmem⟩ := orientQ hQ hiw
  have ppVP : ∀ s, s ≤ d → pp s ∈ pset (d + 1) p := fun s hs => by
    obtain ⟨i, hi, e⟩ := ppmem s hs; exact mem_pset.mpr ⟨i, by omega, e.symm⟩
  have qqVQ : ∀ s, s ≤ L → qq s ∈ pset k q := fun s hs => by
    obtain ⟨i, hi, e⟩ := qqmem s hs; exact mem_pset.mpr ⟨i, hi, e.symm⟩
  have hPx : x ∈ pset (d + 1) p := mem_pset.mpr ⟨0, by omega, hP.start⟩
  have hPy : y ∈ pset (d + 1) p := mem_pset.mpr ⟨d, by omega, by rw [← hP.stop]; simp⟩
  -- the walk along P from any vertex of P to v = p iv
  have toV : ∀ z ∈ pset (d + 1) p, ∃ w : G.Walk z (p iv), ∀ v' ∈ w.support, v' ∈ pset (d + 1) p := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
    obtain ⟨w', hw'⟩ := walk_between hP (i := i) (j := iv) hi hiv
    exact ⟨w', fun v' hv' => by obtain ⟨s, hs, rfl⟩ := hw' v' hv'; exact mem_pset.mpr ⟨s, hs, rfl⟩⟩
  by_cases h2a : k ≤ A + t + L + 1
  · -- Case 2a: W = the first k vertices of P', R, Q'
    let W : ℕ → V := fun s => if s ≤ A then pp s else if s ≤ A + t then r (s - A) else qq (s - A - t)
    have WA : ∀ s, s ≤ A → W s = pp s := fun s hs => by simp only [W, hs, ite_true]
    have WR : ∀ s, A < s → s ≤ A + t → W s = r (s - A) := fun s h0 h1' => by
      simp only [W, show ¬ s ≤ A by omega, h1', ite_true, ite_false]
    have WQ : ∀ s, A + t < s → W s = qq (s - A - t) := fun s h0 => by
      simp only [W, show ¬ s ≤ A by omega, show ¬ s ≤ A + t by omega, ite_false]
    have hvA : pp A = r 0 := by rw [ppA, hr0']
    have hqq0 : qq 0 = r t := by rw [qq0, hrt]
    -- the junctions, as values
    have WR' : ∀ s, A ≤ s → s ≤ A + t → W s = r (s - A) := fun s h0 h1' => by
      rcases (by omega : s = A ∨ A < s) with rfl | h
      · rw [WA _ le_rfl, Nat.sub_self, hvA]
      · exact WR s h h1'
    have WQ' : ∀ s, A + t ≤ s → W s = qq (s - A - t) := fun s h0 => by
      rcases (by omega : s = A + t ∨ A + t < s) with rfl | h
      · rw [WR' _ (by omega) le_rfl, show A + t - A = t by omega, Nat.sub_self, hqq0]
      · exact WQ s h
    have hW : IsPathFn G k W (W 0) (W (k - 1)) :=
      { pos := by omega
        start := rfl
        stop := rfl
        adj := fun s hs => by
          rcases (by omega : s + 1 ≤ A ∨ (A ≤ s ∧ s + 1 ≤ A + t) ∨ A + t ≤ s) with h | h | h
          · rw [WA s (by omega), WA (s + 1) h]; exact ppadj s (by omega)
          · rw [WR' s h.1 (by omega), WR' (s + 1) (by omega) h.2,
              show s + 1 - A = s - A + 1 by omega]
            exact hr.adj (s - A) (by omega)
          · rw [WQ' s h, WQ' (s + 1) (by omega), show s + 1 - A - t = s - A - t + 1 by omega]
            exact qqadj (s - A - t) (by omega)
        inj := fun s₁ s₂ h₁ h₂ e => by
          have cross : ∀ i j, i ≤ A → 0 < j → j ≤ L → pp i ≠ qq j := by
            intro i j hi hj hjL eq
            rcases Nat.eq_zero_or_pos t with h0 | h0
            · have hc : pp i = p iv := by
                apply Finset.card_le_one.mp h1
                · exact Finset.mem_inter.mpr ⟨ppVP i (by omega), eq ▸ qqVQ j hjL⟩
                · exact Finset.mem_inter.mpr ⟨mem_pset.mpr ⟨iv, hiv, rfl⟩,
                    by rw [hvu0 h0]; exact mem_pset.mpr ⟨iw, hiw, rfl⟩⟩
              have : qq j = qq 0 := by rw [← eq, hc, qq0, ← hvu0 h0]
              have := qqinj j 0 hjL (Nat.zero_le _) this
              omega
            · exact disj h0 _ (ppVP i (by omega)) (eq ▸ qqVQ j hjL)
          have crossR : ∀ i j, 0 < i → i ≤ t → 0 < j → j ≤ L → r i ≠ qq j := by
            intro i j hi hit hj hjL eq
            rcases (by omega : i < t ∨ i = t) with h | h
            · exact innerQ i h (eq ▸ qqVQ j hjL)
            · rw [h, ← hqq0] at eq
              have := qqinj 0 j (Nat.zero_le _) hjL eq
              omega
          rcases (by omega : s₁ ≤ A ∨ (A < s₁ ∧ s₁ ≤ A + t) ∨ A + t < s₁) with a1 | a1 | a1 <;>
            rcases (by omega : s₂ ≤ A ∨ (A < s₂ ∧ s₂ ≤ A + t) ∨ A + t < s₂) with a2 | a2 | a2
          · rw [WA _ a1, WA _ a2] at e; exact ppinj _ _ (by omega) (by omega) e
          · rw [WA _ a1, WR _ a2.1 a2.2] at e
            exact absurd (e ▸ ppVP s₁ (by omega)) (innerP _ (by omega) (by omega))
          · rw [WA _ a1, WQ _ a2] at e
            exact absurd e (cross _ _ a1 (by omega) (by omega))
          · rw [WR _ a1.1 a1.2, WA _ a2] at e
            exact absurd (e.symm ▸ ppVP s₂ (by omega)) (innerP _ (by omega) (by omega))
          · rw [WR _ a1.1 a1.2, WR _ a2.1 a2.2] at e
            have := hr.inj _ _ (by omega) (by omega) e; omega
          · rw [WR _ a1.1 a1.2, WQ _ a2] at e
            exact absurd e (crossR _ _ (by omega) (by omega) (by omega) (by omega))
          · rw [WQ _ a1, WA _ a2] at e
            exact absurd e.symm (cross _ _ a2 (by omega) (by omega))
          · rw [WQ _ a1, WR _ a2.1 a2.2] at e
            exact absurd e.symm (crossR _ _ (by omega) (by omega) (by omega) (by omega))
          · rw [WQ _ a1, WQ _ a2] at e
            have := qqinj _ _ (by omega) (by omega) e; omega }
    refine ⟨pset (d + 1) p ∪ pset k W, W, ⟨⟨_, _, hW⟩, fun s hs => ?_,
      Finset.mem_union_left _ hPx, Finset.mem_union_left _ hPy, ?_, ?_⟩⟩
    · exact Finset.mem_union_right _ (mem_pset.mpr ⟨s, hs, rfl⟩)
    · have hsub : pset (d + 1) p ∪ pset k W ⊆ pset (d + 1) p ∪ (Finset.Ioo A k).image W := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.mem_union_left _ hz
        · obtain ⟨s, hs, rfl⟩ := mem_pset.mp hz
          rcases (by omega : s ≤ A ∨ A < s) with h | h
          · exact Finset.mem_union_left _ (by rw [WA s h]; exact ppVP s (by omega))
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_Ioo.mpr ⟨h, hs⟩, rfl⟩)
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_union_le (pset (d + 1) p) ((Finset.Ioo A k).image W)
      have c3 := pset_card_le (d + 1) p
      have c4 : ((Finset.Ioo A k).image W).card ≤ k - A - 1 :=
        (Finset.card_image_le).trans (by rw [Nat.card_Ioo])
      omega
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨w', hw'⟩ := toV z hz
        refine ⟨A, by omega, w'.copy rfl (by rw [WA A le_rfl, ppA]), fun v' hv' => ?_⟩
        rw [Walk.support_copy] at hv'
        exact Finset.mem_union_left _ (hw' v' hv')
      · obtain ⟨s, hs, rfl⟩ := mem_pset.mp hz
        exact ⟨s, hs, Walk.nil, fun v' hv' => by simp at hv'; rw [hv']; exact Finset.mem_union_right _ hz⟩
  · -- Case 2b: M = P ∪ R ∪ Q, W = Q
    refine ⟨pset (d + 1) p ∪ pset k q ∪ pset (t + 1) r, q, ⟨⟨a, b, hQ⟩, fun s hs => ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_pset.mpr ⟨s, hs, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hPx)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hPy)
    · have hsub : pset (d + 1) p ∪ pset k q ∪ pset (t + 1) r ⊆
          (pset (d + 1) p ∪ pset k q) ∪ (Finset.Ioo 0 t).image r := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.mem_union_left _ hz
        · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
          rcases (by omega : i = 0 ∨ i = t ∨ (0 < i ∧ i < t)) with h | h | h
          · rw [h, hr0']; exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pset.mpr ⟨iv, hiv, rfl⟩))
          · rw [h, hrt]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_pset.mpr ⟨iw, hiw, rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr h, rfl⟩)
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_union_le (pset (d + 1) p ∪ pset k q) ((Finset.Ioo 0 t).image r)
      have c3 := Finset.card_union_add_card_inter (pset (d + 1) p) (pset k q)
      have c4 := pset_card_le (d + 1) p
      have c5 := pset_card hQ
      have c6 : ((Finset.Ioo 0 t).image r).card ≤ t - 0 - 1 :=
        (Finset.card_image_le).trans (by rw [Nat.card_Ioo])
      have c7 : t = 0 → 1 ≤ (pset (d + 1) p ∩ pset k q).card := by
        intro h0
        exact Finset.card_pos.mpr ⟨p iv, Finset.mem_inter.mpr ⟨mem_pset.mpr ⟨iv, hiv, rfl⟩,
          by rw [hvu0 h0]; exact mem_pset.mpr ⟨iw, hiw, rfl⟩⟩⟩
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · have := c7 h0; omega
      · omega
    · intro z hz
      -- the walk along R from r i to r t = q iw
      have alongR : ∀ i, i ≤ t → ∃ w : G.Walk (r i) (q iw), ∀ v' ∈ w.support, v' ∈ pset (t + 1) r := by
        intro i hi
        obtain ⟨w', hw'⟩ := walk_between hr (i := i) (j := t) (by omega) (by omega)
        exact ⟨w'.copy rfl hrt, fun v' hv' => by
          rw [Walk.support_copy] at hv'
          obtain ⟨s, hs, rfl⟩ := hw' v' hv'; exact mem_pset.mpr ⟨s, hs, rfl⟩⟩
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨w1, hw1⟩ := toV z hz
          obtain ⟨w2, hw2⟩ := alongR 0 (Nat.zero_le _)
          refine ⟨iw, hiw, w1.append (w2.copy hr0' rfl), fun v' hv' => ?_⟩
          rw [Walk.support_append, Walk.support_copy, List.mem_append] at hv'
          rcases hv' with hv' | hv'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hw1 v' hv'))
          · exact Finset.mem_union_right _ (hw2 v' (List.mem_of_mem_tail hv'))
        · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
          exact ⟨i, hi, Walk.nil, fun v' hv' => by
            simp at hv'; rw [hv']; exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
        obtain ⟨w2, hw2⟩ := alongR i (by omega)
        exact ⟨iw, hiw, w2, fun v' hv' => Finset.mem_union_right _ (hw2 v' hv')⟩

open Classical in
/-- **The extraction lemma** (with the padding to `k + 1` vertices). -/
theorem extract [Fintype V] (hko : k % 2 = 1) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    ∃ M W, Extracted G k x y M W ∧ k + 1 ≤ M.card := by
  obtain ⟨M0, W, hE⟩ : ∃ M W, Extracted G k x y M W := by
    by_cases h1 : (pset (d + 1) p ∩ pset k q).card ≤ 1
    · exact extract_case2 hk5 hP hd hQ hko h1 hreach
    · exact extract_case1 hk5 hP hd hQ (by omega)
  obtain ⟨⟨w0, w1, hW⟩, hWM, hxM, hyM, hcard, hlink⟩ := hE
  have hk : k ≤ M0.card := by
    rw [← pset_card hW]
    exact Finset.card_le_card (fun z hz => by obtain ⟨s, hs, rfl⟩ := mem_pset.mp hz; exact hWM s hs)
  by_cases hbig0 : k + 1 ≤ M0.card
  · exact ⟨M0, W, ⟨⟨w0, w1, hW⟩, hWM, hxM, hyM, hcard, hlink⟩, hbig0⟩
  obtain ⟨z0, hz0, hz0M⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := M0)
    (t := Finset.univ.filter (G.Reachable x)) (by omega)
  obtain ⟨wz⟩ := (Finset.mem_filter.mp hz0).2
  obtain ⟨c, z, hc, hz, hcz⟩ := exit_edge (↑M0 : Set V) wz hxM hz0M
  refine ⟨insert z M0, W, ⟨⟨w0, w1, hW⟩, fun s hs => Finset.mem_insert_of_mem (hWM s hs),
    Finset.mem_insert_of_mem hxM, Finset.mem_insert_of_mem hyM, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hz]; omega
  · intro z' hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · obtain ⟨s, hs, w', hw'⟩ := hlink c hc
      refine ⟨s, hs, Walk.cons hcz.symm w', fun v' hv' => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hv'
      rcases hv' with rfl | hv'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hw' v' hv')
    · obtain ⟨s, hs, w', hw'⟩ := hlink z' hz'
      exact ⟨s, hs, w', fun v' hv' => Finset.mem_insert_of_mem (hw' v' hv')⟩
  · rw [Finset.card_insert_of_notMem hz]; omega

end Core

end Cycbp
