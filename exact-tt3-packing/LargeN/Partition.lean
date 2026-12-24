module

public import LargeN.Interfaces

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- `u`, `v` form a defect, in either direction. -/
def DefPair (adj : V → V → Prop) (c : V → Fin 3) (v u : V) : Prop :=
  (c v = c u + 1 ∧ adj v u) ∨ (c u = c v + 1 ∧ adj u v)

lemma defPair_comm (c : V → Fin 3) (u v : V) : DefPair adj c u v ↔ DefPair adj c v u := or_comm

lemma defAt_eq (A : Finset V) (c : V → Fin 3) (v : V) :
    defAt adj A c v = #{u ∈ A | DefPair adj c v u} := by
  unfold defAt DefPair; congr!

/-- Handshake for defects. -/
lemma sum_defAt (A : Finset V) (c : V → Fin 3) :
    ∑ v ∈ A, defAt adj A c v = 2 * #(defects adj A c) := by
  have h1 : #(defects adj A c) = ∑ v ∈ A, #{u ∈ A | c v = c u + 1 ∧ adj v u} := by
    unfold defects
    simp only [card_filter, sum_product]
  have h2 : ∑ v ∈ A, #{u ∈ A | c v = c u + 1 ∧ adj v u} =
      ∑ v ∈ A, #{u ∈ A | c u = c v + 1 ∧ adj u v} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v u => c v = c u + 1 ∧ adj v u)
  rw [two_mul]
  nth_rw 2 [h1]
  rw [h2, h1, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold defAt
  rw [filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  rintro u - ⟨a, -⟩ ⟨b, -⟩
  generalize c u = x at a b
  generalize c v = y at a b
  revert x y; decide

/-- Defects at `v` are the errors in its own role. -/
lemma defAt_eq_err (A : Finset V) (c : V → Fin 3) (v : V) :
    defAt adj A c v = err adj A c v (c v) := by
  unfold defAt err
  congr 1; refine filter_congr fun u _ => ?_
  have : c v = c u + 1 ↔ c u = c v + 2 := by
    generalize c u = x; generalize c v = y; revert x y; decide
  rw [this]; exact or_comm

lemma err_mono {A B : Finset V} (h : A ⊆ B) (c : V → Fin 3) (v : V) (i : Fin 3) :
    err adj A c v i ≤ err adj B c v i := card_le_card (filter_subset_filter _ h)

lemma err_congr {A : Finset V} {c c' : V → Fin 3} (h : ∀ u ∈ A, c u = c' u) (v : V) (i : Fin 3) :
    err adj A c v i = err adj A c' v i := by
  unfold err; congr 1; exact filter_congr fun u hu => by rw [h u hu]

/-- Adding `B` raises an error by at most `#B`. -/
lemma err_le_add {A A' B : Finset V} (h : A ⊆ A' ∪ B) (c : V → Fin 3) (v : V) (i : Fin 3) :
    err adj A c v i ≤ err adj A' c v i + #B := by
  refine (err_mono h c v i).trans ?_
  unfold err; rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

/-- Defects of a core `A` made of `A'` and `B`. -/
lemma defects_le {A A' B : Finset V} (h : A = A' ∪ B) (hd : Disjoint A' B) (c : V → Fin 3) :
    #(defects adj A c) ≤ #(defects adj A' c) + ∑ v ∈ B, defAt adj A c v := by
  have h1 := sum_defAt (adj := adj) A c
  have h2 := sum_defAt (adj := adj) A' c
  have h3 : ∑ v ∈ A', defAt adj A c v ≤
      ∑ v ∈ A', defAt adj A' c v + ∑ v ∈ A', #{u ∈ B | DefPair adj c v u} := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [defAt_eq, defAt_eq, h, filter_union]; exact card_union_le _ _
  have h4 : ∑ v ∈ A', #{u ∈ B | DefPair adj c v u} = ∑ u ∈ B, #{v ∈ A' | DefPair adj c v u} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (DefPair adj c)
  have h5 : ∑ u ∈ B, #{v ∈ A' | DefPair adj c v u} ≤ ∑ v ∈ B, defAt adj A c v := by
    refine sum_le_sum fun u _ => ?_
    rw [defAt_eq]
    simp only [defPair_comm c _ u]
    exact card_le_card (filter_subset_filter _ (h ▸ subset_union_left))
  have h6 : ∑ v ∈ A, defAt adj A c v = ∑ v ∈ A', defAt adj A c v + ∑ v ∈ B, defAt adj A c v := by
    conv_lhs => rw [h, sum_union hd, ← h]
  omega

/-- Class sizes of a balanced colouring. -/
lemma balanced_card {S : Finset V} {c : V → Fin 3} (h : Balanced S c) (i : Fin 3) :
    |(#{v ∈ S | c v = i} : ℝ) - #S / 3| ≤ 1 := by
  have e : #S = ∑ j, #{v ∈ S | c v = j} := card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
  rw [Fin.sum_univ_three] at e
  have a : 3 * #{v ∈ S | c v = i} ≤ #S + 3 ∧ #S ≤ 3 * #{v ∈ S | c v = i} + 3 := by
    have h0 := h i 0; have h1 := h i 1; have h2 := h i 2
    have k0 := h 0 i; have k1 := h 1 i; have k2 := h 2 i
    omega
  have a1 : (3 * #{v ∈ S | c v = i} : ℝ) ≤ #S + 3 := by exact_mod_cast a.1
  have a2 : (#S : ℝ) ≤ 3 * #{v ∈ S | c v = i} + 3 := by exact_mod_cast a.2
  rw [abs_le]; constructor <;> linarith

/-- Class sizes change by at most `#B` outside of which nothing changes. -/
lemma card_class_le {S A B : Finset V} {c c' : V → Fin 3} (h : S \ B ⊆ A)
    (hc : ∀ v ∈ S \ B, c v = c' v) (i : Fin 3) :
    #{v ∈ S | c v = i} ≤ #{v ∈ A | c' v = i} + #B := by
  refine (card_le_card (t := {v ∈ A | c' v = i} ∪ B) fun v hv => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hv
  rw [mem_union, mem_filter]
  by_cases b : v ∈ B
  · exact Or.inr b
  · have := mem_sdiff.2 ⟨hv.1, b⟩
    exact Or.inl ⟨h this, hc v this ▸ hv.2⟩

/-- 7.1, exceptional vertices. -/
theorem partition {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) : PartitionStmt η := by
  refine ⟨⌈10000 / η ^ 2⌉₊, fun V adj S _ hn ⟨c, hb, hd⟩ => ?_⟩
  set n : ℝ := (S.card : ℝ) with hnd
  have hn1 : 10000 ≤ η ^ 2 * n := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hn)
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hη2 : η ^ 2 ≤ 1 / 10 ^ 9 := by nlinarith
  have hn0 : 0 < n := by
    by_contra h; push Not at h; nlinarith [mul_nonneg (sq_nonneg η) (neg_nonneg.2 h)]
  set B : Finset V := {v ∈ S | η * n < defAt adj S c v} with hB
  have hBS : B ⊆ S := filter_subset _ _
  have hBc : (#B : ℝ) ≤ η ^ 2 * n / 1000 := by
    have a : (#B : ℝ) * (η * n) ≤ ∑ v ∈ B, (defAt adj S c v : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2.le
    have b : ∑ v ∈ B, (defAt adj S c v : ℝ) ≤ 2 * #(defects adj S c) := by
      have := sum_defAt (adj := adj) S c
      have h2 := sum_le_sum_of_subset (f := fun v => defAt adj S c v) hBS
      rw [this] at h2; exact_mod_cast h2
    have e : (#B : ℝ) * (η * n) ≤ η ^ 2 * n / 1000 * (η * n) := by nlinarith
    exact le_of_mul_le_mul_right e (by positivity)
  set E : Finset V := {v ∈ B | ∀ i, η * n < err adj (S \ B) c v i} with hE
  have hEB : E ⊆ B := filter_subset _ _
  have hex : ∀ v, ∃ i, (v ∈ B \ E → (err adj (S \ B) c v i : ℝ) ≤ η * n) ∧ (v ∉ B → i = c v) := by
    intro v
    by_cases h : v ∈ B
    · by_cases h' : v ∈ E
      · exact ⟨0, fun a => absurd h' (mem_sdiff.1 a).2, fun a => absurd h a⟩
      · have : ¬ ∀ i, η * n < err adj (S \ B) c v i := fun a => h' (mem_filter.2 ⟨h, a⟩)
        push Not at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, fun _ => hi, fun a => absurd h a⟩
    · exact ⟨c v, fun a => absurd (mem_sdiff.1 a).1 h, fun _ => rfl⟩
  choose c' hc1 hc2 using hex
  have hcc : ∀ v ∈ S \ B, c v = c' v := fun v hv => (hc2 v (mem_sdiff.1 hv).2).symm
  have hAB : S \ B ⊆ S \ E := sdiff_subset_sdiff le_rfl hEB
  have hA : S \ E = S \ B ∪ B \ E := by
    ext v; simp only [mem_sdiff, mem_union]
    have := @hBS v; have := @hEB v; tauto
  have hdj : Disjoint (S \ B) (B \ E) :=
    disjoint_left.2 fun v a b => (mem_sdiff.1 a).2 (mem_sdiff.1 b).1
  have hBE : (#(B \ E) : ℝ) ≤ #B := by exact_mod_cast card_le_card sdiff_subset
  have hEc : (#E : ℝ) ≤ #B := by exact_mod_cast card_le_card hEB
  have hN : (#(S \ E) : ℝ) + #E = n := by
    rw [hnd]; exact_mod_cast card_sdiff_add_card_eq_card (hEB.trans hBS)
  set N : ℝ := ((S \ E).card : ℝ) with hNd
  have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  have hNn : N ≤ n := by linarith
  have hNl : 0.999 * n ≤ N := by nlinarith
  have hηn : 0 < η * n := by positivity
  -- errors of core vertices in their own role
  have hdef : ∀ v ∈ S \ E, (defAt adj (S \ E) c' v : ℝ) ≤ 1.001 * (η * n) := by
    intro v hv
    have a : (err adj (S \ B) c v (c' v) : ℝ) ≤ η * n := by
      by_cases b : v ∈ B
      · exact hc1 v (mem_sdiff.2 ⟨b, (mem_sdiff.1 hv).2⟩)
      · have hvS := (mem_sdiff.1 hv).1
        have k : ¬ η * n < defAt adj S c v := fun k => b (mem_filter.2 ⟨hvS, k⟩)
        rw [hc2 v b]
        refine le_trans ?_ (not_lt.1 k)
        rw [defAt_eq_err]
        exact_mod_cast err_mono sdiff_subset c v _
    have b : (defAt adj (S \ E) c' v : ℝ) ≤ err adj (S \ B) c v (c' v) + #(B \ E) := by
      rw [defAt_eq_err, err_congr hcc]
      exact_mod_cast err_le_add hA.subset c' v _
    nlinarith
  refine ⟨E, hEB.trans hBS, c', by nlinarith [sq_nonneg η], ⟨fun i => ?_, ?_, fun v hv => ?_⟩, ?_⟩
  · have a := abs_le.1 (balanced_card hb i)
    have b : (#{v ∈ S | c v = i} : ℝ) ≤ #{v ∈ S \ E | c' v = i} + #B := by
      exact_mod_cast card_class_le hAB hcc i
    have d : (#{v ∈ S \ E | c' v = i} : ℝ) ≤ #{v ∈ S | c v = i} + #B := by
      have : ((S \ E) \ B : Finset V) ⊆ (S \ B : Finset V) := sdiff_subset_sdiff sdiff_subset le_rfl
      exact_mod_cast card_class_le (this.trans sdiff_subset) (fun v hv => (hcc v (this hv)).symm) i
    have k : η ^ 2 * (0.999 * n) ≤ η ^ 2 * N := mul_le_mul_of_nonneg_left hNl (sq_nonneg η)
    rw [abs_le]; constructor <;> linarith
  · have a : (#(defects adj (S \ E) c') : ℝ) ≤ #(defects adj (S \ B) c') +
        ∑ v ∈ B \ E, (defAt adj (S \ E) c' v : ℝ) := by
      exact_mod_cast defects_le hA hdj c'
    have b : (#(defects adj (S \ B) c') : ℝ) ≤ #(defects adj S c) := by
      refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
      simp only [defects, mem_filter, mem_product] at hp ⊢
      rw [hcc _ hp.1.1, hcc _ hp.1.2]
      exact ⟨⟨(mem_sdiff.1 hp.1.1).1, (mem_sdiff.1 hp.1.2).1⟩, hp.2⟩
    have d : ∑ v ∈ B \ E, (defAt adj (S \ E) c' v : ℝ) ≤ #(B \ E) * (1.001 * (η * n)) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun v hv => hdef v (hA ▸ mem_union_right _ hv)
    have k : (#(B \ E) : ℝ) * (1.001 * (η * n)) ≤ η ^ 2 * n / 1000 * (1.001 * (η * n)) :=
      mul_le_mul_of_nonneg_right (hBE.trans hBc) (by positivity)
    have l : η ^ 3 * (0.999 * n) ^ 2 ≤ η ^ 3 * N ^ 2 := by gcongr
    have m : 0 < η ^ 3 * n ^ 2 := by positivity
    linarith
  · have := hdef v hv; nlinarith
  · intro w hw i
    have a := (mem_filter.1 hw).2 i
    have b : (err adj (S \ B) c w i : ℝ) ≤ err adj (S \ E) c' w i := by
      rw [err_congr hcc]; exact_mod_cast err_mono hAB c' w i
    nlinarith

end LargeN
