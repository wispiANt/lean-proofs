module
public import Multipartite.Round
public import Multipartite.InnerRepair
@[expose] public section
namespace Gap.Law
open Finset Real Inner
open scoped Classical
noncomputable section
variable {X I B : Type} [Fintype X] [Fintype I] [Fintype B]

theorem simultaneous (W : I → Finset X) (b : X → B)
    (w : X → ℕ) (U : Finset X) {t u a : ℝ} (ht : 0 < t)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (L T q m d : ℕ) (ht' : t ≤ T)
    (ha : a + t + L ≤ T) (ha' : 0 ≤ a) (hs : q ≤ T) (hm : 0 < m)
    (meanB : ∀ j : ℕ, a < j → q * (((j : ℝ)+L)/t) ≤ (1-u)*j)
    (over : ∀ i, (univ.filter fun y => q < ((W i).filter fun x => b x = y).card).card ≤ d)
    (budget : ((U.card : ℝ) + (∑ x, (w x : ℝ))/t)/m +
      (Fintype.card I : ℝ) * (2^Fintype.card B * (((T : ℝ)+1) * exp (-(u^2*a)/2))^(d+1)) < 1) :
    ∃ M : Finset X, U ⊆ M ∧ M.card ≤ m ∧ (∀ x ∉ M, w x + L ≤ T) ∧
      ∀ i, ∃ H : Finset B, H.card ≤ 2*d ∧ Capacity b (trim b (W i) H) q ∧
        Robust w b (trim b (W i) H \ M) T L := by
  let S := fun i y => (W i).filter fun x => b x = y
  let D := fun _ : B => independent (mark w U t)
  let E (i : I) (y : B) (g : X → Bool) :=
    (S i y).card ≤ q ∧ ¬ Good w L T ((S i y).filter fun x => survives w U t x (g x))
  let p := ((T : ℝ)+1) * exp (-(u^2*a)/2)
  have he (i : I) (y : B) : (D y).prob (E i y) ≤ p := by
    by_cases hh : (S i y).card ≤ q
    · simp only [E,hh,true_and]
      apply bucket_tail w U _ ht hu hu' L T ht' ha (hh.trans hs)
      intro j hj
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)) (meanB j hj)
    · simp [E,hh,prob]; unfold p; positivity
  let A (i : I) (f : B → X → Bool) := d+1 ≤ (@Finset.filter B (fun y => E i y (f y)) (fun _ => Classical.propDecidable _) univ).card
  have hA (i : I) : (independent D).prob (A i) ≤ 2^Fintype.card B * p^(d+1) :=
    many_subsets D (E i) (d+1) (by unfold p; positivity) (he i)
  have h := (prob_or (independent D) (fun f => m < (removed w U t b f).card)
    (fun f => ∃ i, A i f)).trans_lt
      ((add_le_add (size_bound w U ht b m hm) (union_bound _ A hA)).trans_lt budget)
  obtain ⟨f,hf⟩ := exists_avoid _ h
  obtain ⟨hsize,hfew⟩ := not_or.mp hf
  let M := removed w U t b f
  have mem (x : X) : x ∉ M ↔ survives w U t x (f (b x) x) := by simp [M,removed]
  refine ⟨M,?_,le_of_not_gt hsize,?_,?_⟩
  · intro x hx; by_contra hn; exact ((mem x).mp hn).1 hx
  · intro x hx
    have h' := ((mem x).mp hx).2.1
    exact_mod_cast (show (w x : ℝ) + L ≤ T by linarith)
  intro i
  let O := univ.filter fun y => q < (S i y).card
  let F := @Finset.filter B (fun y => E i y (f y)) (fun _ => Classical.propDecidable _) univ
  have ho : O.card ≤ d := over i
  have hff : F.card ≤ d := Nat.le_of_lt_succ (not_le.mp fun hh => hfew ⟨i,hh⟩)
  have cap (y) (hy : y ∉ O ∪ F) : (S i y).card ≤ q := by
    exact le_of_not_gt fun h' => hy (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  refine ⟨O ∪ F,(card_union_le _ _).trans (by omega),?_,?_⟩
  · intro y
    by_cases hy : y ∈ O ∪ F
    · have hh : (trim b (W i) (O ∪ F)).filter (fun x => b x = y) = ∅ := by
        ext x; simp [trim]; grind
      simp [hh]
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap y hy)
  · intro y J hJ ne
    have nJ := ne
    obtain ⟨x,hx⟩ := ne
    obtain ⟨hx,ex⟩ := mem_filter.mp (hJ hx)
    have hy := (mem_trim.mp (mem_sdiff.mp hx).1).2
    rw [ex] at hy
    have good : Good w L T ((S i y).filter fun x => survives w U t x (f y x)) := by
      by_contra bad
      apply hy; apply mem_union_right; simp only [F,mem_filter]; exact ⟨mem_univ _,cap y hy,bad⟩
    refine good J ?_ nJ
    intro z hz
    obtain ⟨hz,ez⟩ := mem_filter.mp (hJ hz)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_trim.mp hz).1,ez⟩, ez ▸ (mem z).mp hz'⟩
