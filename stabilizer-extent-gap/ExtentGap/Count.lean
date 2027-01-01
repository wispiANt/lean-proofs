module
public import ExtentGap.High
public import ExtentGap.Risk

noncomputable section
public section
open Classical Finset
namespace ExtentGap
variable {n r : ℕ}

theorem cut_card {ι : Type} [Fintype ι] (X : ι → Bits n) :
    (univ.filter (fun Y : ι → Bits (n+1) => cut Y = X)).card ≤ 2^Fintype.card ι := by
  let f := fun Y : ι → Bits (n+1) => fun i => Y i 0
  apply le_trans (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_)
  · simp
  · intro Y hY Z hZ h
    have hc := (mem_filter.mp hY).2.trans (mem_filter.mp hZ).2.symm
    funext i j
    cases j using Fin.cases with
    | zero => exact congrFun h i
    | succ j => exact congrFun (congrFun hc i) j

theorem next_count {ι : Type} [Fintype ι] (hr : 0 < r) (ht : Fintype.card ι = 2*r^2) (n : ℕ) :
    (univ.filter (fun X : ι → Bits (n+1) => balanced X)).card ≤
      2^(4*r^2 + 4*r*(2*r^2)) * 2^(n*r^2) +
        2^(r^2) * (univ.filter (fun X : ι → Bits n => balanced X)).card := by
  let L := univ.filter (fun X : ι → Bits (n+1) => Low (r^2) (cut X))
  let H := univ.filter (fun X : ι → Bits (n+1) => balanced X ∧ ¬ Low (r^2) (cut X))
  have hs : (univ.filter (fun X : ι → Bits (n+1) => balanced X)) ⊆ L ∪ H := by
    intro X hx
    by_cases h : Low (r^2) (cut X)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,h⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · have hc : L.card ≤ 2^Fintype.card ι *
        (univ.filter (fun X : ι → Bits n => Low (r^2) X)).card := by
      apply card_le_mul_card_image_of_maps_to (f := cut)
      · exact fun X hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · intro X _
        exact (card_le_card (filter_subset_filter _ (subset_univ L))).trans (cut_card X)
    apply (hc.trans (Nat.mul_le_mul_left _ (low_count n hr))).trans
    rw [ht,← pow_add,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · apply card_le_mul_card_image_of_maps_to (f := cut)
    · exact fun X hx => mem_filter.mpr ⟨mem_univ _,cut_balanced (mem_filter.mp hx).2.1⟩
    · intro X _
      by_cases h : Low (r^2) X
      · have he : (H.filter fun Y => cut Y = X) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro Y hy
          obtain ⟨hyH,hyX⟩ := mem_filter.mp hy
          exact (mem_filter.mp hyH).2.2 (hyX.symm ▸ h)
        rw [he,card_empty]
        exact Nat.zero_le _
      · apply le_trans _ (high_count X ht h)
        apply card_le_card
        intro Y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1,he⟩

theorem count_aux {ι : Type} [Fintype ι] (n : ℕ) (hr : 0 < r) (ht : Fintype.card ι = 2*r^2) :
    (univ.filter (fun X : ι → Bits n => balanced X)).card ≤
      2^(n*r^2 + 4*r^2 + 8*r^3 + n) := by
  let N := fun k => (univ.filter (fun X : ι → Bits k => balanced X)).card
  induction n with
  | zero =>
    have h : N 0 ≤ 1 := (card_filter_le _ _).trans (by simp [Bits])
    exact h.trans (Nat.one_le_pow _ _ (by decide))
  | succ n ih =>
    have hh := next_count hr ht n
    apply (hh.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ih))).trans
    let b := n*r^2 + 4*r^2 + 8*r^3 + n + r^2
    have h1 : 2^(4*r^2+4*r*(2*r^2)) * 2^(n*r^2) ≤ 2^b := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold b
      nlinarith
    have h2 : 2^(r^2) * 2^(n*r^2 + 4*r^2 + 8*r^3 + n) = 2^b := by
      rw [← pow_add,add_comm]
    apply (Nat.add_le_add h1 h2.le).trans_eq
    rw [← two_mul,← pow_succ']
    congr 1
    unfold b
    ring

theorem tuple_bound {ι : Type} [Fintype ι] (n : ℕ) (hr : 0 < r) (ht : Fintype.card ι = 2*r^2) :
    (tuples ι (id : Bits n → Bits n)).card ≤ 2^(n*r^2 + 4*r^2 + 8*r^3 + n) := by
  simpa only [tuples,Function.id_comp] using (count_aux n hr ht)

theorem basic_moment_count (n : ℕ) (hr : 0 < r) :
    momentCount n (r^2) ≤ 2^(n*r^2 + 4*r^2 + 8*r^3 + n) := by
  exact tuple_bound (ι := Fin (r^2) ⊕ Fin (r^2)) n hr (by simp [two_mul])

end ExtentGap
