module

public import CrossBiased.Changes

@[expose] public section

open Finset
open scoped Classical
namespace CrossBiased
variable {n t d : ℕ} {p q : ℝ} {R : Rows n}

theorem realize_counts (S : Point n) (e : Fin d ↪ Fin n) (he : ∀ i, e i ∉ S)
    (X : Point d) (k : ℤ) (hk : 0 ≤ k) (hL : k ≤ S.card) :
    ∃ x : Point n, traceOn e x = X ∧ ((x ∩ S).card : ℤ) = k := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (s := S) (show k.toNat ≤ S.card by omega)
  refine ⟨U ∪ X.map e,?_,?_⟩
  · ext i
    have hn : e i ∉ U := fun h => he i (hu h)
    simp [traceOn,hn]
  · have h : (U ∪ X.map e) ∩ S = U := by
      ext i
      have hn : i ∈ X.map e → i ∉ S := by
        intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact he j
      have h₁ : i ∈ U → i ∈ S := @hu i
      simp only [mem_inter,mem_union]
      tauto
    rw [h,hc]
    omega

theorem recorded_range (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) {Z : Point r.d} (hz : Recorded t r.S.card r.f Z) :
    0 ≤ r.f Z ∧ r.f Z ≤ (r.S.card : ℤ) - t := by
  obtain ⟨a,ha,hz',hk,hl,hu⟩ := hz
  let D := component t r.S.card r.f Z
  have hZ : Z ∈ D := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,ha,hz',hk,hl,hu⟩,.refl⟩
  have hA (x : Point n) : x ∈ R.1 ↔
      (r.S.card : ℤ) - r.f (traceOn r.e x) ≤ (x ∩ r.S).card := by
    rw [congrArg Prod.fst r.rows]
    simp [layout]
  have hB (x : Point n) : x ∈ R.2 ↔
      (t : ℤ) + r.f (traceOn r.e x)ᶜ ≤ (x ∩ r.S).card := by
    rw [congrArg Prod.snd r.rows]
    simp [layout]
  constructor
  · by_contra! hn
    have hc := layout_cross t r.S r.e r.outside (lower r.f D)
      (lower_edges ha r.edges r.earlier Z)
    obtain ⟨y,hy,hc'⟩ := realize_counts r.S r.e r.outside Zᶜ ((t : ℤ)+r.f Z-1)
      (by omega) (by have := r.core_size; omega)
    have hnew : y ∈ (layout t r.S r.e (lower r.f D)).2 := by
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [hy,compl_compl,lower,if_pos hZ]
      omega
    have hy' : y ∈ R.2 := by
      apply maximal_left hd.symm (wins_symm hw)
      intro x hx
      apply hc.symm _ hnew
      rw [hA] at hx
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [lower]
      split
      · rename_i hm
        have h := (component_height hm).2
        have := card_le_card (show x ∩ r.S ⊆ r.S from inter_subset_right)
        omega
      · exact hx
    rw [hB,hy,compl_compl] at hy'
    omega
  · by_contra! hn
    have hc := layout_cross t r.S r.e r.outside (raise r.f a D)
      (raise_edges ha r.edges r.earlier Z)
    obtain ⟨x,hx,hc'⟩ := realize_counts r.S r.e r.outside (insert a Z)
      ((r.S.card : ℤ)-r.f Z-1) (by omega) (by have := r.core_size; omega)
    have hnew : x ∈ (layout t r.S r.e (raise r.f a D)).1 := by
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [hx,raise,mem_insert_self,
        erase_insert hz',hZ,and_self,if_true]
      omega
    have hx' : x ∈ R.1 := by
      apply maximal_left hd hw
      intro y hy
      apply hc _ hnew
      rw [hB] at hy
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [raise]
      split
      · rename_i hm
        have h := (component_height hm.2).2
        have h' := (recorded_at ha (component_height hm.2).1).2.1
        rw [insert_erase hm.1] at h'
        have := card_le_card (show y ∩ r.S ⊆ r.S from inter_subset_right)
        omega
      · exact hy
    rw [hA,hx] at hx'
    omega
end CrossBiased
