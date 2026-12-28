module

public import Joined.Location.ExpansionOrder

@[expose] public section

namespace Window.Location

open Finset

private theorem insert_zero_omits {M : ℕ} (z : Fin (M+1)) (X : Row M) :
    z ∉ X.map z.succAboveEmb := by
  intro hz
  obtain ⟨x,_,hx⟩ := mem_map.mp hz
  exact Fin.succAbove_ne z x hx

private theorem delete_insert_zero {M : ℕ} (z : Fin (M+1)) (X : Row M) :
    deleteAt z (X.map z.succAboveEmb) = X := by
  apply (map_injective z.succAboveEmb)
  exact deleteAt_map z _ (insert_zero_omits z X)

private theorem insert_suffix_prefix {M : ℕ} (b : ℕ) (z : Fin (M+1)) (hz : b ≤ z.val)
    (X : Row M) : prefixCount b (X.map z.succAboveEmb) = prefixCount b X := by
  have h (x : Fin M) : (z.succAbove x).val < b ↔ x.val < b := by
    by_cases hx : z ≤ x.castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ hx]
      change z.val ≤ x.val at hx
      change x.val+1 < b ↔ x.val < b
      omega
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hx)]
      rfl
  unfold prefixCount
  have he : X.map z.succAboveEmb ∩ initialSegment (M+1) b =
      (X ∩ initialSegment M b).map z.succAboveEmb := by
    ext y
    simp only [mem_inter, mem_map, mem_initialSegment, Fin.coe_succAboveEmb]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x, ⟨hx,(h x).1 hy⟩, rfl⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(h x).2 hx'⟩
  rw [he,card_map]


private theorem order_index_ge_cut {L d : ℕ} (X : Row L) (hX : X.card = d)
    (j : Fin d) (b : ℕ) :
    b ≤ (X.orderEmbOfFin hX j).val ↔ prefixCount b X ≤ j.val := by
  let z := X.orderEmbOfFin hX j
  have hz := count_before_order_index X hX j
  have hm (a c : ℕ) (h : a ≤ c) : prefixCount a X ≤ prefixCount c X := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_initialSegment.mpr ((mem_initialSegment.mp (mem_inter.mp hx).2).trans_le h)⟩
  constructor
  · exact fun h => (hm _ _ h).trans_eq hz
  · intro h
    by_contra! hn
    have hsub : X ∩ initialSegment L z.val ⊂ X ∩ initialSegment L b := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_initialSegment.mpr
        ((mem_initialSegment.mp (mem_inter.mp hx).2).trans hn)⟩,?_⟩
      intro he
      have hh : z ∈ X ∩ initialSegment L b := mem_inter.mpr
        ⟨orderEmbOfFin_mem _ _ _,mem_initialSegment.mpr hn⟩
      rw [← he] at hh
      exact (lt_irrefl z.val) (mem_initialSegment.mp (mem_inter.mp hh).2)
    exact (not_lt_of_ge h) (hz ▸ card_lt_card hsub)

/-- On the feasible ranks the explicit ordinal definition is exactly
uniform averaging over the zeros in the suffix. -/
theorem suffix_expansion_eq_zero_average {M : ℕ} (b : ℕ) (g : Test M) (X : Row (M+1))
    (h : prefixCount b Xᶜ < Xᶜ.card) :
    suffixExpansion b g X =
      (∑ z ∈ (univ.filter fun z : Fin (M+1) => b ≤ z.val ∧ z ∉ X), g (deleteAt z X)) /
        ((Xᶜ.card-prefixCount b Xᶜ:ℕ):ℝ) := by
  let q := Xᶜ.card-prefixCount b Xᶜ
  have hX : 0 < Xᶜ.card := by omega
  have hq : 1 ≤ q := by dsimp [q]; omega
  rw [suffixExpansion,dite_eq_left hX,show max 1 q = q from max_eq_right hq]
  dsimp only
  change (∑ j ∈ range q, g (deleteAt (zeroFromRight X j hX) X))/(q:ℝ) = _/(q:ℝ)
  congr 1
  apply sum_bij (fun j _ => zeroFromRight X j hX)
  · intro j hj
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_univ _,?_,zeroFromRight_mem X j hX⟩
    exact (order_index_ge_cut Xᶜ rfl _ b).mpr (by
      change prefixCount b Xᶜ ≤ Xᶜ.card-1-j
      dsimp [q] at hj'
      omega)
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    unfold zeroFromRight at he
    have hv := congrArg Fin.val (((Xᶜ).orderEmbOfFin rfl).injective he)
    dsimp [q] at hi' hj'
    change Xᶜ.card-1-i = Xᶜ.card-1-j at hv
    omega
  · intro z hz
    obtain ⟨_,hzb,hzX⟩ := mem_filter.mp hz
    have hzm : z ∈ (univ : Row Xᶜ.card).map ((Xᶜ).orderEmbOfFin rfl).toEmbedding := by
      rw [map_orderEmbOfFin_univ]
      exact mem_compl.mpr hzX
    obtain ⟨i,_,rfl⟩ := mem_map.mp hzm
    have hbi : prefixCount b Xᶜ ≤ i.val := (order_index_ge_cut Xᶜ rfl i b).mp hzb
    refine ⟨Xᶜ.card-1-i.val,mem_range.mpr (by have := i.isLt; dsimp [q]; omega),?_⟩
    unfold zeroFromRight
    apply congrArg (fun j => (Xᶜ).orderEmbOfFin rfl j)
    apply Fin.ext
    change Xᶜ.card-1-(Xᶜ.card-1-i.val) = i.val
    have := i.isLt
    omega
  · intros
    rfl

/-- Conditional on the rank, pairs consisting of a word and a selected
suffix zero are in bijection with a shorter word and an arbitrary position
in the longer suffix. The equality includes unnormalized counting factors. -/
theorem suffix_zero_rank_sum {M d : ℕ} (b a : ℕ) (f : Test M) :
    ∑ Y ∈ (slice (M+1) d).filter (fun Y => prefixCount b Y = a),
      ∑ z ∈ (univ.filter fun z : Fin (M+1) => b ≤ z.val ∧ z ∉ Y), f (deleteAt z Y) =
      ((M+1-b:ℕ):ℝ) * ∑ X ∈ (slice M d).filter (fun X => prefixCount b X = a), f X := by
  classical
  let S := univ.filter fun z : Fin (M+1) => b ≤ z.val
  let T := (slice (M+1) d).filter (fun Y => prefixCount b Y = a)
  let U := (slice M d).filter (fun X => prefixCount b X = a)
  have hS : S.card = M+1-b := by
    have h : S = (initialSegment (M+1) b)ᶜ := by ext z; simp [S,mem_initialSegment]
    rw [h,card_compl,Fintype.card_fin]
    by_cases hb : b ≤ M+1
    · rw [card_initialSegment hb]
    · have he : initialSegment (M+1) b = univ := by
        apply eq_univ_of_forall
        intro z
        exact mem_initialSegment.mpr (by have := z.isLt; omega)
      rw [he,card_univ,Fintype.card_fin]
      omega
  have hF (Y : Row (M+1)) :
      (univ.filter fun z : Fin (M+1) => b ≤ z.val ∧ z ∉ Y) = S.filter (fun z => z ∉ Y) := by
    ext z
    simp [S]
  change (∑ Y ∈ T, ∑ z ∈ _, f (deleteAt z Y)) = _
  simp_rw [hF,sum_filter]
  rw [sum_comm]
  have hZ (z : Fin (M+1)) (hz : z ∈ S) :
      ∑ Y ∈ T, (if z ∉ Y then f (deleteAt z Y) else 0) = ∑ X ∈ U, f X := by
    rw [← sum_filter]
    have hzb := (mem_filter.mp hz).2
    apply sum_bij (fun Y _ => deleteAt z Y)
    · intro Y hY
      obtain ⟨hYT, hzY⟩ := mem_filter.mp hY
      obtain ⟨hYd, hYa⟩ := mem_filter.mp hYT
      refine mem_filter.mpr ⟨mem_slice.mpr (deleteAt_order_card _ _ hzY (mem_slice.mp hYd)),?_⟩
      have hh := insert_suffix_prefix b z hzb (deleteAt z Y)
      rw [deleteAt_map z Y hzY,hYa] at hh
      exact hh.symm
    · intro Y hY Y' hY' he
      have hYz := (mem_filter.mp hY).2
      have hYz' := (mem_filter.mp hY').2
      rw [← deleteAt_map z Y hYz,← deleteAt_map z Y' hYz',he]
    · intro X hX
      obtain ⟨hXd,hXa⟩ := mem_filter.mp hX
      refine ⟨X.map z.succAboveEmb, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_slice.mpr (by rw [card_map,mem_slice.mp hXd]), ?_⟩, insert_zero_omits z X⟩,
        delete_insert_zero z X⟩
      rwa [insert_suffix_prefix b z hzb X]
    · intros
      rfl
  rw [sum_congr rfl hZ, sum_const, hS, nsmul_eq_mul]
  simp only [U,sum_filter]

/-- The expectation on any feasible input rank equals the expectation
on the same prefix count after expansion. The unnormalized form records
the number of suffix zeros before and after the operation. -/
theorem suffix_expansion_feasible_rank {M d : ℕ} (b a : ℕ) (hb : b ≤ M+1)
    (hq : 0 < M+1-d+a-b) (hd : d ≤ M+1)
    (g : Test M) :
    ((M+1-d+a-b:ℕ):ℝ) *
      (∑ Y ∈ (slice (M+1) d).filter (fun Y => prefixCount b Y = a), suffixExpansion b g Y) =
      ((M+1-b:ℕ):ℝ) *
        ∑ X ∈ (slice M d).filter (fun X => prefixCount b X = a), g X := by
  rw [mul_sum]
  refine (sum_congr rfl (fun Y hY => ?_)).trans (suffix_zero_rank_sum b a g)
  obtain ⟨hYd,hYa⟩ := mem_filter.mp hY
  have hC : Yᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,mem_slice.mp hYd]
  have hh := complement_prefix_count Y hb
  have hZ : Yᶜ.card-prefixCount b Yᶜ = M+1-d+a-b := by omega
  have hStrict : prefixCount b Yᶜ < Yᶜ.card := by omega
  rw [suffix_expansion_eq_zero_average b g Y hStrict,hZ]
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne')


end Window.Location
