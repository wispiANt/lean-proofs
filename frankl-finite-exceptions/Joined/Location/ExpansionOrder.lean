module

public import Joined.Location.ZeroDeletion

@[expose] public section

namespace Window.Location

open Finset

theorem order_of_prefix_count_le {n d : ℕ} (X Y : Row n) (hX : X.card = d)
    (hY : Y.card = d) (h : ∀ b, prefixCount b Y ≤ prefixCount b X) :
    ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i := by
  intro i
  by_contra! hn
  let b := (X.orderEmbOfFin hX i).val
  let T := Y.orderEmbOfFin hY
  let I := initialSegment d (i.val+1)
  have hsub : I.map T.toEmbedding ⊆ Y ∩ initialSegment n b := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    have hj' := mem_initialSegment.mp hj
    have hji : j ≤ i := by change j.val ≤ i.val; omega
    exact mem_inter.mpr ⟨orderEmbOfFin_mem _ _ _, mem_initialSegment.mpr
      ((T.monotone hji).trans_lt hn)⟩
  have hc := card_le_card hsub
  rw [card_map,show I.card = i.val+1 by exact card_initialSegment i.isLt] at hc
  change i.val+1 ≤ prefixCount b Y at hc
  have hu := count_before_order_index X hX i
  have hv := h b
  change prefixCount b X = i.val at hu
  omega

private theorem initial_average_antitone (F : ℕ → ℝ) (hF : Antitone F)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ j ∈ range q, F j)/(q:ℝ) ≤ (∑ j ∈ range p, F j)/(p:ℝ) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hpq
  let a := (∑ j ∈ range p, F j)/(p:ℝ)
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hpa : (p:ℝ)*a = ∑ j ∈ range p, F j := by dsimp [a]; field_simp
  have hb (j : ℕ) : F (p+j) ≤ a := by
    apply (le_div_iff₀ hpr).mpr
    calc
      _ = ∑ _ ∈ range p, F (p+j) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun k hk => hF (by have := mem_range.mp hk; omega)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((p+u:ℕ):ℝ))).mpr
  change (∑ j ∈ range (p+u), F j) ≤ a*((p+u:ℕ):ℝ)
  rw [sum_range_add]
  calc
    _ ≤ (∑ j ∈ range p, F j) + ∑ _ ∈ range u, a := add_le_add le_rfl
      (sum_le_sum fun j _ => hb j)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add]; linarith only [hpa]

def zeroFromRight {M : ℕ} (X : Row (M+1)) (j : ℕ) (h : 0 < Xᶜ.card) :
    Fin (M+1) :=
  (Xᶜ).orderEmbOfFin rfl ⟨Xᶜ.card-1-j, by omega⟩

theorem zeroFromRight_mem {M : ℕ} (X : Row (M+1)) (j : ℕ) (h : 0 < Xᶜ.card) :
    zeroFromRight X j h ∉ X := mem_compl.mp (orderEmbOfFin_mem _ _ _)

private theorem zeroFromRight_antitone {M : ℕ} (X : Row (M+1)) (h : 0 < Xᶜ.card) :
    Antitone (fun j => zeroFromRight X j h) := by
  intro j k hj
  exact ((Xᶜ).orderEmbOfFin rfl).monotone (show Xᶜ.card-1-k ≤ Xᶜ.card-1-j by omega)

theorem deletion_position_gain {M d : ℕ} (g : Test M) (hg : ShiftedTest (d := d) g)
    (X : Row (M+1)) (hX : X.card = d) {x y : Fin (M+1)} (hx : x ∉ X) (hy : y ∉ X)
    (hxy : x ≤ y) : g (deleteAt x X) ≤ g (deleteAt y X) := by
  let A := (deleteAt x X).orderEmbOfFin (deleteAt_order_card x X hx hX)
  let B := (deleteAt y X).orderEmbOfFin (deleteAt_order_card y X hy hX)
  have h : ∀ i, A i ≤ B i := by
    intro i
    change (A i).val ≤ (B i).val
    change ((deleteAt x X).orderEmbOfFin _ i).val ≤ ((deleteAt y X).orderEmbOfFin _ i).val
    rw [deleteAt_position x X hx hX i, deleteAt_position y X hy hX i]
    by_cases h : y < X.orderEmbOfFin hX i
    · simp [h,hxy.trans_lt h]
    · simp [h]
  have hh := shifted_test_monotone_ordered g hg A B A.strictMono B.strictMono h
  simpa only [A,B,image_orderEmbOfFin_univ] using hh

private theorem zeroFromRight_eq {M t : ℕ} (X : Row (M+1)) (j : ℕ)
    (h : 0 < Xᶜ.card) (ht : Xᶜ.card = t) (ht' : 0 < t) :
    ((Xᶜ).orderEmbOfFin ht ⟨t-1-j, by omega⟩) = zeroFromRight X j h := by
  subst t
  rfl

private theorem reverse_zero_same_ordinal_order {M d : ℕ} (g : Test M)
    (hg : ShiftedTest (d := d) g) (X Y : Row (M+1))
    (hX : X.card = d) (hY : Y.card = d) (hx : 0 < Xᶜ.card) (hy : 0 < Yᶜ.card)
    (hXY : ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i) (j : ℕ) :
    g (deleteAt (zeroFromRight X j hx) X) ≤ g (deleteAt (zeroFromRight Y j hy) Y) := by
  have hXC : Xᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,hX]
  have hYC : Yᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,hY]
  let k : Fin (M+1-d) := ⟨M+1-d-1-j,by omega⟩
  have h := delete_zero_ordinal_order X Y hX hY hXY k
  have hx' : ((Xᶜ).orderEmbOfFin hXC k) = zeroFromRight X j hx := by
    exact zeroFromRight_eq X j hx hXC (by omega)
  have hy' : ((Yᶜ).orderEmbOfFin hYC k) = zeroFromRight Y j hy := by
    exact zeroFromRight_eq Y j hy hYC (by omega)
  let x := zeroFromRight X j hx
  let y := zeroFromRight Y j hy
  let A := (deleteAt x X).orderEmbOfFin (deleteAt_order_card x X (zeroFromRight_mem X j hx) hX)
  let B := (deleteAt y Y).orderEmbOfFin (deleteAt_order_card y Y (zeroFromRight_mem Y j hy) hY)
  have h' : ∀ i, A i ≤ B i := by
    dsimp only at h
    simpa only [hx',hy'] using h
  have hc := shifted_test_monotone_ordered g hg A B A.strictMono B.strictMono h'
  simpa only [A,B,image_orderEmbOfFin_univ] using hc

/-- Average over the zeros in the suffix, with the last zero used when
the suffix contains no zero. The test is defined on all input words. -/
noncomputable def suffixExpansion {M : ℕ} (b : ℕ) (g : Test M) : Test (M+1) :=
  fun X => if h : 0 < Xᶜ.card then
    let q := max 1 (Xᶜ.card-prefixCount b Xᶜ)
    (∑ j ∈ range q, g (deleteAt (zeroFromRight X j h) X))/(q:ℝ)
  else 0

/-- The actual suffix operation preserves order on rows. -/
theorem suffix_expansion_order {M d : ℕ} (b : ℕ) (hb : b ≤ M+1) (g : Test M)
    (hg : ShiftedTest (d := d) g) (X Y : Row (M+1))
    (hX : X.card = d) (hY : Y.card = d)
    (hXY : ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i) :
    suffixExpansion b g X ≤ suffixExpansion b g Y := by
  have hXC : Xᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,hX]
  have hYC : Yᶜ.card = M+1-d := by rw [card_compl,Fintype.card_fin,hY]
  have hc : Xᶜ.card = Yᶜ.card := hXC.trans hYC.symm
  by_cases hx : 0 < Xᶜ.card
  · have hy : 0 < Yᶜ.card := hc ▸ hx
    unfold suffixExpansion
    rw [dite_eq_left hx,dite_eq_left hy]
    let qX := max 1 (Xᶜ.card-prefixCount b Xᶜ)
    let qY := max 1 (Yᶜ.card-prefixCount b Yᶜ)
    have hp : prefixCount b Y ≤ prefixCount b X := by
      have h := @ordered_end_prefix_count _ _ _ 0 b b
        (Y.orderEmbOfFin hY) (X.orderEmbOfFin hX)
        (Y.orderEmbOfFin hY).strictMono (X.orderEmbOfFin hX).strictMono
        (fun i => by simpa using hXY i) (by simp)
      simpa only [image_orderEmbOfFin_univ] using h
    have hs : qY ≤ qX := by
      have h₁ := complement_prefix_count X hb
      have h₂ := complement_prefix_count Y hb
      exact max_le_max_left 1 (by omega)
    let F (j : ℕ) := g (deleteAt (zeroFromRight X j hx) X)
    have hF : Antitone F := by
      intro j k hj
      exact deletion_position_gain g hg X hX (zeroFromRight_mem X k hx)
        (zeroFromRight_mem X j hx) (zeroFromRight_antitone X hx hj)
    refine (initial_average_antitone F hF (by dsimp [qY]; omega) hs).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun j _ => reverse_zero_same_ordinal_order g hg X Y hX hY hx hy hXY j
  · have hy : ¬ 0 < Yᶜ.card := hc ▸ hx
    simp [suffixExpansion,hx,hy]

/-- A smaller suffix gives a pointwise larger expanded test. The full
suffix is precisely uniform deletion of a zero. -/
theorem suffix_expansion_domination {M d : ℕ} (g : Test M) (hg : ShiftedTest (d := d) g)
    (X : Row (M+1)) (hX : X.card = d) : Monotone (fun b => suffixExpansion b g X) := by
  intro a b hab
  by_cases hx : 0 < Xᶜ.card
  · simp only [suffixExpansion,dite_eq_left hx]
    let F (j : ℕ) := g (deleteAt (zeroFromRight X j hx) X)
    have hF : Antitone F := by
      intro j k hj
      exact deletion_position_gain g hg X hX (zeroFromRight_mem X k hx)
        (zeroFromRight_mem X j hx) (zeroFromRight_antitone X hx hj)
    have hp : prefixCount a Xᶜ ≤ prefixCount b Xᶜ := by
      apply card_le_card
      intro i hi
      exact mem_inter.mpr ⟨(mem_inter.mp hi).1,
        mem_initialSegment.mpr ((mem_initialSegment.mp (mem_inter.mp hi).2).trans_le hab)⟩
    exact initial_average_antitone F hF (by omega) (max_le_max_left 1 (by omega))
  · simp [suffixExpansion,hx]

/-- The output of the suffix expansion is a shifted test, including the
fallback for an empty zero suffix. -/
theorem suffix_expansion_shifted {M d : ℕ} (b : ℕ) (hb : b ≤ M+1) (g : Test M)
    (hg : ShiftedTest (d := d) g) : ShiftedTest (d := d) (suffixExpansion b g) := by
  constructor
  · intro X hX
    by_cases hx : 0 < Xᶜ.card
    · rw [suffixExpansion,dite_eq_left hx]
      let q := max 1 (Xᶜ.card-prefixCount b Xᶜ)
      have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by dsimp [q]; omega)
      have htest (j : ℕ) := hg.1 (deleteAt (zeroFromRight X j hx) X)
        (mem_slice.mpr (deleteAt_order_card _ _ (zeroFromRight_mem X j hx) (mem_slice.mp hX)))
      exact ⟨div_nonneg (sum_nonneg fun j _ => (htest j).1) hq.le, (div_le_one hq).2
        ((sum_le_sum (fun j (_ : j ∈ range q) => (htest j).2)).trans_eq (by simp))⟩
    · simp [suffixExpansion,hx]
  · intro X hX x hx y hy hxy
    have hC := mem_slice.mp hX
    have hY := (card_rightShift hx hy).trans hC
    exact suffix_expansion_order b hb g hg X _ hC hY
      (order_of_prefix_count_le X _ hC hY (fun _ => prefixCount_rightShift_le hx hy hxy))

/-- When the suffix is filled with ones, the fallback deletion of the
last zero dominates deleting any other zero, in particular uniform
deletion within the preceding part. -/
theorem suffix_expansion_full_suffix {M d : ℕ} (b : ℕ) (g : Test M)
    (hg : ShiftedTest (d := d) g) (X : Row (M+1)) (hX : X.card = d)
    (hz : 0 < Xᶜ.card) (hfilled : ∀ x : Fin (M+1), b ≤ x.val → x ∈ X) :
    ∀ z ∉ X, g (deleteAt z X) ≤ suffixExpansion b g X := by
  intro z hzX
  have hPrefix : prefixCount b Xᶜ = Xᶜ.card := by
    unfold prefixCount
    congr 1
    exact inter_eq_left.mpr fun x hx => mem_initialSegment.mpr
      (lt_of_not_ge fun hh => (mem_compl.mp hx) (hfilled x hh))
  have hf : suffixExpansion b g X = g (deleteAt (zeroFromRight X 0 hz) X) := by
    simp [suffixExpansion,hz,hPrefix]
  rw [hf]
  apply deletion_position_gain g hg X hX hzX (zeroFromRight_mem X 0 hz)
  have hmem : z ∈ (univ : Row Xᶜ.card).map ((Xᶜ).orderEmbOfFin rfl).toEmbedding := by
    rw [map_orderEmbOfFin_univ]
    exact mem_compl.mpr hzX
  obtain ⟨j,_,rfl⟩ := mem_map.mp hmem
  unfold zeroFromRight
  apply ((Xᶜ).orderEmbOfFin rfl).monotone
  change j.val ≤ Xᶜ.card-1-0
  have := j.isLt
  omega

end Window.Location
