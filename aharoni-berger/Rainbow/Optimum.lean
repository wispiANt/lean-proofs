module
public import Rainbow.Permanent
public import Rainbow.Potential
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type}

theorem available_mass [Fintype Y] (R : Finset I) (G : I → Finset Y)
    (D C Z : Finset Y) (cover : ∀ y, y ∉ D → y ∉ C → y ∈ Z)
    {d k t : ℕ} (hc : R.card = t+1) (hg : ∀ i ∈ R, d ≤ (G i).card)
    (light : ∀ y, freq R G y ≤ d)
    (hz : Z.card + k ≤ t) (hh : (hits R G D).card + k ≤ t) :
    ((2*(k:ℝ)+1-t) * d) ≤ ∑ y ∈ C, (freq (R \ hits R G D) G y : ℝ) := by
  let B := R \ hits R G D
  have sub : B ⊆ R := sdiff_subset
  have count : k+1 ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset (show hits R G D ⊆ R from filter_subset _ _)]
    omega
  have h : B.card*d ≤ (∑ y ∈ C, freq B G y) + ∑ y ∈ Z, freq B G y := by
    rw [freq_sum,freq_sum,← sum_add_distrib,← sum_const_nat (s:=B) (m:=d) (f:=fun _ => d) (by simp)]
    apply sum_le_sum
    intro i hi
    have s : G i ⊆ (C ∩ G i) ∪ (Z ∩ G i) := by
      intro y hy
      by_cases h : y ∈ C
      · exact mem_union_left _ (mem_inter.mpr ⟨h,hy⟩)
      have hn : y ∉ D := fun hd => (mem_sdiff.mp hi).2 (mem_filter.mpr
        ⟨sub hi,y,mem_inter.mpr ⟨hd,hy⟩⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨cover y hn h,hy⟩)
    exact (hg i (sub hi)).trans ((card_le_card s).trans (card_union_le _ _))
  have z : (∑ y ∈ Z, freq B G y) ≤ Z.card*d := by
    rw [← sum_const_nat (s:=Z) (m:=d) (f:=fun _ => d) (by simp)]
    exact sum_le_sum fun y _ => (card_le_card (filter_subset_filter _ sub)).trans (light y)
  have h' : (k+1+k)*d ≤ (∑ y ∈ C, freq B G y) + t*d := by
    have := Nat.mul_le_mul_right d count
    have := Nat.mul_le_mul_right d hz
    simp only [Nat.add_mul] at *
    omega
  have h'' : ((k:ℝ)+1+k)*d ≤ (∑ y ∈ C, (freq B G y : ℝ)) + (t:ℝ)*d := by exact_mod_cast h'
  unfold B at h''
  linarith

theorem optimum [Fintype X] [Fintype Y] {E : Board I X Y} {R : Finset I} {P : Finset X}
    {d L k : ℕ} (hk : Lower (d-L) k) (hl : L ≤ d)
    (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d)) (closed : Closed E R P)
    (light : ∀ y, (R.filter (Hit E P {y})).card ≤ d)
    {x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (margin : (R.card:ℝ) * exp (b*((P.card:ℝ)-k)) < exp (x*L)) :
    b * ((2*(k:ℝ)+1-P.card) * d) ≤ ((P.card:ℝ)+d) * (exp x-1) := by
  have ex : ∀ i, ∃ F : Finset Y, i ∈ R → F ⊆ (E i).image Prod.snd ∧ F.card = P.card+d := by
    intro i
    by_cases hi : i ∈ R
    · obtain ⟨f,hf,cf⟩ := exists_subset_card_eq
        ((hr i hi).1.trans_eq (card_image_iff.mpr (hr i hi).2.2).symm)
      exact ⟨f,fun _ => ⟨hf,cf⟩⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  choose F hf using ex
  have cf := fun i hi => (hf i hi).2
  let G := outside E P
  obtain ⟨A,⟨T,ht⟩,ha⟩ := closed
  let ok := fun D => (∃ U ∈ A, Avoid D U) ∧ ∀ i ∈ R, (D ∩ F i).card ≤ L
  let score := fun D => cost R F x D / exp (b*(hits R G D).card)
  let pool := (univ : Finset (Finset Y)).filter ok
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_univ _,⟨T,ht,by simp [Avoid]⟩,by simp⟩
  obtain ⟨D,hd,minD⟩ := exists_min_image pool score ⟨_,empty⟩
  obtain ⟨⟨U,hu,hd'⟩,loss⟩ := (mem_filter.mp hd).2
  have rows := tracked_rows F hl hr (fun i hi => (hf i hi).1) cf D loss
  let A' := {V | V ∈ A ∧ Avoid D V}
  have st : Stable (trim E D) R P A' := stable_trim ha
  have ne : A'.Nonempty := ⟨U,hu,hd'⟩
  have pres : Present (hits R G D) A' := by
    intro V hv i hi
    exact forced ha hv.1 hv.2 (mem_filter.mp hi).1 ((hit_iff E P D i).mpr (mem_filter.mp hi).2)
  have hh := compress hk hc rows st ne pres
  have cheap := minD ∅ empty
  have zero : hits R G ∅ = ∅ := by ext; simp [hits,Finset.Nonempty]
  unfold score at cheap
  rw [zero] at cheap
  have c0 : cost R F x ∅ = R.card := by simp [cost]
  rw [c0] at cheap
  simp only [card_empty,Nat.cast_zero,mul_zero,exp_zero,div_one] at cheap
  have strict : ∀ i ∈ R, (D ∩ F i).card < L := by
    intro i hi
    have one : exp (x*((D ∩ F i).card:ℝ)) ≤ cost R F x D :=
      single_le_sum (f := fun j => exp (x*((D ∩ F j).card:ℝ))) (fun _ _ => (exp_pos _).le) hi
    have bound : ((hits R G D).card : ℝ) + k ≤ P.card := by exact_mod_cast hh
    have h := one.trans ((div_le_iff₀ (exp_pos _)).mp cheap)
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr bound) hb.le))
      (Nat.cast_nonneg _))
    exact_mod_cast lt_of_mul_lt_mul_left (exp_lt_exp.mp (h'.trans_lt margin)) hx.le
  let C := univ.filter (fun y => y ∉ D ∧ ∃ V ∈ A', Avoid {y} V)
  let Z := univ.filter (fun y => y ∉ D ∧ y ∉ C)
  have cover : ∀ y, y ∉ D → y ∉ C → y ∈ Z := fun y a b => mem_filter.mpr ⟨mem_univ _,a,b⟩
  have hz : Z.card+k ≤ P.card := by
    apply permanent hk hc rows st ne
    intro V hv y hy
    obtain ⟨hn,hny⟩ := (mem_filter.mp hy).2
    by_contra h
    exact hny (mem_filter.mpr ⟨mem_univ _,hn,V,hv,fun e he eq =>
      h (mem_image.mpr ⟨e,he,mem_singleton.mp eq⟩)⟩)
  have light' : ∀ y, freq R G y ≤ d := by
    intro y
    apply le_trans _ (light y)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(hit_iff E P {y} i).mpr
      ⟨y,mem_inter.mpr ⟨mem_singleton_self _,(mem_filter.mp hi).2⟩⟩⟩
  have mass := available_mass R G D C Z cover hc (outside_size hr) light' hz hh
  apply (mul_le_mul_of_nonneg_left mass hb.le).trans
  rw [← Nat.cast_add]
  apply local_score R F G x b D C hx (disjoint_left.mpr (fun _ h => (mem_filter.mp h).2.1))
    cf (card_pos.mp (by omega))
  intro y hy
  obtain ⟨hn,V,hv,hvy⟩ := (mem_filter.mp hy).2
  apply minD
  refine mem_filter.mpr ⟨mem_univ _,⟨V,hv.1,?_⟩,?_⟩
  · intro a he hh'
    rcases mem_insert.mp hh' with eq | hdv
    · exact hvy a he (mem_singleton.mpr eq)
    · exact hv.2 a he hdv
  · intro i hi
    have sub : insert y D ∩ F i ⊆ insert y (D ∩ F i) := by
      intro z hz
      simp at hz ⊢
      grind
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (strict i hi))

end Rainbow
