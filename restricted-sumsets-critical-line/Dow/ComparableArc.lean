module

public import Dow.Arc

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow.Comparable
variable {p : ℕ} [Fact p.Prime]

def cover (S : Finset (ZMod p)) (t : ZMod p) (l : ℕ) : Finset (ZMod p) :=
  S.biUnion fun x => arc x t l

omit [Fact p.Prime] in
lemma rightArc {S : Finset (ZMod p)} {t : ZMod p} {l : ℕ}
    {x y : ZMod p} (hx : x ∈ S) (h : y ∈ arc x t l) : y ∈ cover S t l :=
  mem_biUnion.mpr ⟨x,hx,h⟩

lemma narrow (S B : Finset (ZMod p)) {t : ZMod p} (ht : t ≠ 0)
    {l e : ℕ} (h : ∀ x ∈ S, #(arc x t l ∩ B) ≤ e)
    (hn : ∀ x ∈ S, ∀ y ∈ S, (x/t).val < (y/t).val+l) :
    #(cover S t l ∩ B) ≤ 2*e := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [cover]
  obtain ⟨a,ha,hm⟩ := exists_min_image S (fun x => (x/t).val) hs
  obtain ⟨b,hb,hM⟩ := exists_max_image S (fun x => (x/t).val) hs
  have sub : cover S t l ∩ B ⊆ (arc a t l ∩ B) ∪ (arc b t l ∩ B) := by
    intro y hy
    obtain ⟨hy,hB⟩ := mem_inter.mp hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
    have lo := hm x hx
    have up := hM x hx
    have nw := hn b hb a ha
    have reach (z : ZMod p) (hz : (z/t).val ≤ (x/t).val+i)
        (hz' : (x/t).val+i < (z/t).val+l) : x + (i : ZMod p)*t ∈ arc z t l := by
      refine mem_arc.mpr ⟨(x/t).val+i-(z/t).val,by omega,?_⟩
      rw [Nat.cast_sub hz, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        sub_mul, add_mul, div_mul_cancel₀ _ ht, div_mul_cancel₀ _ ht]
      abel
    apply mem_union.mpr
    by_cases ht' : (b/t).val ≤ (x/t).val+i
    · exact Or.inr (mem_inter.mpr ⟨reach b ht' (by omega),hB⟩)
    · exact Or.inl (mem_inter.mpr ⟨reach a (by omega) (by omega),hB⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by have := h a ha; have := h b hb; omega))

lemma cover_bound (S B : Finset (ZMod p)) {t : ZMod p} (ht : t ≠ 0)
    {l e : ℕ} (hl : p ≤ 4*l) (h : ∀ x ∈ S, #(arc x t l ∩ B) ≤ e) :
    #(cover S t l) + #B ≤ p + 8*e := by
  let D := fun i : ℕ => S.filter fun x => (x/t).val / l = i
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  have hpos : 0 < l := by omega
  have hd (i : ℕ) : #(cover (D i) t l ∩ B) ≤ 2*e := by
    apply narrow _ _ ht (fun _ hx => h _ (mem_filter.mp hx).1)
    intro x hx y hy
    have hlo := (Nat.le_div_iff_mul_le hpos).mp (mem_filter.mp hy).2.ge
    have hhi := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_of_le (mem_filter.mp hx).2.le)
    rw [Nat.succ_mul] at hhi
    omega
  have hsub : cover S t l ∩ B ⊆ (range 4).biUnion fun i => cover (D i) t l ∩ B := by
    intro y hy
    obtain ⟨hy,hB⟩ := mem_inter.mp hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨(x/t).val/l,mem_range.mpr ((Nat.div_lt_iff_lt_mul hpos).mpr
      ((x/t).val_lt.trans_le hl)),mem_inter.mpr ⟨rightArc (mem_filter.mpr ⟨hx,rfl⟩) hy,hB⟩⟩
  have hcount := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => hd i)))
  simp only [sum_const,card_range,smul_eq_mul] at hcount
  have hu := card_union_add_card_inter (cover S t l) B
  have hu' := card_le_univ (cover S t l ∪ B)
  rw [ZMod.card] at hu'
  omega

lemma gap (S : Finset (ZMod p)) (hs : S.Nonempty) {t : ZMod p} (ht : t ≠ 0)
    {l : ℕ} (hl : 0 < l) (hp : #(cover S t l) < p)
    (hsmall : #(cover S t l) < #S + 2*(l-1)) :
    ∃ x m, S ⊆ arc x t m ∧ m+l ≤ #(cover S t l)+1 := by
  let T := cover S t l
  have hne : Tᶜ.Nonempty := by
    rw [← card_pos, card_compl, ZMod.card]
    exact Nat.sub_pos_of_lt hp
  obtain ⟨z,hz⟩ := hne
  let v := fun x : ZMod p => ((x-z)/t).val
  let f := fun i : ℕ => z + (i : ZMod p)*t
  have hf (x : ZMod p) : f (v x) = x := by
    simp [v,f,div_mul_cancel₀ _ ht]
  have hv (i : ℕ) (hi : i < p) : v (f i) = i := by
    simp [v,f,mul_div_cancel_right₀ _ ht,ZMod.val_natCast_of_lt hi]
  have hsub (x : ZMod p) (hx : x ∈ S) (i : ℕ) (hi : v x ≤ i) (hi' : i < v x+l) :
      f i ∈ T := by
    apply rightArc hx
    refine mem_arc.mpr ⟨i-v x,by omega,?_⟩
    rw [Nat.cast_sub hi, sub_mul]
    have he := hf x
    unfold f at he ⊢
    linear_combination -he
  have hlast (x : ZMod p) (hx : x ∈ S) : v x + l ≤ p := by
    by_contra! h
    have hh := hsub x hx p (ZMod.val_lt _).le h
    have he : f p = z := by simp [f]
    exact mem_compl.mp hz (he ▸ hh)
  obtain ⟨a,ha,hmin⟩ := exists_min_image S v hs
  obtain ⟨b,hb,hmax⟩ := exists_max_image S v hs
  have hba := hmax a ha
  have hbp := hlast b hb
  have hcover (i : ℕ) (hi : v a ≤ i) (hi' : i < v b+l) : f i ∈ T := by
    by_cases hib : v b ≤ i
    · exact hsub b hb i hib hi'
    by_contra hmiss
    let P := S.filter fun x => v x ≤ i
    have hP : a ∈ P := mem_filter.mpr ⟨ha,hi⟩
    obtain ⟨c,hc,hcmax⟩ := exists_max_image P v ⟨a,hP⟩
    obtain ⟨hc,hci⟩ := mem_filter.mp hc
    have hc' : v c+l ≤ i := le_of_not_gt fun h => hmiss (hsub c hc i hci h)
    let R := Ioo (v c) (v c+l) ∪ Ioo (v b) (v b+l)
    have hR : #R ≤ #(T \ S) := by
      apply card_le_card_of_injOn f
      · intro j hj
        apply mem_sdiff.mpr
        rcases mem_union.mp hj with h | h
        · obtain ⟨h₁,h₂⟩ := mem_Ioo.mp h
          refine ⟨hsub c hc j h₁.le h₂,fun hj' => ?_⟩
          have he := hv j (by omega)
          have := hcmax (f j) (mem_filter.mpr ⟨hj',by omega⟩)
          omega
        · obtain ⟨h₁,h₂⟩ := mem_Ioo.mp h
          refine ⟨hsub b hb j h₁.le h₂,fun hj' => ?_⟩
          have he := hv j (by omega)
          have := hmax (f j) hj'
          omega
      · intro j hj k hk he
        simp only [R,mem_coe,mem_union,mem_Ioo] at hj hk
        exact (hv j (by omega)).symm.trans ((congrArg v he).trans (hv k (by omega)))
    have hd : Disjoint (Ioo (v c) (v c+l)) (Ioo (v b) (v b+l)) := by
      simp only [disjoint_left, mem_Ioo]
      omega
    have hST : S ⊆ T := fun x hx => hf x ▸ hsub x hx (v x) le_rfl (by omega)
    unfold R at hR
    rw [card_union_of_disjoint hd, Nat.card_Ioo, Nat.card_Ioo, card_sdiff_of_subset hST] at hR
    unfold T at hR
    have := card_le_card hST
    unfold T at this
    omega
  refine ⟨a,v b-v a+1,?_,?_⟩
  · intro x hx
    have h₁ := hmin x hx
    have h₂ := hmax x hx
    refine mem_arc.mpr ⟨v x-v a,by omega,?_⟩
    rw [Nat.cast_sub h₁, sub_mul]
    have e := hf x
    have e' := hf a
    unfold f at e e'
    linear_combination e - e'
  · have hh : #(Ico (v a) (v b+l)) ≤ #T := by
      apply card_le_card_of_injOn f
      · intro j hj
        exact hcover j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
      · intro j hj k hk he
        simp only [mem_coe,mem_Ico] at hj hk
        exact (hv j (by omega)).symm.trans ((congrArg v he).trans (hv k (by omega)))
    rw [Nat.card_Ico] at hh
    unfold T at hh
    omega

end Dow.Comparable
